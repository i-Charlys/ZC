"""ZC Language Server Protocol (JSON-RPC 2.0) with Live X-Ray AARA / Storage / BCE Hints.

Pure Python 3 stdlib only (zero external dependencies).
Run via: `python3 -B -m zclang.lsp_server`

Capabilities:
  1. `initialize` / `initialized` / `shutdown` / `exit`
  2. `textDocument/didOpen`, `didChange`, `didSave`, `didClose` -> live `publishDiagnostics`
     (syntax, type, QTT/region E3006/E3007, storage W4001, AARA E5001/E5002/E5003 + fix hints)
  3. `textDocument/inlayHint` ("Rayons X"):
     - Per-function AARA optimality, exact byte bound, and BCE/Farkas certificate summary
     - Per-VarArray inferred storage class (`LIFO`, `Bipolar[L/R]`, `BipolarLane[k:L/R]`,
       `Ring`, `PackedCompact [W4001]`, `VmLane`)
  4. `textDocument/hover`:
     - Struct layout kind (`auto` / `packed` / `extern` / `soa`), exact `sizeof` in bytes,
       bit-width for `packed struct`, field alignment order for `auto`, odd-128B stride for `soa`
     - Function signature, AARA bound, BCE summary, and storage summary
     - Local variable inferred ZC type and storage class
  5. `textDocument/definition`:
     - Jump to `fn`, `struct`, `enum`, `const`, `opaque`, fields, variants, and locals
       (including across `import`ed files)
  6. `textDocument/completion`:
     - UFCS-aware dot completion (`x.` -> struct fields + in-scope UFCS functions labeled `(UFCS fn)`)
     - General completion for ZC 1.0/2.0 keywords, built-in types (`u1..u64`, `i1..i64`, SIMD), and symbols
  7. `textDocument/formatting`:
     - Full-document canonical formatting via `zclang.formatter.format_source`
  8. `textDocument/codeAction`:
     - 1-click Quick-Fixes for `E4002`/`W4002` (legacy syntax -> canonical ZC), `W4001`
       (`#[storage(packed)]`), `E5001` (AARA loop bounds), and `E2011` (missing `contract` UFCS skeleton)
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import sys
from typing import Any, BinaryIO, Dict, List, Optional, Sequence, Set, Tuple, Union
from urllib.parse import unquote, urlparse

from zclang.aara_verifier import AaraCertificateReport, FnAaraCertificate, verify_aara_bounds
from zclang.ast import (
    Block,
    ChanType,
    ClosureExpr,
    CondInit,
    ConstDef,
    ContractDecl,
    CtorPat,
    EnumDef,
    Expr,
    ExprStmt,
    ExternBlock,
    ExternFn,
    FixedArrayType,
    FnDef,
    FnType,
    ForStmt,
    GenericParam,
    IdentBind,
    IfExpr,
    ImplBlock,
    LetBind,
    LetStmt,
    MatchExpr,
    NamedType,
    OpaqueDef,
    OptionType,
    ParForStmt,
    ParReduceExpr,
    Pattern,
    PrimType,
    Program,
    PtrType,
    RawBlockExpr,
    RefType,
    RegionExpr,
    ResultType,
    ReturnStmt,
    SliceType,
    Stmt,
    StructDef,
    TopItem,
    TupleBind,
    TuplePat,
    TupleType,
    TypeExpr,
    VarArrayType,
    VarPat,
    WhileStmt,
)
from zclang.codegen_c11 import emit_c11
from zclang.comptime import expand_imports_cimports_and_comptime, resolve_target_info
from zclang.contract_verifier import (
    ContractVerificationReport,
    TIER_PROVED,
    verify_contracts,
)
from zclang.dbsp_compiler import DbspPlanReport, analyze_dbsp_views
from zclang.diag_explain import get_explanation
from zclang.errors import Diagnostic, SourceSpan, ZcError
from zclang.formatter import format_source
from zclang.loop_fusion import LoopFusionReport, analyze_loop_fusion
from zclang.monomorphize import monomorphize_program
from zclang.neurosym import (
    HoleInspectionReport,
    InspectedHole,
    inspect_holes,
    synthesize_hole,
)
from zclang.parser import parse_source
from zclang.phase_scheduler import PhaseScheduleReport, analyze_phase_schedules
from zclang.qtt_regions import IntervalInfo, QttRegionReport, analyze_qtt_regions
from zclang.storage_coloring import (
    StorageClass,
    StorageColorReport,
    VarStorageDecision,
    analyze_storage_coloring,
)
from zclang.strict_syntax import StrictFix, find_legacy_syntax
from zclang.typecheck import TypeCheckResult, check_program
from zclang.typesys import (
    I64_TY,
    UNKNOWN_TY,
    ChanTy,
    EnumDefInfo,
    FixedArrayTy,
    FnTypeInfo,
    SliceTy,
    StructDefInfo,
    StructTy,
    Type,
    VarArrayTy,
    c_align_of,
    c_size_estimate,
    soa_conflict_free_stride_bytes,
)


# ---------------------------------------------------------------------------
# JSON-RPC 2.0 Stdio Framing (Exact UTF-8 Byte Content-Length)
# ---------------------------------------------------------------------------


def read_message(stream: BinaryIO) -> Optional[Dict[str, Any]]:
    """Read a single JSON-RPC 2.0 message framed with `Content-Length` from `stream`.

    Returns `None` ONLY on clean EOF; raises `ValueError` on malformed headers or
    non-object JSON payloads so callers never confuse a bad frame with EOF.
    """
    headers: Dict[str, str] = {}
    while True:
        raw_line = stream.readline()
        if not raw_line:
            return None
        line = raw_line.decode("ascii", errors="replace").strip()
        if not line:
            if headers:
                break
            continue
        if ":" in line:
            key, val = line.split(":", 1)
            headers[key.strip().lower()] = val.strip()

    cl_str = headers.get("content-length")
    if cl_str is None:
        raise ValueError("missing Content-Length header")
    try:
        content_length = int(cl_str)
    except ValueError as exc:
        raise ValueError(f"invalid Content-Length header: {cl_str!r}") from exc
    if content_length < 0:
        raise ValueError(f"negative Content-Length: {content_length}")

    chunks: List[bytes] = []
    remaining = content_length
    while remaining > 0:
        chunk = stream.read(remaining)
        if not chunk:
            return None
        chunks.append(chunk)
        remaining -= len(chunk)

    body = b"".join(chunks).decode("utf-8", errors="replace")
    parsed = json.loads(body)
    if not isinstance(parsed, dict):
        raise ValueError(f"JSON-RPC message must be an object, got {type(parsed).__name__}")
    return parsed


def write_message(stream: BinaryIO, payload: Dict[str, Any]) -> None:
    """Write a single JSON-RPC 2.0 message framed with exact UTF-8 byte `Content-Length`."""
    body = json.dumps(payload, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
    stream.write(header)
    stream.write(body)
    stream.flush()


# ---------------------------------------------------------------------------
# URI / Path / Position Helpers
# ---------------------------------------------------------------------------


def _repo_csrc_dir() -> Path:
    return Path(__file__).resolve().parent.parent / "csrc"


def _repo_stdlib_dir() -> Path:
    return Path(__file__).resolve().parent.parent / "stdlib"


def uri_to_path(uri: str) -> str:
    """Convert a `file://` URI to a local filesystem path, or return virtual URI as-is."""
    if not uri.startswith("file://"):
        return uri
    parsed = urlparse(uri)
    path = unquote(parsed.path)
    if os.name == "nt" and len(path) >= 3 and path[0] == "/" and path[2] == ":":
        path = path[1:]
    return path


def path_to_uri(path: Union[str, Path]) -> str:
    """Convert a filesystem path to a `file://` URI."""
    s = str(path)
    if s.startswith("file://") or s.startswith("untitled:"):
        return s
    if s.startswith("<") and s.endswith(">"):
        return s
    try:
        return Path(s).resolve().as_uri()
    except Exception:
        return s


def _same_file(span_file: str, doc_filename: str) -> bool:
    if span_file == doc_filename:
        return True
    if span_file.startswith("<") or doc_filename.startswith("<"):
        return False
    try:
        return Path(span_file).resolve() == Path(doc_filename).resolve()
    except Exception:
        return False


def _py_to_utf16_col(line: str, py_col: int) -> int:
    """Convert a Python codepoint column index in `line` to LSP UTF-16 code unit offset."""
    clamped = max(0, min(py_col, len(line)))
    if line.isascii():
        return clamped
    return len(line[:clamped].encode("utf-16-le")) // 2


def _utf16_to_py_col(line: str, utf16_col: int) -> int:
    """Convert an LSP UTF-16 code unit offset in `line` to Python codepoint column index."""
    if utf16_col <= 0:
        return 0
    if line.isascii():
        return min(utf16_col, len(line))
    u16 = 0
    for idx, ch in enumerate(line):
        if u16 >= utf16_col:
            return idx
        u16 += 2 if ord(ch) > 0xFFFF else 1
    return len(line)


def _span_to_lsp_range(span: Optional[SourceSpan], lines: Sequence[str]) -> Dict[str, Any]:
    """Convert 1-based `SourceSpan` to exact 0-based UTF-16 LSP `Range`."""
    if span is None:
        return {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}

    max_line = max(0, len(lines) - 1) if lines else 0
    s_line = max(0, min(span.start_line - 1, max_line))
    e_line = max(s_line, min(span.end_line - 1, max_line))
    s_col = max(0, span.start_col - 1)
    e_col = max(0, span.end_col - 1)

    if lines:
        s_col = min(s_col, len(lines[s_line]))
        e_col = min(e_col, len(lines[e_line]))
    if e_line == s_line and e_col <= s_col:
        line_len = len(lines[s_line]) if lines and s_line < len(lines) else s_col + 1
        e_col = min(line_len, s_col + 1)

    s_u16 = _py_to_utf16_col(lines[s_line], s_col) if lines else s_col
    e_u16 = _py_to_utf16_col(lines[e_line], e_col) if lines else e_col

    return {
        "start": {"line": s_line, "character": s_u16},
        "end": {"line": e_line, "character": e_u16},
    }


def _span_to_raw_lsp_range(span: SourceSpan) -> Dict[str, Any]:
    """Convert a `SourceSpan` (possibly in another file) to 0-based LSP `Range`."""
    s_line = max(0, span.start_line - 1)
    s_col = max(0, span.start_col - 1)
    e_line = max(s_line, span.end_line - 1)
    e_col = max(0, span.end_col - 1)
    if e_line == s_line and e_col <= s_col:
        e_col = s_col + 1
    return {
        "start": {"line": s_line, "character": s_col},
        "end": {"line": e_line, "character": e_col},
    }


def _diag_to_lsp(diag: Diagnostic, doc_filename: str, lines: Sequence[str]) -> Dict[str, Any]:
    """Convert compiler `Diagnostic` to LSP `Diagnostic`."""
    sev_map = {"error": 1, "warning": 2, "note": 3, "information": 3, "hint": 4}
    severity = sev_map.get(diag.severity, 1)

    msg = diag.message
    hint = diag.hint
    if (not hint or len(hint.strip()) < 16) and diag.code:
        expl = get_explanation(diag.code)
        if expl is not None:
            expl_hint = f"{expl.cause} Fix: {expl.fix}"
            hint = f"{hint} — {expl_hint}" if hint else expl_hint
    if hint:
        msg = f"{msg}\nhint: {hint}"

    if diag.span is not None and _same_file(diag.span.file, doc_filename):
        rng = _span_to_lsp_range(diag.span, lines)
    else:
        if diag.span is not None and diag.span.file and not diag.span.file.startswith("<"):
            msg = f"[{Path(diag.span.file).name}:{diag.span.start_line}] {msg}"
        rng = {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}

    out: Dict[str, Any] = {
        "range": rng,
        "severity": severity,
        "code": diag.code,
        "source": "zc",
        "message": msg,
    }
    if diag.related:
        rel_info: List[Dict[str, Any]] = []
        for rel in diag.related:
            rel_uri = path_to_uri(rel.span.file) if rel.span.file else path_to_uri(doc_filename)
            rel_rng = (
                _span_to_lsp_range(rel.span, lines)
                if _same_file(rel.span.file, doc_filename)
                else _span_to_raw_lsp_range(rel.span)
            )
            rel_info.append(
                {
                    "location": {"uri": rel_uri, "range": rel_rng},
                    "message": rel.label,
                }
            )
        out["relatedInformation"] = rel_info
    return out


def _mangle_ident(text: str) -> str:
    return "".join(c if (c.isalnum() or c == "_") else "_" for c in text)


_BCE_CHECK_RE = re.compile(r"\bzc_rt_check_(?:idx|slice|subslice)\s*\(")


def _extract_c_fn_body(c_code: str, open_brace_idx: int) -> str:
    """Extract balanced `{ ... }` C function body starting after `open_brace_idx`, ignoring strings/comments."""
    n = len(c_code)
    depth = 1
    i = open_brace_idx + 1
    while i < n and depth > 0:
        ch = c_code[i]
        if ch == '"':
            i += 1
            while i < n:
                if c_code[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if c_code[i] == '"':
                    i += 1
                    break
                i += 1
            continue
        if ch == "'":
            i += 1
            while i < n:
                if c_code[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if c_code[i] == "'":
                    i += 1
                    break
                i += 1
            continue
        if ch == "/" and i + 1 < n and c_code[i + 1] == "/":
            nl = c_code.find("\n", i + 2)
            i = n if nl == -1 else nl + 1
            continue
        if ch == "/" and i + 1 < n and c_code[i + 1] == "*":
            end = c_code.find("*/", i + 2)
            i = n if end == -1 else end + 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return c_code[open_brace_idx + 1 : i]
        i += 1
    return c_code[open_brace_idx + 1 :]


def _extract_bce_checks_per_fn(
    c_code: str, fn_names: Sequence[str]
) -> Dict[str, int]:
    """Count exact emitted `zc_rt_check_{idx,slice,subslice}(` runtime bounds checks per ZC function."""
    mangled_to_zc: Dict[str, str] = {_mangle_ident(name): name for name in fn_names}
    counts: Dict[str, int] = {name: 0 for name in fn_names}

    fn_hdr_re = re.compile(
        r"^(?:ZC_MAYBE_UNUSED\s+)?static\s+[^\n]*?\bzc_fn_([A-Za-z0-9_]+)\s*\([^\n]*\)\s*\{$",
        re.MULTILINE,
    )
    for m in fn_hdr_re.finditer(c_code):
        mangled = m.group(1)
        zc_name = mangled_to_zc.get(mangled)
        if zc_name is None:
            continue
        body = _extract_c_fn_body(c_code, m.end() - 1)
        counts[zc_name] = len(_BCE_CHECK_RE.findall(body))

    return counts


# ---------------------------------------------------------------------------
# Compiler Analysis Snapshot
# ---------------------------------------------------------------------------


@dataclass
class DocumentAnalysis:
    """Complete exception-safe compiler analysis snapshot for one open document."""

    uri: str
    filename: str
    text: str
    lines: Tuple[str, ...]
    raw_prog: Optional[Program] = None
    expanded_prog: Optional[Program] = None
    mono_prog: Optional[Program] = None
    tc: Optional[TypeCheckResult] = None
    qr: Optional[QttRegionReport] = None
    sc: Optional[StorageColorReport] = None
    aara: Optional[AaraCertificateReport] = None
    contract_rep: Optional[ContractVerificationReport] = None
    fusion_rep: Optional[LoopFusionReport] = None
    phase_rep: Optional[PhaseScheduleReport] = None
    dbsp_rep: Optional[DbspPlanReport] = None
    hole_report: Optional[HoleInspectionReport] = None
    c_code: Optional[str] = None
    farkas_certs: List[Dict[str, Any]] = field(default_factory=list)
    bce_checks_by_fn: Dict[str, int] = field(default_factory=dict)
    farkas_by_fn: Dict[str, List[Dict[str, Any]]] = field(default_factory=dict)
    diagnostics: List[Diagnostic] = field(default_factory=list)
    strict_fixes: List[StrictFix] = field(default_factory=list)


def analyze_document(uri: str, text: str) -> DocumentAnalysis:
    """Run the full ZC compiler pipeline with full exception safety for live LSP feedback."""
    filename = uri_to_path(uri)
    lines = tuple(text.splitlines())
    res = DocumentAnalysis(uri=uri, filename=filename, text=text, lines=lines)

    # 0. Canonical syntax hints (`W4002`, LSP DiagnosticSeverity.Hint = 4) for Quick-Fixes
    try:
        strict_fixes = find_legacy_syntax(text, filename=filename)
        res.strict_fixes = strict_fixes
        for fix in strict_fixes:
            res.diagnostics.append(
                Diagnostic(
                    code="W4002",
                    severity="hint",
                    message=fix.message,
                    span=SourceSpan(
                        file=filename,
                        start_line=fix.line,
                        start_col=fix.col,
                        end_line=fix.end_line,
                        end_col=fix.end_col,
                    ),
                    hint=fix.hint,
                )
            )
    except Exception:
        pass

    # 1. Parse
    try:
        raw_prog = parse_source(text, filename=filename)
        res.raw_prog = raw_prog
    except ZcError as exc:
        res.diagnostics.extend(exc.diagnostics)
        return res
    except Exception as exc:
        res.diagnostics.append(
            Diagnostic(code="E1999", severity="error", message=f"parser error: {exc}")
        )
        return res

    # 2. Expand imports / cimports / comptime
    try:
        target_info = resolve_target_info()
        expanded_prog, _cimport_incs = expand_imports_cimports_and_comptime(
            raw_prog,
            filename=filename,
            stdlib_dir=_repo_stdlib_dir(),
            csrc_dir=_repo_csrc_dir(),
            target=target_info,
        )
        res.expanded_prog = expanded_prog
    except ZcError as exc:
        res.diagnostics.extend(exc.diagnostics)
        return res
    except Exception as exc:
        res.diagnostics.append(
            Diagnostic(code="E1998", severity="error", message=f"comptime/import error: {exc}")
        )
        return res

    # 3. Monomorphize
    try:
        mono_prog = monomorphize_program(expanded_prog)
        res.mono_prog = mono_prog
    except ZcError as exc:
        res.diagnostics.extend(exc.diagnostics)
        return res
    except Exception as exc:
        res.diagnostics.append(
            Diagnostic(code="E2999", severity="error", message=f"monomorphization error: {exc}")
        )
        return res

    # 4. Typecheck
    try:
        tc = check_program(mono_prog)
        res.tc = tc
        res.diagnostics.extend(tc.warnings)
    except ZcError as exc:
        res.diagnostics.extend(exc.diagnostics)
        if any(d.code == "E2090" for d in exc.diagnostics):
            try:
                res.hole_report = inspect_holes(text, filename=filename)
            except Exception:
                pass
        return res
    except Exception as exc:
        res.diagnostics.append(
            Diagnostic(code="E2998", severity="error", message=f"typecheck error: {exc}")
        )
        return res

    # 5. QTT / Regions
    try:
        qr = analyze_qtt_regions(mono_prog, tc)
        res.qr = qr
        res.diagnostics.extend(qr.warnings)
    except ZcError as exc:
        res.diagnostics.extend(exc.diagnostics)
        return res
    except Exception as exc:
        res.diagnostics.append(
            Diagnostic(code="E3999", severity="error", message=f"QTT/region error: {exc}")
        )
        return res

    # 5b. Wall 4 Static Farkas Contract Verification (live E5201-E5204 diagnostics)
    try:
        contract_rep = verify_contracts(mono_prog, tc, strict=False)
        res.contract_rep = contract_rep
        res.diagnostics.extend(contract_rep.warnings)
    except ZcError as exc:
        res.diagnostics.extend(exc.diagnostics)
    except Exception:
        pass

    # 5c. Wall 1A Inter-Loop Fusion & Dead-Temp Contraction
    try:
        res.fusion_rep = analyze_loop_fusion(mono_prog, tc, qr)
    except Exception:
        pass

    # 5d. ZC 2.0 Effect Phase Schedules & DBSP Incremental Views (when present)
    if tc.phases or tc.run_phases_calls:
        try:
            res.phase_rep = analyze_phase_schedules(mono_prog, tc)
        except Exception:
            pass
    if tc.incremental_views:
        try:
            res.dbsp_rep = analyze_dbsp_views(mono_prog, tc)
        except Exception:
            pass

    # 6. Storage Coloring
    try:
        sc = analyze_storage_coloring(mono_prog, tc, qr)
        res.sc = sc
        res.diagnostics.extend(sc.warnings)
    except ZcError as exc:
        res.diagnostics.extend(exc.diagnostics)
        return res
    except Exception as exc:
        res.diagnostics.append(
            Diagnostic(code="E4999", severity="error", message=f"storage coloring error: {exc}")
        )
        return res

    # 7. AARA Verification
    try:
        aara = verify_aara_bounds(mono_prog, tc, qr)
        res.aara = aara
    except ZcError as exc:
        res.diagnostics.extend(exc.diagnostics)
        return res
    except Exception as exc:
        res.diagnostics.append(
            Diagnostic(code="E5999", severity="error", message=f"AARA verification error: {exc}")
        )
        return res

    # 8. C11 Codegen for BCE / Farkas Proof Summary
    try:
        farkas_certs: List[Dict[str, Any]] = []
        lib_mode = "main" not in tc.fns
        c_code = emit_c11(
            mono_prog,
            tc,
            qr,
            sc,
            aara,
            lib_mode=lib_mode,
            cert_sink=farkas_certs,
            fusion_report=res.fusion_rep,
            contract_report=res.contract_rep,
            phase_report=res.phase_rep,
            dbsp_report=res.dbsp_rep,
        )
        res.c_code = c_code
        res.farkas_certs = farkas_certs
        res.bce_checks_by_fn = _extract_bce_checks_per_fn(c_code, list(tc.fns.keys()))
        by_fn: Dict[str, List[Dict[str, Any]]] = {}
        for cert in farkas_certs:
            fn_n = str(cert.get("fn_name", ""))
            by_fn.setdefault(fn_n, []).append(cert)
        res.farkas_by_fn = by_fn
    except ZcError as exc:
        res.diagnostics.extend(exc.diagnostics)
    except Exception:
        # Non-fatal: AARA/storage/type info remains available even if codegen cannot run
        pass

    return res


# ---------------------------------------------------------------------------
# Formatting Helpers for Inlay Hints & Hover
# ---------------------------------------------------------------------------


def _format_storage_label(dec: VarStorageDecision, has_w4001: bool) -> str:
    sc = dec.storage_class
    if sc == StorageClass.LIFO:
        return "storage: LIFO"
    if sc == StorageClass.BIPOLAR:
        side = "R" if dec.bipolar_side == 1 else "L"
        return f"storage: Bipolar[{side}]"
    if sc == StorageClass.BIPOLAR_LANE:
        lane = dec.bipolar_lane if dec.bipolar_lane is not None else 0
        side = "R" if dec.bipolar_side == 1 else "L"
        return f"storage: BipolarLane[{lane}:{side}]"
    if sc == StorageClass.RING:
        return "storage: Ring"
    if sc == StorageClass.PACKED_COMPACT:
        return "storage: PackedCompact [W4001]" if has_w4001 else "storage: PackedCompact"
    if sc == StorageClass.VM_LANE:
        return "storage: VmLane"
    if sc == StorageClass.CHANNEL:
        return "storage: Channel"
    if sc == StorageClass.FBIP_SLAB:
        return "storage: FbipSlab"
    if sc == StorageClass.CLOSURE_ARENA:
        return "storage: ClosureArena"
    return f"storage: {sc.value}"


def _format_aara_bound(cert: FnAaraCertificate) -> str:
    desc = (cert.hwm_expr_desc or "").strip()
    is_symbolic = any(ch.isalpha() for ch in desc)
    if is_symbolic and desc:
        base = f"<= {desc} B"
    else:
        base = f"<= {cert.hwm_bytes_const} B"
    if cert.budget_bytes is not None:
        base = f"{base} / budget {cert.budget_bytes} B"
    return base


def _resolve_fn_certs(
    analysis: DocumentAnalysis, fn_name: str
) -> List[Tuple[FnAaraCertificate, str]]:
    """Return all `(FnAaraCertificate, resolved_fn_name)` matching `fn_name` (including monomorphizations)."""
    if analysis.aara is None:
        return []
    if fn_name in analysis.aara.functions:
        return [(analysis.aara.functions[fn_name], fn_name)]
    prefix = f"{fn_name}__"
    matches = [
        (cert, k) for k, cert in analysis.aara.functions.items() if k.startswith(prefix)
    ]
    return matches


def _pick_worst_cert(
    entries: Sequence[Tuple[FnAaraCertificate, str]]
) -> Tuple[Optional[FnAaraCertificate], Optional[str]]:
    if not entries:
        return None, None
    # Prefer non-OPTIMAL (e.g. INFEASIBLE/EXCEEDED) first, then highest constant HWM bytes
    best_cert, best_name = max(
        entries,
        key=lambda kv: (
            1 if kv[0].lp_status != "OPTIMAL" else 0,
            1 if any(ch.isalpha() for ch in (kv[0].hwm_expr_desc or "")) else 0,
            kv[0].hwm_bytes_const,
        ),
    )
    return best_cert, best_name


def _resolve_fn_cert(
    analysis: DocumentAnalysis, fn_name: str
) -> Tuple[Optional[FnAaraCertificate], Optional[str]]:
    """Return worst-case `(FnAaraCertificate, resolved_fn_name)` supporting monomorphized generics."""
    return _pick_worst_cert(_resolve_fn_certs(analysis, fn_name))


def _format_fn_xray_hint(
    analysis: DocumentAnalysis,
    fn_name: str,
    explicit_names: Optional[Sequence[str]] = None,
) -> Optional[str]:
    if explicit_names is not None and analysis.aara is not None:
        entries = [
            (analysis.aara.functions[n], n)
            for n in explicit_names
            if n in analysis.aara.functions
        ]
    else:
        entries = _resolve_fn_certs(analysis, fn_name)
    cert, resolved_name = _pick_worst_cert(entries)
    if cert is None or resolved_name is None:
        return None
    bound_str = _format_aara_bound(cert)
    if len(entries) > 1:
        bound_str = f"{bound_str}, {len(entries)} insts"
    parts = [f"AARA: {cert.lp_status} ({bound_str})"]
    bce_vals = [analysis.bce_checks_by_fn[n] for _, n in entries if n in analysis.bce_checks_by_fn]
    if bce_vals:
        bce_cnt = max(bce_vals)
        farkas_cnt = max((len(analysis.farkas_by_fn.get(n, ())) for _, n in entries), default=0)
        if farkas_cnt > 0:
            parts.append(f"BCE: {bce_cnt} checks ({farkas_cnt} Farkas)")
        else:
            parts.append(f"BCE: {bce_cnt} checks")
    return " | ".join(parts)


# ---------------------------------------------------------------------------
# AST Traversal Helpers (Enclosing Function, Local Bindings, Symbols)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _LocalVarInfo:
    name: str
    ty: Type
    span: SourceSpan
    ast_node_id: int


def _word_at_position(
    lines: Sequence[str], line0: int, char0: int
) -> Tuple[str, Optional[Dict[str, Any]], str, int, int]:
    """Return `(word, utf16_lsp_range, preceding_char_nonspace, py_start, py_end)` at 0-based UTF-16 `(line0, char0)`."""
    if line0 < 0 or line0 >= len(lines):
        return "", None, "", 0, 0
    line = lines[line0]
    if not line:
        return "", None, "", 0, 0
    idx = _utf16_to_py_col(line, char0)

    def _is_id(ch: str) -> bool:
        return ch.isalnum() or ch == "_"

    if idx == len(line) or not _is_id(line[idx]):
        if idx > 0 and _is_id(line[idx - 1]):
            idx -= 1
        else:
            return "", None, "", 0, 0

    start = idx
    while start > 0 and _is_id(line[start - 1]):
        start -= 1
    end = idx + 1
    while end < len(line) and _is_id(line[end]):
        end += 1

    word = line[start:end]
    prev_nonspace = ""
    j = start - 1
    while j >= 0 and line[j] in " \t":
        j -= 1
    if j >= 0:
        prev_nonspace = line[j]

    rng = {
        "start": {"line": line0, "character": _py_to_utf16_col(line, start)},
        "end": {"line": line0, "character": _py_to_utf16_col(line, end)},
    }
    return word, rng, prev_nonspace, start, end


def _type_before_colon_colon(line: str, word_py_start: int) -> Optional[str]:
    """If `line` has `TypeName::word` immediately before `word_py_start`, return `TypeName`."""
    prefix = line[:word_py_start].rstrip()
    if not prefix.endswith("::"):
        return None
    before = prefix[:-2].rstrip()
    m = re.search(r"([A-Za-z_][A-Za-z0-9_]*)$", before)
    return m.group(1) if m else None


def _receiver_before_dot(line: str, dot_col: int) -> Optional[str]:
    """Extract simple dotted/indexed receiver identifier chain immediately before `dot_col`."""
    prefix = line[:dot_col].rstrip()
    m = re.search(
        r"([A-Za-z_][A-Za-z0-9_]*(?:\[[^\]]*\])?(?:\.[A-Za-z_][A-Za-z0-9_]*)*)$",
        prefix,
    )
    if not m:
        return None
    return m.group(1)


def _find_enclosing_fn(
    analysis: DocumentAnalysis, line0: int
) -> Optional[FnDef]:
    """Return the `FnDef` in the current document enclosing 0-based `line0`."""
    line1 = line0 + 1
    candidates: List[FnDef] = []
    for prog in (analysis.mono_prog, analysis.raw_prog):
        if prog is None:
            continue
        for item in prog.items:
            if isinstance(item, FnDef):
                if _same_file(item.span.file, analysis.filename):
                    if item.span.start_line <= line1 <= item.span.end_line:
                        candidates.append(item)
            elif isinstance(item, ImplBlock):
                for m in item.methods:
                    if _same_file(m.span.file, analysis.filename):
                        if m.span.start_line <= line1 <= m.span.end_line:
                            candidates.append(m)
        if candidates:
            break
    if not candidates:
        return None
    # Return narrowest enclosing function
    candidates.sort(key=lambda f: (f.span.end_line - f.span.start_line))
    return candidates[0]


def _collect_fn_locals(
    fdef: FnDef, tc: Optional[TypeCheckResult]
) -> Dict[str, List[_LocalVarInfo]]:
    """Collect all parameter and local variable bindings in `fdef` with their resolved types."""
    out: Dict[str, List[_LocalVarInfo]] = {}

    def _add(name: str, ty: Type, span: SourceSpan, nid: int) -> None:
        if not name or name == "_":
            return
        out.setdefault(name, []).append(_LocalVarInfo(name=name, ty=ty, span=span, ast_node_id=nid))

    finfo = tc.fns.get(fdef.name) if tc is not None else None
    if finfo is not None:
        for p in finfo.params:
            _add(p.name, p.ty, p.ast_node.span, id(p.ast_node))
    else:
        for p in fdef.params:
            _add(p.name, UNKNOWN_TY, p.span, id(p))

    def _bind_let(bind: LetBind, fallback_ty: Type, stmt_id: int) -> None:
        if isinstance(bind, IdentBind):
            ty = tc.bind_types.get(id(bind), fallback_ty) if tc is not None else fallback_ty
            _add(bind.name, ty, bind.span, stmt_id)
        elif isinstance(bind, TupleBind):
            for sub in bind.elems:
                sub_ty = tc.bind_types.get(id(sub), UNKNOWN_TY) if tc is not None else UNKNOWN_TY
                _bind_let(sub, sub_ty, stmt_id)

    def _walk_pat(pat: Pattern) -> None:
        if isinstance(pat, VarPat):
            if tc is not None and id(pat) in tc.varpat_ctors:
                return
            ty = tc.pat_types.get(id(pat), UNKNOWN_TY) if tc is not None else UNKNOWN_TY
            _add(pat.name, ty, pat.span, id(pat))
        elif isinstance(pat, TuplePat):
            for e in pat.elems:
                _walk_pat(e)
        elif isinstance(pat, CtorPat):
            for a in pat.args:
                _walk_pat(a)

    def _walk_cond_inits(inits: Sequence[CondInit]) -> None:
        for ci in inits:
            _walk_expr(ci.init)
            if ci.is_decl:
                ty = UNKNOWN_TY
                if tc is not None:
                    ty = tc.cond_opt_unwraps.get(id(ci), tc.expr_types.get(id(ci.init), UNKNOWN_TY))
                _add(ci.name, ty, ci.span, id(ci))

    def _walk_stmt(stmt: Stmt) -> None:
        if isinstance(stmt, LetStmt):
            if stmt.init is not None:
                _walk_expr(stmt.init)
                init_ty = tc.expr_types.get(id(stmt.init), UNKNOWN_TY) if tc is not None else UNKNOWN_TY
            else:
                init_ty = tc.bind_types.get(id(stmt.bind), UNKNOWN_TY) if tc is not None else UNKNOWN_TY
            _bind_let(stmt.bind, init_ty, id(stmt))
        elif isinstance(stmt, WhileStmt):
            _walk_cond_inits(stmt.cond_inits)
            _walk_expr(stmt.cond)
            _walk_expr(stmt.body)
        elif isinstance(stmt, (ForStmt, ParForStmt)):
            _walk_expr(stmt.start)
            _walk_expr(stmt.end)
            idx_ty = tc.expr_types.get(id(stmt.start), I64_TY) if tc is not None else I64_TY
            if idx_ty == UNKNOWN_TY:
                idx_ty = I64_TY
            _add(stmt.var, idx_ty, stmt.span, id(stmt))
            _walk_expr(stmt.body)
        elif isinstance(stmt, ReturnStmt):
            if stmt.value is not None:
                _walk_expr(stmt.value)
        elif isinstance(stmt, ExprStmt):
            _walk_expr(stmt.expr)

    def _walk_expr(expr: Expr) -> None:
        if isinstance(expr, Block):
            for st in expr.stmts:
                _walk_stmt(st)
            if expr.tail_expr is not None:
                _walk_expr(expr.tail_expr)
        elif isinstance(expr, (RegionExpr, RawBlockExpr)):
            _walk_expr(expr.body)
        elif isinstance(expr, IfExpr):
            _walk_cond_inits(expr.cond_inits)
            _walk_expr(expr.cond)
            _walk_expr(expr.then_block)
            if expr.else_branch is not None:
                _walk_expr(expr.else_branch)
        elif isinstance(expr, MatchExpr):
            _walk_expr(expr.scrutinee)
            for arm in expr.arms:
                _walk_pat(arm.pattern)
                _walk_expr(arm.body)
        elif isinstance(expr, ClosureExpr):
            for cp in expr.params:
                ty = tc.bind_types.get(id(cp), UNKNOWN_TY) if tc is not None else UNKNOWN_TY
                _add(cp.name, ty, cp.span, id(cp))
            _walk_expr(expr.body)
        elif isinstance(expr, ParReduceExpr):
            _walk_expr(expr.start)
            _walk_expr(expr.end)
            idx_ty = tc.expr_types.get(id(expr.start), I64_TY) if tc is not None else I64_TY
            if idx_ty == UNKNOWN_TY:
                idx_ty = I64_TY
            _add(expr.var, idx_ty, expr.span, id(expr))
            _walk_expr(expr.body)

    _walk_expr(fdef.body)
    return out


def _resolve_local_at_line(
    locals_map: Dict[str, List[_LocalVarInfo]], name: str, line1: int
) -> Optional[_LocalVarInfo]:
    entries = locals_map.get(name)
    if not entries:
        return None
    before = [e for e in entries if e.span.start_line <= line1]
    if before:
        return before[-1]
    return entries[0]


def _resolve_receiver_type(
    recv_chain: str,
    analysis: DocumentAnalysis,
    line0: int,
) -> Tuple[Optional[Type], Optional[EnumDefInfo]]:
    """Resolve the type of a dot receiver like `ring`, `pacer.base`, or `PacketKind`."""
    tc = analysis.tc
    if tc is None:
        return None, None

    parts = [re.sub(r"\[[^\]]*\]$", "", p) for p in recv_chain.split(".")]
    had_index = [p.endswith("]") for p in recv_chain.split(".")]
    root = parts[0]

    # Enum name? (e.g. `PacketKind.`)
    if len(parts) == 1 and not had_index[0] and root in tc.enums:
        return None, tc.enums[root]

    cur_ty: Optional[Type] = None
    enclosing = _find_enclosing_fn(analysis, line0)
    if enclosing is not None:
        locals_map = _collect_fn_locals(enclosing, tc)
        lv = _resolve_local_at_line(locals_map, root, line0 + 1)
        if lv is not None and lv.ty != UNKNOWN_TY:
            cur_ty = lv.ty

    if cur_ty is None and root in tc.consts:
        cur_ty = tc.consts[root].ty

    # Struct type name for associated dot calls like `FrameHeader.new(...)`
    if cur_ty is None and len(parts) == 1 and not had_index[0] and root in tc.structs:
        return StructTy(root), None

    if cur_ty is None:
        return None, None

    if had_index[0]:
        if isinstance(cur_ty, (FixedArrayTy, VarArrayTy, SliceTy)):
            cur_ty = cur_ty.elem

    for idx in range(1, len(parts)):
        field_name = parts[idx]
        if isinstance(cur_ty, StructTy) and cur_ty.name in tc.structs:
            finfo = tc.structs[cur_ty.name].field_map.get(field_name)
            if finfo is None:
                return None, None
            cur_ty = finfo.ty
            if had_index[idx] and isinstance(cur_ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                cur_ty = cur_ty.elem
        else:
            return None, None

    return cur_ty, None


def _find_var_storage_decision(
    analysis: DocumentAnalysis,
    fn_name: str,
    var_name: str,
    ast_node_id: Optional[int] = None,
) -> Tuple[Optional[VarStorageDecision], bool]:
    """Return `(VarStorageDecision, has_w4001)` for a variable in `fn_name`."""
    if analysis.sc is None or fn_name not in analysis.sc.functions:
        return None, False
    fn_sc = analysis.sc.functions[fn_name]
    w4001_vars = _extract_w4001_var_names(fn_sc.warnings)

    if ast_node_id is not None and analysis.qr is not None and fn_name in analysis.qr.functions:
        dec_by_id = {d.var_id: d for d in fn_sc.decisions.values()}
        for iv in analysis.qr.functions[fn_name].intervals:
            if iv.ast_node_id == ast_node_id and iv.name == var_name:
                dec = dec_by_id.get(iv.var_id)
                if dec is not None:
                    return dec, (var_name in w4001_vars)

    dec = fn_sc.decisions.get(var_name)
    if dec is not None:
        return dec, (var_name in w4001_vars)
    return None, False


def _extract_w4001_var_names(warnings: Sequence[Diagnostic]) -> Set[str]:
    names: Set[str] = set()
    for w in warnings:
        if w.code == "W4001":
            m = re.search(r"dynamic array `([^`]+)`", w.message)
            if m:
                names.add(m.group(1))
    return names


# ---------------------------------------------------------------------------
# Hover Markdown Builders
# ---------------------------------------------------------------------------


def _build_struct_hover(sinfo: StructDefInfo, tc: TypeCheckResult) -> str:
    prefix = "" if sinfo.layout == "auto" else f"{sinfo.layout} "
    header = f"```zc\n{prefix}struct {sinfo.name}\n```"
    lines = [header]

    if sinfo.layout == "packed":
        lines.append(
            f"**Layout:** `packed struct` (zero padding) | "
            f"**`sizeof`:** `{sinfo.c_size}` bytes (`{sinfo.total_bits}` bits, align `{sinfo.c_align}`)"
        )
        if sinfo.fields:
            field_descs = []
            for f in sinfo.fields:
                if f.bit_offset is not None and f.bit_width is not None:
                    field_descs.append(
                        f"`{f.name}: {f.ty.pretty()}` (bits `{f.bit_offset}..{f.bit_offset + f.bit_width}`)"
                    )
                else:
                    field_descs.append(f"`{f.name}: {f.ty.pretty()}`")
            lines.append("**Bit layout:** " + ", ".join(field_descs))
    elif sinfo.layout == "extern":
        lines.append(
            f"**Layout:** `extern struct` (exact C-ABI declaration order) | "
            f"**`sizeof`:** `{sinfo.c_size}` bytes (align `{sinfo.c_align}`)"
        )
        if sinfo.fields:
            order = ", ".join(f"`{f.name}: {f.ty.pretty()}`" for f in sinfo.fields)
            lines.append(f"**C-ABI field order:** {order}")
    elif sinfo.layout == "soa":
        lines.append(
            f"**Layout:** `soa struct` (conflict-free odd-128B cache-line SoA) | "
            f"**element `sizeof`:** `{sinfo.c_size}` bytes (SoA array align `128`)"
        )
        if sinfo.fields:
            ex_n = 4096
            ex_parts = []
            total_ex = 0
            for f in sinfo.fields:
                fsz = c_size_estimate(f.ty, tc.enums, tc.structs)
                stride = soa_conflict_free_stride_bytes(ex_n * fsz, 128)
                total_ex += stride
                ex_parts.append(f"`{f.name}: {f.ty.pretty()}` (stride@{ex_n} = `{stride}` B)")
            lines.append("**Odd-line SoA fields:** " + ", ".join(ex_parts))
            lines.append(f"**Example `sizeof({sinfo.name}[{ex_n}])`:** `{total_ex}` bytes")
    else:
        lines.append(
            f"**Layout:** `struct` (compiler auto-reordered by descending alignment) | "
            f"**`sizeof`:** `{sinfo.c_size}` bytes (align `{sinfo.c_align}`)"
        )
        emitted = sinfo.emitted_fields if sinfo.emitted_fields else sinfo.fields
        if emitted:
            order = ", ".join(
                f"`{f.name}: {f.ty.pretty()}` (align {c_align_of(f.ty, tc.enums, tc.structs)})"
                for f in emitted
            )
            lines.append(f"**Field alignment order:** {order}")

    return "\n\n".join(lines)


def _format_fn_sig(finfo: FnTypeInfo) -> str:
    p_parts: List[str] = []
    for p in finfo.params:
        if p.by_ref:
            p_parts.append(f"{p.name}: &{p.ty.pretty()}")
        elif p.is_mut and not isinstance(p.ty, SliceTy):
            p_parts.append(f"mut {p.name}: {p.ty.pretty()}")
        else:
            p_parts.append(f"{p.name}: {p.ty.pretty()}")
    params_s = ", ".join(p_parts)
    ret_s = "" if finfo.return_type.pretty() in ("unit", "void") else f" -> {finfo.return_type.pretty()}"
    return f"fn {finfo.name}({params_s}){ret_s}"


def _build_fn_hover(finfo: FnTypeInfo, analysis: DocumentAnalysis) -> str:
    lines = [f"```zc\n{_format_fn_sig(finfo)}\n```"]
    xray = _format_fn_xray_hint(analysis, finfo.name)
    if xray:
        lines.append(f"**X-Ray:** `{xray}`")
    cert, _ = _resolve_fn_cert(analysis, finfo.name)
    if cert is not None:
        dual_txt = "dual-verified" if cert.dual_verified else "primal"
        lines.append(
            f"**AARA Potential:** `{cert.hwm_expr_desc}` ({dual_txt}, degree {cert.degree})"
        )
    if analysis.sc is not None and finfo.name in analysis.sc.functions:
        fn_sc = analysis.sc.functions[finfo.name]
        w4001_vars = _extract_w4001_var_names(fn_sc.warnings)
        var_summaries = [
            f"`{dec.name}` -> `{_format_storage_label(dec, dec.name in w4001_vars)}`"
            for dec in fn_sc.decisions.values()
            if dec.storage_class != StorageClass.SCALAR
        ]
        if var_summaries:
            lines.append("**Storage:** " + ", ".join(var_summaries))
    return "\n\n".join(lines)


# ---------------------------------------------------------------------------
# LSP Request Handlers (Inlay Hints, Hover, Definition, Completion, Formatting)
# ---------------------------------------------------------------------------


def _format_generic_param_ast(gp: GenericParam) -> str:
    if gp.is_const:
        return f"const {gp.name}: {gp.const_type}"
    if gp.bounds:
        return f"{gp.name}: {' + '.join(gp.bounds)}"
    return gp.name


def _format_type_expr_zc(te: TypeExpr) -> str:
    if isinstance(te, PrimType):
        return te.name
    if isinstance(te, NamedType):
        if te.type_args:
            args_s = ", ".join(
                _format_type_expr_zc(a) if isinstance(a, TypeExpr) else str(a)
                for a in te.type_args
            )
            return f"{te.name}[{args_s}]"
        return te.name
    if isinstance(te, FixedArrayType):
        return f"{_format_type_expr_zc(te.elem)}[{te.size}]"
    if isinstance(te, VarArrayType):
        cap_s = "" if te.cap is None else str(te.cap)
        return f"{_format_type_expr_zc(te.elem)}[..{cap_s}]"
    if isinstance(te, SliceType):
        prefix = "" if te.is_mut else "const "
        return f"{prefix}{_format_type_expr_zc(te.elem)}[]"
    if isinstance(te, ChanType):
        cap_s = f"[{te.cap}]" if te.cap is not None else ""
        return f"pipe {_format_type_expr_zc(te.elem)}{cap_s}"
    if isinstance(te, OptionType):
        return f"?{_format_type_expr_zc(te.elem)}"
    if isinstance(te, ResultType):
        return f"{_format_type_expr_zc(te.ok_type)} ! {_format_type_expr_zc(te.err_type)}"
    if isinstance(te, PtrType):
        prefix = "const *" if te.is_const else "*"
        return f"{prefix}{_format_type_expr_zc(te.elem)}"
    if isinstance(te, RefType):
        return f"&{_format_type_expr_zc(te.elem)}"
    if isinstance(te, TupleType):
        return "(" + ", ".join(_format_type_expr_zc(e) for e in te.elems) + ")"
    if isinstance(te, FnType):
        ps = ", ".join(_format_type_expr_zc(p) for p in te.params)
        rs = f" -> {_format_type_expr_zc(te.return_type)}" if te.return_type is not None else ""
        return f"fn({ps}){rs}"
    return "?"


def _build_contract_hover(cdecl: ContractDecl) -> str:
    pub_s = "pub " if cdecl.is_pub else ""
    tps = ", ".join(_format_generic_param_ast(gp) for gp in cdecl.type_params)
    body_lines: List[str] = []
    for m in cdecl.methods:
        ps = ", ".join(
            f"{p.name}: {_format_type_expr_zc(p.type_expr)}"
            if isinstance(p.type_expr, (RefType, SliceType))
            else f"{'mut ' if p.is_mut else ''}{p.name}: {_format_type_expr_zc(p.type_expr)}"
            for p in m.params
        )
        rs = f" -> {_format_type_expr_zc(m.return_type)}" if m.return_type is not None else ""
        body_lines.append(f"    fn {m.name}({ps}){rs}")
    if body_lines:
        code = f"{pub_s}contract {cdecl.name}[{tps}] {{\n" + "\n".join(body_lines) + "\n}"
    else:
        code = f"{pub_s}contract {cdecl.name}[{tps}] {{}}"
    n_m = len(cdecl.methods)
    plural = "method" if n_m == 1 else "methods"
    return (
        f"```zc\n{code}\n```\n\n"
        f"**Contract:** static zero-cost compile-time interface ({n_m} required {plural}, "
        "100% monomorphized, zero vtable)"
    )


def _collect_contracts(analysis: DocumentAnalysis) -> Dict[str, ContractDecl]:
    """Return map of `ContractDecl`s from `expanded_prog`/`raw_prog` (including imported contracts)."""
    out: Dict[str, ContractDecl] = {}
    for prog in (analysis.expanded_prog, analysis.raw_prog):
        if prog is None:
            continue
        for item in prog.items:
            if isinstance(item, ContractDecl) and item.name not in out:
                out[item.name] = item
    return out


def _collect_source_generic_structs(analysis: DocumentAnalysis) -> Dict[str, StructDef]:
    """Return map of generic `StructDef`s from `expanded_prog`/`raw_prog`."""
    out: Dict[str, StructDef] = {}
    for prog in (analysis.expanded_prog, analysis.raw_prog):
        if prog is None:
            continue
        for item in prog.items:
            if isinstance(item, StructDef) and item.generic_params and item.name not in out:
                out[item.name] = item
    return out


def _collect_source_generic_fn_names(analysis: DocumentAnalysis) -> Dict[str, FnDef]:
    """Return map of generic/original source function names from `expanded_prog`/`raw_prog`."""
    out: Dict[str, FnDef] = {}
    for prog in (analysis.expanded_prog, analysis.raw_prog):
        if prog is None:
            continue
        for item in prog.items:
            if isinstance(item, FnDef) and item.name not in out:
                out[item.name] = item
    return out


def _unmangle_fn_name(
    fn_name: str,
    tc: TypeCheckResult,
    source_fns: Dict[str, FnDef],
) -> Tuple[Optional[str], str]:
    """Classify a `tc.fns` key as `(owner_struct_or_None, display_name)`.

    - Inherent `impl` method `Struct__method` -> `("Struct", "method")`
    - Monomorphized generic `foo__16` where `foo` is in `source_fns` -> `(None, "foo")`
    - Ordinary function `push_slot` -> `(None, "push_slot")`
    """
    if "__ufcs_" in fn_name:
        base = fn_name.split("__ufcs_", 1)[0]
        return None, base
    if "__" in fn_name:
        prefix, rest = fn_name.split("__", 1)
        if prefix in tc.structs:
            return prefix, rest
        if prefix in source_fns:
            return None, prefix
    return None, fn_name


def compute_inlay_hints(
    analysis: DocumentAnalysis,
    req_range: Optional[Dict[str, Any]] = None,
) -> List[Dict[str, Any]]:
    """Compute live X-Ray inlay hints (AARA/BCE per `fn`, storage class per `VarArray`)."""
    hints: List[Dict[str, Any]] = []
    if analysis.tc is None:
        return hints

    min_line = 0
    max_line = len(analysis.lines)
    if req_range is not None:
        min_line = int(req_range.get("start", {}).get("line", 0))
        max_line = int(req_range.get("end", {}).get("line", max_line))

    def _in_range(line0: int) -> bool:
        return min_line <= line0 <= max_line

    def _line_end_char(line0: int) -> int:
        if 0 <= line0 < len(analysis.lines):
            line = analysis.lines[line0]
            return _py_to_utf16_col(line, len(line))
        return 0

    # 1. Per-function AARA + BCE/Farkas inlay hints (deduplicated per source header line,
    #    aggregating worst-case AARA/BCE across all monomorphizations of a generic function).
    # Group `mono_prog` functions by their source header line `(line0, start_col)`.
    mono_by_loc: Dict[Tuple[int, int], List[FnDef]] = {}
    if analysis.mono_prog is not None:
        for item in analysis.mono_prog.items:
            if isinstance(item, FnDef) and _same_file(item.span.file, analysis.filename):
                line0 = max(0, item.body.span.start_line - 1)
                mono_by_loc.setdefault((line0, item.span.start_col), []).append(item)

    # Also capture clean display names from `raw_prog` for generic functions & `impl` methods
    raw_name_by_loc: Dict[Tuple[int, int], str] = {}
    if analysis.raw_prog is not None:
        for item in analysis.raw_prog.items:
            if isinstance(item, FnDef) and _same_file(item.span.file, analysis.filename):
                line0 = max(0, item.body.span.start_line - 1)
                raw_name_by_loc[(line0, item.span.start_col)] = item.name
            elif isinstance(item, ImplBlock):
                for m in item.methods:
                    if _same_file(m.span.file, analysis.filename):
                        line0 = max(0, m.body.span.start_line - 1)
                        raw_name_by_loc[(line0, m.span.start_col)] = f"{item.target_name}::{m.name}"

    seen_header_lines: Set[int] = set()
    for (line0, start_col), insts in sorted(mono_by_loc.items()):
        if line0 in seen_header_lines or not _in_range(line0):
            continue
        inst_names = [f.name for f in insts]
        display_name = raw_name_by_loc.get((line0, start_col), insts[0].name)
        label = _format_fn_xray_hint(analysis, display_name, explicit_names=inst_names)
        if label is None:
            continue
        seen_header_lines.add(line0)
        hints.append(
            {
                "position": {"line": line0, "character": _line_end_char(line0)},
                "label": f" // {label}",
                "kind": 1,
                "paddingLeft": True,
                "tooltip": f"Live ZC X-Ray analysis for `{display_name}`: {label}",
            }
        )

    # 2. Per-VarArray inferred storage class hints
    if analysis.qr is not None and analysis.sc is not None:
        seen_var_locs: Set[Tuple[int, str]] = set()
        for fn_name, fn_qr in analysis.qr.functions.items():
            fn_sc = analysis.sc.functions.get(fn_name)
            if fn_sc is None:
                continue
            w4001_vars = _extract_w4001_var_names(fn_sc.warnings)
            dec_by_id = {d.var_id: d for d in fn_sc.decisions.values()}
            for iv in fn_qr.intervals:
                if not isinstance(iv.ty, VarArrayTy):
                    continue
                if iv.init_expr_id is None:
                    # Skip function parameters; annotate VarArray declarations
                    continue
                if iv.span is None or not _same_file(iv.span.file, analysis.filename):
                    continue
                line0 = max(0, iv.span.start_line - 1)
                if not _in_range(line0):
                    continue
                loc_key = (line0, iv.name)
                if loc_key in seen_var_locs:
                    continue
                dec = dec_by_id.get(iv.var_id) or fn_sc.decisions.get(iv.name)
                if dec is None:
                    continue
                seen_var_locs.add(loc_key)
                s_label = _format_storage_label(dec, iv.name in w4001_vars)
                hints.append(
                    {
                        "position": {"line": line0, "character": _line_end_char(line0)},
                        "label": f" // {s_label}",
                        "kind": 1,
                        "paddingLeft": True,
                        "tooltip": f"Inferred O(I) storage class for `{iv.name}`: {dec.rationale}",
                    }
                )

    # 3. ZC 5.0 Proof-Carrying `par for` & Bit-Exact `par reduce` inlay hints
    if analysis.mono_prog is not None:
        seen_par_locs: Set[Tuple[int, str]] = set()

        def _visit_par_stmt(st: Stmt) -> None:
            if isinstance(st, ParForStmt):
                if _same_file(st.span.file, analysis.filename):
                    ln0 = max(0, st.span.start_line - 1)
                    if _in_range(ln0) and (ln0, "par_for") not in seen_par_locs:
                        seen_par_locs.add((ln0, "par_for"))
                        hints.append(
                            {
                                "position": {"line": ln0, "character": _line_end_char(ln0)},
                                "label": " /* PAR: Farkas race-free */",
                                "kind": 1,
                                "paddingLeft": True,
                                "tooltip": "ZC 5.0 Farkas exact integer loop-carried dependency verifier: certified race-free",
                            }
                        )
                _visit_par_expr(st.start)
                _visit_par_expr(st.end)
                _visit_par_expr(st.body)
            elif isinstance(st, LetStmt):
                if st.init is not None:
                    _visit_par_expr(st.init)
            elif isinstance(st, WhileStmt):
                for ci in st.cond_inits:
                    _visit_par_expr(ci.init)
                _visit_par_expr(st.cond)
                _visit_par_expr(st.body)
            elif isinstance(st, ForStmt):
                _visit_par_expr(st.start)
                _visit_par_expr(st.end)
                _visit_par_expr(st.body)
            elif isinstance(st, ReturnStmt):
                if st.value is not None:
                    _visit_par_expr(st.value)
            elif isinstance(st, ExprStmt):
                _visit_par_expr(st.expr)
            elif hasattr(st, "target") and hasattr(st, "value"):
                _visit_par_expr(getattr(st, "target"))
                _visit_par_expr(getattr(st, "value"))

        def _visit_par_expr(e: Expr) -> None:
            if isinstance(e, ParReduceExpr):
                if _same_file(e.span.file, analysis.filename):
                    ln0 = max(0, e.span.start_line - 1)
                    if _in_range(ln0) and (ln0, "par_reduce") not in seen_par_locs:
                        seen_par_locs.add((ln0, "par_reduce"))
                        hints.append(
                            {
                                "position": {"line": ln0, "character": _line_end_char(ln0)},
                                "label": " /* PAR-REDUCE: bit-exact monoid */",
                                "kind": 1,
                                "paddingLeft": True,
                                "tooltip": f"ZC 5.0 deterministic associative monoid `par reduce({e.op})`: bit-exact across thread counts",
                            }
                        )
                _visit_par_expr(e.start)
                _visit_par_expr(e.end)
                _visit_par_expr(e.body)
            elif isinstance(e, Block):
                for st in e.stmts:
                    _visit_par_stmt(st)
                if e.tail_expr is not None:
                    _visit_par_expr(e.tail_expr)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _visit_par_expr(e.body)
            elif isinstance(e, IfExpr):
                for ci in e.cond_inits:
                    _visit_par_expr(ci.init)
                _visit_par_expr(e.cond)
                _visit_par_expr(e.then_block)
                if e.else_branch is not None:
                    _visit_par_expr(e.else_branch)
            elif isinstance(e, MatchExpr):
                _visit_par_expr(e.scrutinee)
                for arm in e.arms:
                    _visit_par_expr(arm.body)
            elif isinstance(e, ClosureExpr):
                _visit_par_expr(e.body)
            else:
                # Recurse into common composite expression fields (BinExpr, UnaryExpr, CallExpr, etc.)
                for attr in ("left", "right", "operand", "expr", "cond", "then_expr", "else_expr", "target", "index", "shared"):
                    sub = getattr(e, attr, None)
                    if isinstance(sub, Expr):
                        _visit_par_expr(sub)
                for seq_attr in ("args", "elems", "operands"):
                    seq = getattr(e, seq_attr, None)
                    if isinstance(seq, tuple):
                        for sub in seq:
                            if isinstance(sub, Expr):
                                _visit_par_expr(sub)

        for item in analysis.mono_prog.items:
            if isinstance(item, FnDef):
                _visit_par_expr(item.body)

    # 4. Wall 4 Contract status per function (`/* Contracts: K/N Farkas */`)
    if analysis.mono_prog is not None:
        contract_recs_by_fn: Dict[str, List[Any]] = {}
        if analysis.contract_rep is not None:
            for rec in analysis.contract_rep.records:
                contract_recs_by_fn.setdefault(rec.fn_name, []).append(rec)

        seen_contract_lines: Set[int] = set()
        for item in analysis.mono_prog.items:
            if not isinstance(item, FnDef):
                continue
            if not (item.requires or item.ensures):
                continue
            if not _same_file(item.span.file, analysis.filename):
                continue
            ln0 = max(0, item.span.start_line - 1)
            if ln0 in seen_contract_lines or not _in_range(ln0):
                continue
            seen_contract_lines.add(ln0)
            fn_recs = contract_recs_by_fn.get(item.name, ())
            if fn_recs:
                k = sum(1 for r in fn_recs if r.status == TIER_PROVED)
                n = len(fn_recs)
            elif analysis.contract_rep is not None:
                n = len(item.requires) + len(item.ensures)
                k = n
            else:
                n = max(1, len(item.ensures) if item.ensures else len(item.requires))
                fn_errs = sum(
                    1
                    for d in analysis.diagnostics
                    if d.code in ("E5201", "E5202", "E5203", "E5204")
                    and d.span is not None
                    and _same_file(d.span.file, analysis.filename)
                    and item.span.start_line <= d.span.start_line <= item.span.end_line
                )
                k = max(0, n - fn_errs)
            hints.append(
                {
                    "position": {"line": ln0, "character": _line_end_char(ln0)},
                    "label": f" /* Contracts: {k}/{n} Farkas */",
                    "kind": 1,
                    "paddingLeft": True,
                    "tooltip": f"Wall 4 static Farkas contract verification for `{item.name}`: {k}/{n} proved",
                }
            )

    # 5. Wall 1A Fused loop groups (`/* FUSED: K loops, T temp(s) elided */`)
    if analysis.fusion_rep is not None and analysis.fusion_rep.groups:
        seen_fusion_lines: Set[int] = set()
        for grp in analysis.fusion_rep.groups:
            anchor = grp.loop_stmts[0] if grp.loop_stmts else grp.trailing_reduce_stmt
            if anchor is None or not _same_file(anchor.span.file, analysis.filename):
                continue
            ln0 = max(0, anchor.span.start_line - 1)
            if ln0 in seen_fusion_lines or not _in_range(ln0):
                continue
            seen_fusion_lines.add(ln0)
            k_loops = len(grp.loop_stmts) + (1 if grp.trailing_reduce_expr is not None else 0)
            t_elided = len(grp.contracted_temps)
            hints.append(
                {
                    "position": {"line": ln0, "character": _line_end_char(ln0)},
                    "label": f" /* FUSED: {k_loops} loops, {t_elided} temp(s) elided */",
                    "kind": 1,
                    "paddingLeft": True,
                    "tooltip": (
                        f"Wall 1A loop fusion ({grp.kind}): {k_loops} loops fused, "
                        f"{t_elided} temp(s) elided ({grp.dram_bytes_before_per_elem} B -> "
                        f"{grp.dram_bytes_after_per_elem} B/elem)"
                    ),
                }
            )

    # 6. ZC 2.0 `run_phases` wave parallelism (`/* Phases: W waves, 0 mutex */`)
    if (
        analysis.phase_rep is not None
        and analysis.phase_rep.schedule_by_call
        and analysis.mono_prog is not None
    ):
        sched_by_call = analysis.phase_rep.schedule_by_call
        seen_phase_lines: Set[int] = set()

        def _visit_phase_stmt(st: Stmt) -> None:
            if isinstance(st, LetStmt):
                if st.init is not None:
                    _visit_phase_expr(st.init)
            elif isinstance(st, WhileStmt):
                for ci in st.cond_inits:
                    _visit_phase_expr(ci.init)
                _visit_phase_expr(st.cond)
                _visit_phase_expr(st.body)
            elif isinstance(st, (ForStmt, ParForStmt)):
                _visit_phase_expr(st.start)
                _visit_phase_expr(st.end)
                _visit_phase_expr(st.body)
            elif isinstance(st, ReturnStmt):
                if st.value is not None:
                    _visit_phase_expr(st.value)
            elif isinstance(st, ExprStmt):
                _visit_phase_expr(st.expr)
            elif hasattr(st, "target") and hasattr(st, "value"):
                _visit_phase_expr(getattr(st, "target"))
                _visit_phase_expr(getattr(st, "value"))

        def _visit_phase_expr(e: Expr) -> None:
            plan = sched_by_call.get(id(e))
            if plan is not None and _same_file(e.span.file, analysis.filename):
                ln0 = max(0, e.span.start_line - 1)
                if _in_range(ln0) and ln0 not in seen_phase_lines:
                    seen_phase_lines.add(ln0)
                    w_cnt = len(plan.waves)
                    waves_desc = "; ".join(
                        f"wave {w.wave_index}: [{', '.join(w.phases)}]" for w in plan.waves
                    )
                    hints.append(
                        {
                            "position": {"line": ln0, "character": _line_end_char(ln0)},
                            "label": f" /* Phases: {w_cnt} waves, 0 mutex */",
                            "kind": 1,
                            "paddingLeft": True,
                            "tooltip": (
                                f"ZC 2.0 parallel phase DAG ({len(plan.edges)} conflicts): "
                                f"{waves_desc}"
                            ),
                        }
                    )
            if isinstance(e, Block):
                for st in e.stmts:
                    _visit_phase_stmt(st)
                if e.tail_expr is not None:
                    _visit_phase_expr(e.tail_expr)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _visit_phase_expr(e.body)
            elif isinstance(e, IfExpr):
                for ci in e.cond_inits:
                    _visit_phase_expr(ci.init)
                _visit_phase_expr(e.cond)
                _visit_phase_expr(e.then_block)
                if e.else_branch is not None:
                    _visit_phase_expr(e.else_branch)
            elif isinstance(e, MatchExpr):
                _visit_phase_expr(e.scrutinee)
                for arm in e.arms:
                    _visit_phase_expr(arm.body)
            elif isinstance(e, ClosureExpr):
                _visit_phase_expr(e.body)
            else:
                for attr in ("left", "right", "operand", "expr", "cond", "then_expr", "else_expr", "target", "index", "shared"):
                    sub = getattr(e, attr, None)
                    if isinstance(sub, Expr):
                        _visit_phase_expr(sub)
                for seq_attr in ("args", "elems", "operands"):
                    seq = getattr(e, seq_attr, None)
                    if isinstance(seq, tuple):
                        for sub in seq:
                            if isinstance(sub, Expr):
                                _visit_phase_expr(sub)

        for item in analysis.mono_prog.items:
            if isinstance(item, FnDef):
                _visit_phase_expr(item.body)

    # 7. ZC 2.0 `incremental view` DBSP class (`/* DBSP: <class> */`)
    if analysis.dbsp_rep is not None and analysis.dbsp_rep.views:
        seen_dbsp_lines: Set[int] = set()
        for vp in analysis.dbsp_rep.views:
            vspan = vp.info.ast_node.span
            if not _same_file(vspan.file, analysis.filename):
                continue
            ln0 = max(0, vspan.start_line - 1)
            if ln0 in seen_dbsp_lines or not _in_range(ln0):
                continue
            seen_dbsp_lines.add(ln0)
            hints.append(
                {
                    "position": {"line": ln0, "character": _line_end_char(ln0)},
                    "label": f" /* DBSP: {vp.algebraic_class} */",
                    "kind": 1,
                    "paddingLeft": True,
                    "tooltip": (
                        f"DBSP incremental view `{vp.view_name}` -> {vp.backing_struct} "
                        f"({vp.complexity}): {vp.formula}"
                    ),
                }
            )

    hints.sort(key=lambda h: (h["position"]["line"], h["position"]["character"]))
    return hints


def _find_hole_at_position(
    analysis: DocumentAnalysis,
    line0: int,
    char0: int,
) -> Optional[Tuple[InspectedHole, Dict[str, Any]]]:
    """Return `(InspectedHole, lsp_range)` if `(line0, char0)` lies on a typed/synth hole."""
    if analysis.hole_report is None or not analysis.hole_report.holes:
        return None
    pos = (line0, char0)
    for ih in analysis.hole_report.holes:
        if not _same_file(ih.span.file, analysis.filename):
            continue
        h_rng = _span_to_lsp_range(ih.span, analysis.lines)
        start_p = (int(h_rng["start"]["line"]), int(h_rng["start"]["character"]))
        end_p = (int(h_rng["end"]["line"]), int(h_rng["end"]["character"]))
        if start_p <= pos <= end_p:
            return ih, h_rng
    return None


def _build_hole_hover(ih: InspectedHole) -> str:
    """Build rich hover Markdown for a `_?` / `hole()` / `synth()` typed hole."""
    if ih.is_synth:
        hole_label = f'synth("{ih.name}")' if ih.name else "synth()"
    else:
        hole_label = f'hole("{ih.name}")' if ih.name else "_?"
    parts: List[str] = [
        f"```zc\n{hole_label}: {ih.expected_type}\n```",
        f"**Typed Hole (`E2090`)** in `fn {ih.enclosing_fn}` — **Expected type:** `{ih.expected_type}`",
    ]
    if ih.in_scope:
        bound_lines: List[str] = []
        for b in ih.in_scope:
            if b.bounds is not None:
                bound_lines.append(
                    f"- `{b.name}: {b.type_name}` in `[{b.bounds['min']}, {b.bounds['max']}]`"
                )
            else:
                bound_lines.append(f"- `{b.name}: {b.type_name}`")
        parts.append("**Farkas Variable Bounds (in scope):**\n" + "\n".join(bound_lines))
    if ih.obligations:
        ob_lines = [f"- `{ob}`" for ob in ih.obligations]
        parts.append("**Obligations (`ensures`):**\n" + "\n".join(ob_lines))
    if ih.candidates:
        cands = ", ".join(f"`{c}`" for c in ih.candidates[:5])
        parts.append(f"**Candidates:** {cands}")
    parts.append("**Quick-Fix:** `Synthesize verified expression (zc synth)`")
    return "\n\n".join(parts)


def compute_hover(
    analysis: DocumentAnalysis,
    line0: int,
    char0: int,
) -> Optional[Dict[str, Any]]:
    """Compute rich hover Markdown for typed holes, structs, contracts, functions, enums, consts, fields, and locals."""
    hole_hit = _find_hole_at_position(analysis, line0, char0)
    if hole_hit is not None:
        ih, h_rng = hole_hit
        return {
            "contents": {"kind": "markdown", "value": _build_hole_hover(ih)},
            "range": h_rng,
        }

    word, word_rng, prev_ch, py_start, py_end = _word_at_position(analysis.lines, line0, char0)
    if not word or word_rng is None:
        return None

    contracts = _collect_contracts(analysis)
    tc = analysis.tc
    if tc is None:
        if word in contracts:
            return {
                "contents": {"kind": "markdown", "value": _build_contract_hover(contracts[word])},
                "range": word_rng,
            }
        return None

    line_str = analysis.lines[line0] if 0 <= line0 < len(analysis.lines) else ""

    # 1a. Associated path `Type::word` (e.g. `FrameHeader::new`, `PacketKind::Data`)
    if prev_ch == ":" and line_str:
        type_name = _type_before_colon_colon(line_str, py_start)
        if type_name:
            if type_name in tc.enums and word in tc.enums[type_name].variant_map:
                einfo = tc.enums[type_name]
                v = einfo.variant_map[word]
                pl = (
                    "(" + ", ".join(p.pretty() for p in v.payload_types) + ")"
                    if v.payload_types
                    else ""
                )
                md = f"```zc\n{einfo.name}::{v.name}{pl}\n```\n\nEnum variant (tag `{v.tag}`)"
                return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}
            mangled = f"{type_name}__{word}"
            if mangled in tc.fns:
                return {
                    "contents": {
                        "kind": "markdown",
                        "value": _build_fn_hover(tc.fns[mangled], analysis),
                    },
                    "range": word_rng,
                }

    # 1b. Member access `recv.word`
    if prev_ch == "." and line_str:
        dot_col = py_start - 1
        while dot_col >= 0 and line_str[dot_col] != ".":
            dot_col -= 1
        recv = _receiver_before_dot(line_str, dot_col) if dot_col > 0 else None
        if recv:
            recv_ty, enum_info = _resolve_receiver_type(recv, analysis, line0)
            if enum_info is not None and word in enum_info.variant_map:
                v = enum_info.variant_map[word]
                pl = (
                    "(" + ", ".join(p.pretty() for p in v.payload_types) + ")"
                    if v.payload_types
                    else ""
                )
                md = f"```zc\n{enum_info.name}.{v.name}{pl}\n```\n\nEnum variant (tag `{v.tag}`)"
                return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}
            if isinstance(recv_ty, StructTy) and recv_ty.name in tc.structs:
                sinfo = tc.structs[recv_ty.name]
                if word in sinfo.field_map:
                    finfo = sinfo.field_map[word]
                    extra = ""
                    if finfo.bit_offset is not None and finfo.bit_width is not None:
                        extra = f"\n\nPacked bit range: `bits {finfo.bit_offset}..{finfo.bit_offset + finfo.bit_width}` (`{finfo.bit_width}` bits)"
                    md = f"```zc\n{sinfo.name}.{finfo.name}: {finfo.ty.pretty()}\n```{extra}"
                    return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}
                # Inherent method `Struct__method`
                mangled = f"{sinfo.name}__{word}"
                if mangled in tc.fns:
                    return {
                        "contents": {
                            "kind": "markdown",
                            "value": _build_fn_hover(tc.fns[mangled], analysis),
                        },
                        "range": word_rng,
                    }
            # UFCS function call `recv.fn_name(...)` (including monomorphized generics)
            if word in tc.fns:
                return {
                    "contents": {
                        "kind": "markdown",
                        "value": _build_fn_hover(tc.fns[word], analysis),
                    },
                    "range": word_rng,
                }
            source_fns = _collect_source_generic_fn_names(analysis)
            if word in source_fns:
                item = source_fns[word]
                gparams = ", ".join(_format_generic_param_ast(gp) for gp in item.generic_params)
                gp_s = f"[{gparams}]" if gparams else ""
                md = f"```zc\nfn {item.name}{gp_s}(...)\n```"
                xray = _format_fn_xray_hint(analysis, item.name)
                if xray:
                    md += f"\n\n**X-Ray:** `{xray}`"
                return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}

    after_word = line_str[py_end:].lstrip()
    looks_like_call = after_word.startswith("(") or after_word.startswith("[")

    # 2. Local variable / parameter inside enclosing function (wins over shadowed top-level fns/consts)
    if (
        not looks_like_call
        and word not in tc.structs
        and word not in tc.enums
        and word not in tc.opaques
        and word not in contracts
    ):
        enclosing = _find_enclosing_fn(analysis, line0)
        if enclosing is not None:
            locals_map = _collect_fn_locals(enclosing, tc)
            lv = _resolve_local_at_line(locals_map, word, line0 + 1)
            if lv is not None:
                parts = [f"```zc\n{lv.name}: {lv.ty.pretty()}\n```"]
                dec, has_w4001 = _find_var_storage_decision(
                    analysis, enclosing.name, lv.name, ast_node_id=lv.ast_node_id
                )
                if dec is not None and dec.storage_class != StorageClass.SCALAR:
                    parts.append(f"**Storage:** `{_format_storage_label(dec, has_w4001)}`")
                return {
                    "contents": {"kind": "markdown", "value": "\n\n".join(parts)},
                    "range": word_rng,
                }

    # 3. Contract or Struct definition / reference
    if word in contracts:
        md = _build_contract_hover(contracts[word])
        return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}

    if word in tc.structs:
        md = _build_struct_hover(tc.structs[word], tc)
        return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}

    generic_structs = _collect_source_generic_structs(analysis)
    if word in generic_structs:
        gs = generic_structs[word]
        gps = ", ".join(_format_generic_param_ast(gp) for gp in gs.generic_params)
        prefix = "" if gs.layout == "auto" else f"{gs.layout} "
        md = f"```zc\n{prefix}struct {gs.name}[{gps}]\n```\n\nGeneric struct (monomorphized per instantiation)"
        return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}

    # 4. Function definition / call
    if word in tc.fns:
        md = _build_fn_hover(tc.fns[word], analysis)
        return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}

    # Generic function present in `expanded_prog` / `raw_prog`
    source_fns = _collect_source_generic_fn_names(analysis)
    if word in source_fns:
        item = source_fns[word]
        gparams = ", ".join(_format_generic_param_ast(gp) for gp in item.generic_params)
        gp_s = f"[{gparams}]" if gparams else ""
        md = f"```zc\nfn {item.name}{gp_s}(...)\n```"
        xray = _format_fn_xray_hint(analysis, item.name)
        if xray:
            md += f"\n\n**X-Ray:** `{xray}`"
        return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}

    # 5. Extern function
    if word in tc.extern_fns:
        ef = tc.extern_fns[word]
        params_s = ", ".join(f"{p.name}: {p.ty.pretty()}" for p in ef.params)
        ret_s = "" if ef.return_type.pretty() in ("unit", "void") else f" -> {ef.return_type.pretty()}"
        hdr = f" (from `cimport \"{ef.cimport_header}\"`)" if ef.cimport_header else ""
        md = f"```zc\nextern \"C\" fn {ef.name}({params_s}){ret_s}\n```{hdr}"
        return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}

    # 6. Enum
    if word in tc.enums:
        einfo = tc.enums[word]
        kind_s = "recursive FBIP enum" if einfo.is_recursive else "flat value enum"
        vars_s = ", ".join(f"`{v.name}`" for v in einfo.variants)
        md = f"```zc\nenum {einfo.name}\n```\n\n**Kind:** {kind_s}\n\n**Variants:** {vars_s}"
        return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}

    # 7. Const
    if word in tc.consts:
        cinfo = tc.consts[word]
        val_s = f" = `{cinfo.const_int}`" if cinfo.const_int is not None else ""
        md = f"```zc\nconst {cinfo.name}: {cinfo.ty.pretty()}\n```{val_s}"
        return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}

    # 8. Opaque
    if word in tc.opaques:
        oinfo = tc.opaques[word]
        md = f"```zc\nopaque {oinfo.name}\n```"
        return {"contents": {"kind": "markdown", "value": md}, "range": word_rng}

    # 9. Fallback: local variable even if looks_like_call (e.g. closure variable `f(x)` or local array `a[i]`)
    enclosing = _find_enclosing_fn(analysis, line0)
    if enclosing is not None:
        locals_map = _collect_fn_locals(enclosing, tc)
        lv = _resolve_local_at_line(locals_map, word, line0 + 1)
        if lv is not None:
            parts = [f"```zc\n{lv.name}: {lv.ty.pretty()}\n```"]
            dec, has_w4001 = _find_var_storage_decision(
                analysis, enclosing.name, lv.name, ast_node_id=lv.ast_node_id
            )
            if dec is not None and dec.storage_class != StorageClass.SCALAR:
                parts.append(f"**Storage:** `{_format_storage_label(dec, has_w4001)}`")
            return {
                "contents": {"kind": "markdown", "value": "\n\n".join(parts)},
                "range": word_rng,
            }

    return None


def compute_definition(
    analysis: DocumentAnalysis,
    line0: int,
    char0: int,
) -> Optional[Dict[str, Any]]:
    """Resolve go-to-definition across the current file and any `import`ed files."""
    word, word_rng, prev_ch, py_start, py_end = _word_at_position(analysis.lines, line0, char0)
    if not word or word_rng is None:
        return None

    tc = analysis.tc
    line_str = analysis.lines[line0] if 0 <= line0 < len(analysis.lines) else ""

    def _loc_from_span(span: SourceSpan) -> Dict[str, Any]:
        if _same_file(span.file, analysis.filename):
            return {"uri": analysis.uri, "range": _span_to_lsp_range(span, analysis.lines)}
        return {"uri": path_to_uri(span.file), "range": _span_to_raw_lsp_range(span)}

    # 1a. Associated path `Type::word` (e.g. `FrameHeader::new`, `PacketKind::Data`)
    if prev_ch == ":" and line_str and tc is not None:
        type_name = _type_before_colon_colon(line_str, py_start)
        if type_name:
            if type_name in tc.enums and word in tc.enums[type_name].variant_map:
                return _loc_from_span(tc.enums[type_name].variant_map[word].ast_node.span)
            mangled = f"{type_name}__{word}"
            if mangled in tc.fns:
                return _loc_from_span(tc.fns[mangled].ast_node.span)

    # 1b. Member access `recv.word`: enum variant, struct field, inherent method, or UFCS fn
    if prev_ch == "." and line_str and tc is not None:
        dot_col = py_start - 1
        while dot_col >= 0 and line_str[dot_col] != ".":
            dot_col -= 1
        recv = _receiver_before_dot(line_str, dot_col) if dot_col > 0 else None
        if recv:
            recv_ty, enum_info = _resolve_receiver_type(recv, analysis, line0)
            if enum_info is not None and word in enum_info.variant_map:
                return _loc_from_span(enum_info.variant_map[word].ast_node.span)
            if isinstance(recv_ty, StructTy) and recv_ty.name in tc.structs:
                sinfo = tc.structs[recv_ty.name]
                if word in sinfo.field_map:
                    return _loc_from_span(sinfo.field_map[word].ast_node.span)
                # Inherent method `Struct__method`
                mangled = f"{sinfo.name}__{word}"
                if mangled in tc.fns:
                    return _loc_from_span(tc.fns[mangled].ast_node.span)
            if word in tc.fns:
                return _loc_from_span(tc.fns[word].ast_node.span)
            if word in tc.extern_fns:
                return _loc_from_span(tc.extern_fns[word].ast_node.span)
            source_fns = _collect_source_generic_fn_names(analysis)
            if word in source_fns:
                return _loc_from_span(source_fns[word].span)

    # Check if followed by `(` or `[` (prefer function definition over shadowed local)
    after_word = line_str[py_end:].lstrip()
    looks_like_call = after_word.startswith("(") or after_word.startswith("[")

    # 2. Local variable binding (when not a call)
    if not looks_like_call:
        enclosing = _find_enclosing_fn(analysis, line0)
        if enclosing is not None:
            locals_map = _collect_fn_locals(enclosing, tc)
            lv = _resolve_local_at_line(locals_map, word, line0 + 1)
            if lv is not None:
                return _loc_from_span(lv.span)

    # 3. Top-level symbols from typechecked program (includes imported files!)
    contracts = _collect_contracts(analysis)
    if word in contracts:
        return _loc_from_span(contracts[word].span)

    if tc is not None:
        if word in tc.fns:
            return _loc_from_span(tc.fns[word].ast_node.span)
        if word in tc.extern_fns:
            return _loc_from_span(tc.extern_fns[word].ast_node.span)
        if word in tc.structs:
            return _loc_from_span(tc.structs[word].ast_node.span)
        if word in tc.enums:
            return _loc_from_span(tc.enums[word].ast_node.span)
        if word in tc.consts:
            return _loc_from_span(tc.consts[word].ast_node.span)
        if word in tc.opaques:
            return _loc_from_span(tc.opaques[word].ast_node.span)

    # 4. Fallback to `expanded_prog` / `raw_prog` (covers contracts, generic fns/structs, & un-typechecked files)
    for prog in (analysis.expanded_prog, analysis.raw_prog):
        if prog is None:
            continue
        for item in prog.items:
            if isinstance(item, (FnDef, StructDef, EnumDef, ConstDef, OpaqueDef, ContractDecl)):
                if item.name == word:
                    return _loc_from_span(item.span)
            elif isinstance(item, ExternBlock):
                for ef in item.fns:
                    if ef.name == word:
                        return _loc_from_span(ef.span)

    return None


# ---------------------------------------------------------------------------
# Completion Engine (UFCS-Aware Dot Completion + General ZC 1.0/2.0 Completion)
# ---------------------------------------------------------------------------

_ZC_KEYWORDS: Tuple[str, ...] = (
    "fn",
    "struct",
    "contract",
    "packed",
    "soa",
    "extern",
    "enum",
    "opaque",
    "cold",
    "hot",
    "if",
    "else",
    "switch",
    "match",
    "for",
    "in",
    "while",
    "stop",
    "next",
    "break",
    "continue",
    "return",
    "and",
    "or",
    "not",
    "comptime",
    "cimport",
    "csource",
    "link",
    "import",
    "pub",
    "const",
    "mut",
    "own",
    "shared",
    "erased",
    "region",
    "parallel",
    "pipe",
    "raw",
    "none",
    "Some",
    "None",
    "Ok",
    "Err",
    "true",
    "false",
    "as",
    "let",
    "impl",
    "sizeof",
    "vararray",
    "chan",
)

_ZC_BUILTIN_TYPES: Tuple[str, ...] = (
    tuple(f"u{w}" for w in range(1, 65))
    + tuple(f"i{w}" for w in range(1, 65))
    + (
        "f32",
        "f64",
        "bool",
        "unit",
        "void",
        "cstr",
        "usize",
        "u8x16",
        "i32x4",
        "u32x4",
        "f32x4",
        "u8x32",
        "i32x8",
        "u32x8",
        "f32x8",
        "Option",
        "Result",
        "VarArray",
        "Slice",
        "MutSlice",
    )
)


def _ufcs_first_param_matches(param_ty: Type, recv_ty: Type) -> bool:
    if param_ty == recv_ty:
        return True
    if isinstance(param_ty, StructTy) and isinstance(recv_ty, StructTy):
        return param_ty.name == recv_ty.name
    if isinstance(param_ty, SliceTy) and isinstance(recv_ty, (FixedArrayTy, VarArrayTy, SliceTy)):
        return param_ty.elem == recv_ty.elem
    return False


def _fallback_guess_var_type(
    text: str, var_name: str, tc: TypeCheckResult
) -> Optional[Type]:
    """Lightweight fallback type guess when the current buffer has an incomplete `x.` edit."""
    # Match `var_name := StructName {` or `var_name: [mut] StructName`
    pat_lit = re.compile(rf"\b{re.escape(var_name)}\s*:=\s*([A-Za-z_][A-Za-z0-9_]*)\s*\{{")
    for m in pat_lit.finditer(text):
        sname = m.group(1)
        if sname in tc.structs:
            return StructTy(sname)
    pat_ann = re.compile(rf"\b{re.escape(var_name)}\s*:\s*(?:mut\s+|const\s+)?([A-Za-z_][A-Za-z0-9_]*)")
    for m in pat_ann.finditer(text):
        sname = m.group(1)
        if sname in tc.structs:
            return StructTy(sname)
    return None


def compute_completion(
    analysis: DocumentAnalysis,
    fallback_analysis: Optional[DocumentAnalysis],
    line0: int,
    char0: int,
) -> Dict[str, Any]:
    """Compute UFCS-aware dot completions, `Type::` completions, or general completions."""
    cur_lines = analysis.lines
    prefix_line = ""
    if 0 <= line0 < len(cur_lines):
        py_col = _utf16_to_py_col(cur_lines[line0], char0)
        prefix_line = cur_lines[line0][:py_col]

    # Use current typechecked analysis if available; otherwise fall back to last good snapshot
    eff = analysis if analysis.tc is not None else (fallback_analysis or analysis)
    tc = eff.tc
    source_fns = _collect_source_generic_fn_names(eff)

    # 0. Associated path completion: `<Type>::<partial>`
    cc_m = re.search(r"([A-Za-z_][A-Za-z0-9_]*)::\s*([A-Za-z0-9_]*)$", prefix_line)
    if cc_m:
        type_name = cc_m.group(1)
        partial = cc_m.group(2).lower()
        items: List[Dict[str, Any]] = []
        seen_labels: Set[str] = set()

        def _add_cc(label: str, kind: int, detail: str, sort_prefix: str = "0") -> None:
            if partial and not label.lower().startswith(partial):
                return
            if label in seen_labels:
                return
            seen_labels.add(label)
            items.append(
                {
                    "label": label,
                    "kind": kind,
                    "detail": detail,
                    "sortText": f"{sort_prefix}_{label}",
                }
            )

        if tc is not None:
            if type_name in tc.enums:
                einfo = tc.enums[type_name]
                for v in einfo.variants:
                    pl = (
                        "(" + ", ".join(p.pretty() for p in v.payload_types) + ")"
                        if v.payload_types
                        else ""
                    )
                    _add_cc(v.name, 20, f"{einfo.name}::{v.name}{pl}", sort_prefix="0")
            if type_name in tc.structs:
                prefix = f"{type_name}__"
                for fn_name, finfo in sorted(tc.fns.items()):
                    if fn_name.startswith(prefix):
                        short = fn_name[len(prefix) :]
                        _add_cc(short, 2, _format_fn_sig(finfo), sort_prefix="0")

        return {"isIncomplete": False, "items": items}

    # 1. Dot completion: `<recv>.<partial>`
    dot_m = re.search(
        r"([A-Za-z_][A-Za-z0-9_]*(?:\[[^\]]*\])?(?:\.[A-Za-z_][A-Za-z0-9_]*)*)\.\s*([A-Za-z0-9_]*)$",
        prefix_line,
    )
    if dot_m:
        recv = dot_m.group(1)
        partial = dot_m.group(2).lower()
        items = []
        seen_labels = set()

        def _add_item(
            label: str,
            kind: int,
            detail: str,
            doc: str = "",
            sort_prefix: str = "1",
        ) -> None:
            if partial and not label.lower().startswith(partial):
                return
            if label in seen_labels:
                return
            seen_labels.add(label)
            it: Dict[str, Any] = {
                "label": label,
                "kind": kind,
                "detail": detail,
                "sortText": f"{sort_prefix}_{label}",
            }
            if doc:
                it["documentation"] = doc
            items.append(it)

        if tc is not None:
            recv_ty, enum_info = _resolve_receiver_type(recv, eff, line0)
            if recv_ty is None and enum_info is None and "." not in recv:
                recv_ty = _fallback_guess_var_type(analysis.text, recv, tc)

            if enum_info is not None:
                for v in enum_info.variants:
                    pl = (
                        "(" + ", ".join(p.pretty() for p in v.payload_types) + ")"
                        if v.payload_types
                        else ""
                    )
                    _add_item(v.name, 20, f"{enum_info.name}.{v.name}{pl}", sort_prefix="0")

            if recv_ty is not None:
                recv_struct_name = (
                    recv_ty.name
                    if isinstance(recv_ty, StructTy) and recv_ty.name in tc.structs
                    else None
                )
                # Struct fields
                if recv_struct_name is not None:
                    sinfo = tc.structs[recv_struct_name]
                    for f in sinfo.fields:
                        _add_item(f.name, 5, f"{sinfo.name}.{f.name}: {f.ty.pretty()}", sort_prefix="0")

                # Built-in collection/channel dot methods
                if isinstance(recv_ty, VarArrayTy):
                    _add_item("len", 5, "i64", sort_prefix="0")
                    _add_item("push", 2, f"fn(mut self, val: {recv_ty.elem.pretty()})", sort_prefix="0")
                    _add_item("pop", 2, f"fn(mut self) -> {recv_ty.elem.pretty()}", sort_prefix="0")
                elif isinstance(recv_ty, (SliceTy, FixedArrayTy)):
                    _add_item("len", 5, "i64", sort_prefix="0")
                elif isinstance(recv_ty, ChanTy):
                    _add_item("send", 2, f"fn(self, val: {recv_ty.elem.pretty()})", sort_prefix="0")
                    _add_item("recv", 2, f"fn(self) -> Option<{recv_ty.elem.pretty()}>", sort_prefix="0")
                    _add_item("try_recv", 2, f"fn(self) -> Option<{recv_ty.elem.pretty()}>", sort_prefix="0")

                # Associated `impl` functions when receiver is a struct type name (e.g. `FrameHeader.new`)
                if recv_struct_name is not None and recv == recv_struct_name:
                    prefix = f"{recv_struct_name}__"
                    for fn_name, finfo in sorted(tc.fns.items()):
                        if fn_name.startswith(prefix):
                            short = fn_name[len(prefix) :]
                            sig = _format_fn_sig(finfo).replace(f"fn {fn_name}(", f"fn {short}(", 1)
                            _add_item(
                                short,
                                2,
                                f"(assoc fn) {sig}",
                                doc=f"Associated function `{recv_struct_name}.{short}` -> `{sig}`",
                                sort_prefix="0",
                            )

                # Inherent methods & UFCS functions in scope whose 1st parameter matches `recv_ty`
                for fn_name, finfo in sorted(tc.fns.items()):
                    if not finfo.params:
                        continue
                    if not _ufcs_first_param_matches(finfo.params[0].ty, recv_ty):
                        continue
                    owner, display_name = _unmangle_fn_name(fn_name, tc, source_fns)
                    if owner is not None:
                        if owner != recv_struct_name:
                            continue
                        sig = _format_fn_sig(finfo).replace(f"fn {fn_name}(", f"fn {display_name}(", 1)
                        _add_item(
                            display_name,
                            2,
                            f"(method) {sig}",
                            doc=f"Method `{owner}::{display_name}` -> `{sig}`",
                            sort_prefix="0",
                        )
                    else:
                        sig = _format_fn_sig(finfo).replace(f"fn {fn_name}(", f"fn {display_name}(", 1)
                        _add_item(
                            display_name,
                            3,
                            f"(UFCS fn) {sig}",
                            doc=f"UFCS call `{recv}.{display_name}(...)` -> `{sig}`",
                            sort_prefix="1",
                        )
                for ef_name, ef in sorted(tc.extern_fns.items()):
                    if not ef.params:
                        continue
                    if _ufcs_first_param_matches(ef.params[0].ty, recv_ty):
                        p_s = ", ".join(f"{p.name}: {p.ty.pretty()}" for p in ef.params)
                        r_s = "" if ef.return_type.pretty() in ("unit", "void") else f" -> {ef.return_type.pretty()}"
                        _add_item(
                            ef_name,
                            3,
                            f"(UFCS fn) extern fn {ef_name}({p_s}){r_s}",
                            sort_prefix="2",
                        )

        return {"isIncomplete": False, "items": items}

    # 2. General completion
    word_m = re.search(r"([A-Za-z_][A-Za-z0-9_]*)$", prefix_line)
    partial = word_m.group(1).lower() if word_m else ""
    items = []
    seen: Set[str] = set()

    def _add_gen(label: str, kind: int, detail: str, sort_prefix: str = "2") -> None:
        if partial and not label.lower().startswith(partial):
            return
        if label in seen:
            return
        seen.add(label)
        items.append(
            {
                "label": label,
                "kind": kind,
                "detail": detail,
                "sortText": f"{sort_prefix}_{label}",
            }
        )

    # Enclosing locals
    if tc is not None:
        enclosing = _find_enclosing_fn(eff, line0)
        if enclosing is not None:
            for lname, entries in sorted(_collect_fn_locals(enclosing, tc).items()):
                _add_gen(lname, 6, entries[-1].ty.pretty(), sort_prefix="0")

        # Top-level symbols (unmangled: hide `Struct__method`, collapse generic monomorphizations)
        for fn_name, finfo in sorted(tc.fns.items()):
            owner, display_name = _unmangle_fn_name(fn_name, tc, source_fns)
            if owner is not None:
                continue
            sig = _format_fn_sig(finfo).replace(f"fn {fn_name}(", f"fn {display_name}(", 1)
            _add_gen(display_name, 3, sig, sort_prefix="1")
        for g_name in sorted(source_fns.keys()):
            _add_gen(g_name, 3, f"fn {g_name}(...)", sort_prefix="1")
        for ef_name, ef in sorted(tc.extern_fns.items()):
            _add_gen(ef_name, 3, f"extern fn {ef_name}", sort_prefix="1")
        for s_name, sinfo in sorted(tc.structs.items()):
            _add_gen(s_name, 22, f"{sinfo.layout} struct (sizeof = {sinfo.c_size} B)", sort_prefix="1")
        for gs_name, gs in sorted(_collect_source_generic_structs(eff).items()):
            gps = ", ".join(_format_generic_param_ast(gp) for gp in gs.generic_params)
            _add_gen(gs_name, 22, f"{gs.layout} struct {gs_name}[{gps}]", sort_prefix="1")
        for c_name, cdecl in sorted(_collect_contracts(eff).items()):
            tps = ", ".join(_format_generic_param_ast(gp) for gp in cdecl.type_params)
            _add_gen(c_name, 8, f"contract {c_name}[{tps}]", sort_prefix="1")
        for e_name in sorted(tc.enums.keys()):
            _add_gen(e_name, 13, f"enum {e_name}", sort_prefix="1")
        for c_name, cinfo in sorted(tc.consts.items()):
            _add_gen(c_name, 21, f"const {cinfo.ty.pretty()}", sort_prefix="1")
        for o_name in sorted(tc.opaques.keys()):
            _add_gen(o_name, 7, f"opaque {o_name}", sort_prefix="1")

    for kw in _ZC_KEYWORDS:
        _add_gen(kw, 14, "keyword", sort_prefix="2")
    for bt in _ZC_BUILTIN_TYPES:
        _add_gen(bt, 25, "built-in type", sort_prefix="3")

    return {"isIncomplete": False, "items": items}


def compute_formatting(text: str, filename: str) -> List[Dict[str, Any]]:
    """Return LSP `TextEdit[]` formatting the full document via `zclang.formatter`."""
    formatted = format_source(text, filename=filename)
    if formatted == text:
        return []
    raw_lines = text.split("\n")
    end_line = len(raw_lines) - 1
    last_line = raw_lines[-1].rstrip("\r")
    end_char = _py_to_utf16_col(last_line, len(last_line))
    return [
        {
            "range": {
                "start": {"line": 0, "character": 0},
                "end": {"line": end_line, "character": end_char},
            },
            "newText": formatted,
        }
    ]


# ---------------------------------------------------------------------------
# Code Actions (`textDocument/codeAction` Quick-Fixes)
# ---------------------------------------------------------------------------


def _lsp_pos_tuple(pos: Dict[str, Any]) -> Tuple[int, int]:
    return (int(pos.get("line", 0)), int(pos.get("character", 0)))


def _ranges_overlap(r1: Dict[str, Any], r2: Dict[str, Any]) -> bool:
    s1 = _lsp_pos_tuple(r1.get("start") or {})
    e1 = _lsp_pos_tuple(r1.get("end") or {})
    s2 = _lsp_pos_tuple(r2.get("start") or {})
    e2 = _lsp_pos_tuple(r2.get("end") or {})
    return s1 <= e2 and s2 <= e1


def _format_type_expr_with_subst(te: TypeExpr, subst_name: str, concrete: str) -> str:
    if isinstance(te, PrimType):
        return te.name
    if isinstance(te, NamedType):
        base = concrete if te.name == subst_name else te.name
        if te.type_args:
            args_s = ", ".join(
                _format_type_expr_with_subst(a, subst_name, concrete)
                if isinstance(a, TypeExpr)
                else str(a)
                for a in te.type_args
            )
            return f"{base}[{args_s}]"
        return base
    if isinstance(te, FixedArrayType):
        return f"{_format_type_expr_with_subst(te.elem, subst_name, concrete)}[{te.size}]"
    if isinstance(te, VarArrayType):
        cap_s = "" if te.cap is None else str(te.cap)
        return f"{_format_type_expr_with_subst(te.elem, subst_name, concrete)}[..{cap_s}]"
    if isinstance(te, SliceType):
        prefix = "" if te.is_mut else "const "
        return f"{prefix}{_format_type_expr_with_subst(te.elem, subst_name, concrete)}[]"
    if isinstance(te, ChanType):
        cap_s = f"[{te.cap}]" if te.cap is not None else ""
        return f"pipe {_format_type_expr_with_subst(te.elem, subst_name, concrete)}{cap_s}"
    if isinstance(te, OptionType):
        return f"?{_format_type_expr_with_subst(te.elem, subst_name, concrete)}"
    if isinstance(te, ResultType):
        ok_s = _format_type_expr_with_subst(te.ok_type, subst_name, concrete)
        err_s = _format_type_expr_with_subst(te.err_type, subst_name, concrete)
        return f"{ok_s} ! {err_s}"
    if isinstance(te, PtrType):
        prefix = "const *" if te.is_const else "*"
        return f"{prefix}{_format_type_expr_with_subst(te.elem, subst_name, concrete)}"
    if isinstance(te, RefType):
        return f"&{_format_type_expr_with_subst(te.elem, subst_name, concrete)}"
    if isinstance(te, TupleType):
        return (
            "("
            + ", ".join(
                _format_type_expr_with_subst(e, subst_name, concrete) for e in te.elems
            )
            + ")"
        )
    if isinstance(te, FnType):
        ps = ", ".join(
            _format_type_expr_with_subst(p, subst_name, concrete) for p in te.params
        )
        rs = (
            f" -> {_format_type_expr_with_subst(te.return_type, subst_name, concrete)}"
            if te.return_type is not None
            else ""
        )
        return f"fn({ps}){rs}"
    return "?"


def _canonicalize_contract_type_str(ty_s: str) -> str:
    """Convert pretty-printed compiler type strings to canonical ZC syntax."""
    s = ty_s.strip()
    m_res = re.match(r"^Result<(.+),\s*([^,<>]+)>$", s)
    if m_res:
        return (
            f"{_canonicalize_contract_type_str(m_res.group(1))} ! "
            f"{_canonicalize_contract_type_str(m_res.group(2))}"
        )
    m_opt = re.match(r"^Option<(.+)>$", s)
    if m_opt:
        return f"?{_canonicalize_contract_type_str(m_opt.group(1))}"
    m_sl = re.match(r"^Slice<(.+)>$", s)
    if m_sl:
        return f"const {_canonicalize_contract_type_str(m_sl.group(1))}[]"
    m_msl = re.match(r"^MutSlice<(.+)>$", s)
    if m_msl:
        return f"{_canonicalize_contract_type_str(m_msl.group(1))}[]"
    m_ptr = re.match(r"^ptr<(.+)>$", s)
    if m_ptr:
        return f"*{_canonicalize_contract_type_str(m_ptr.group(1))}"
    return s


def _split_top_level_commas(text: str) -> List[str]:
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    for ch in text:
        if ch in "(<[":
            depth += 1
        elif ch in ")>]":
            if depth > 0:
                depth -= 1
        elif ch == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
            continue
        cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _build_contract_method_skeleton(
    analysis: DocumentAnalysis,
    concrete_ty: str,
    contract_name: str,
    exp_sig: str,
) -> Tuple[str, str]:
    """Return `(method_name, canonical_fn_skeleton)` for a missing `E2011` contract method."""
    m_sig = re.match(r"^fn\s+([A-Za-z_][A-Za-z0-9_]*)\((.*)\)(?:\s*->\s*(.+))?$", exp_sig.strip())
    method_name = m_sig.group(1) if m_sig else "method"

    contracts = _collect_contracts(analysis)
    cdecl = contracts.get(contract_name)
    if cdecl is not None and len(cdecl.type_params) == 1:
        tp_name = cdecl.type_params[0].name
        for cm in cdecl.methods:
            if cm.name == method_name:
                p_strs: List[str] = []
                for cp in cm.params:
                    ty_s = _format_type_expr_with_subst(cp.type_expr, tp_name, concrete_ty)
                    if isinstance(cp.type_expr, RefType):
                        p_strs.append(f"{cp.name}: {ty_s}")
                    elif isinstance(cp.type_expr, SliceType):
                        p_strs.append(f"{cp.name}: {ty_s}")
                    elif cp.is_mut:
                        p_strs.append(f"{cp.name}: &{ty_s}")
                    else:
                        p_strs.append(f"{cp.name}: {ty_s}")
                ret_s = ""
                if cm.return_type is not None:
                    r_ty = _format_type_expr_with_subst(cm.return_type, tp_name, concrete_ty)
                    if r_ty not in ("unit", "void"):
                        ret_s = f" -> {r_ty}"
                header = f"fn {cm.name}({', '.join(p_strs)}){ret_s}"
                body = f"    // TODO: implement `{contract_name}.{cm.name}` for `{concrete_ty}`"
                return cm.name, f"{header} {{\n{body}\n}}"

    # Fallback when ContractDecl AST is unavailable: synthesize from `exp_sig`
    p_strs = []
    ret_s = ""
    if m_sig:
        raw_params = _split_top_level_commas(m_sig.group(2))
        for idx, raw_p in enumerate(raw_params):
            is_ref = raw_p.startswith("&")
            is_mut = raw_p.startswith("mut ")
            ty_part = raw_p[1:].strip() if is_ref else (raw_p[4:].strip() if is_mut else raw_p)
            canon_ty = _canonicalize_contract_type_str(ty_part)
            pname = "self_val" if idx == 0 else f"arg{idx}"
            if is_ref or (is_mut and not canon_ty.endswith("[]")):
                p_strs.append(f"{pname}: &{canon_ty}")
            else:
                p_strs.append(f"{pname}: {canon_ty}")
        if m_sig.group(3):
            canon_ret = _canonicalize_contract_type_str(m_sig.group(3))
            if canon_ret not in ("unit", "void"):
                ret_s = f" -> {canon_ret}"
    header = f"fn {method_name}({', '.join(p_strs)}){ret_s}"
    body = f"    // TODO: implement `{contract_name}.{method_name}` for `{concrete_ty}`"
    return method_name, f"{header} {{\n{body}\n}}"


def _find_contract_skeleton_insert_line(
    analysis: DocumentAnalysis, concrete_ty: str, fallback_line0: int
) -> int:
    """Choose a clean 0-based insertion line right after `struct/enum <concrete_ty>` or enclosing `fn`."""
    for prog in (analysis.expanded_prog, analysis.raw_prog):
        if prog is None:
            continue
        for item in prog.items:
            if isinstance(item, (StructDef, EnumDef)) and item.name == concrete_ty:
                if _same_file(item.span.file, analysis.filename):
                    return min(len(analysis.lines), max(0, item.span.end_line))
    enclosing = _find_enclosing_fn(analysis, fallback_line0)
    if enclosing is not None and _same_file(enclosing.span.file, analysis.filename):
        return max(0, enclosing.span.start_line - 1)
    return len(analysis.lines)


def _leading_whitespace(line: str) -> str:
    idx = 0
    while idx < len(line) and line[idx] in (" ", "\t"):
        idx += 1
    return line[:idx]


def compute_code_actions(
    analysis: DocumentAnalysis,
    req_range: Dict[str, Any],
    context: Optional[Dict[str, Any]] = None,
) -> List[Dict[str, Any]]:
    """Compute LSP `CodeAction[]` Quick-Fixes for `E4002`/`W4002`, `W4001`, `E5001`, and `E2011`."""
    ctx = context if isinstance(context, dict) else {}
    only = ctx.get("only")
    if isinstance(only, list) and only:
        if not any(k == "" or k == "quickfix" or str(k).startswith("quickfix.") for k in only):
            return []

    actions: List[Dict[str, Any]] = []
    lines = analysis.lines

    # Gather LSP diagnostics from analysis + client context (deduplicated by code & range)
    all_diags: List[Dict[str, Any]] = [
        _diag_to_lsp(d, analysis.filename, lines) for d in analysis.diagnostics
    ]
    seen_diag_keys: Set[Tuple[str, Tuple[int, int], Tuple[int, int]]] = {
        (
            str(d.get("code", "")),
            _lsp_pos_tuple(d["range"]["start"]),
            _lsp_pos_tuple(d["range"]["end"]),
        )
        for d in all_diags
    }
    ctx_diags = ctx.get("diagnostics")
    if isinstance(ctx_diags, list):
        for cd in ctx_diags:
            if not isinstance(cd, dict) or "range" not in cd:
                continue
            key = (
                str(cd.get("code", "")),
                _lsp_pos_tuple(cd["range"].get("start") or {}),
                _lsp_pos_tuple(cd["range"].get("end") or {}),
            )
            if key not in seen_diag_keys:
                seen_diag_keys.add(key)
                all_diags.append(cd)

    # 0. Structured `DiagnosticFix` quick-fixes attached directly to compiler diagnostics
    seen_fix_titles: Set[Tuple[str, str]] = set()
    for cdiag in analysis.diagnostics:
        if not cdiag.fixes:
            continue
        diag_rng = (
            _span_to_lsp_range(cdiag.span, lines)
            if (cdiag.span is not None and _same_file(cdiag.span.file, analysis.filename))
            else {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}
        )
        if not _ranges_overlap(diag_rng, req_range):
            continue
        lsp_diag = _diag_to_lsp(cdiag, analysis.filename, lines)
        for fx in cdiag.fixes:
            if not fx.edits:
                continue
            dedup_key = (cdiag.code, fx.title)
            if dedup_key in seen_fix_titles:
                continue
            seen_fix_titles.add(dedup_key)
            changes: Dict[str, List[Dict[str, Any]]] = {}
            for ed in fx.edits:
                ed_span = SourceSpan(
                    file=ed.file or analysis.filename,
                    start_line=ed.start_line,
                    start_col=ed.start_col,
                    end_line=ed.end_line,
                    end_col=ed.end_col,
                )
                if not ed.file or _same_file(ed.file, analysis.filename):
                    ed_uri = analysis.uri
                    ed_rng = _span_to_lsp_range(ed_span, lines)
                else:
                    ed_uri = path_to_uri(ed.file)
                    ed_rng = _span_to_raw_lsp_range(ed_span)
                changes.setdefault(ed_uri, []).append(
                    {"range": ed_rng, "newText": ed.new_text}
                )
            actions.append(
                {
                    "title": fx.title,
                    "kind": "quickfix",
                    "diagnostics": [lsp_diag],
                    "edit": {"changes": changes},
                }
            )

    # 0b. `E2090` Typed/Synthesis Hole 1-click `zc synth` Quick-Fix
    if analysis.hole_report is not None and analysis.hole_report.holes:
        seen_hole_idxs: Set[int] = set()
        for ih in analysis.hole_report.holes:
            if ih.index in seen_hole_idxs:
                continue
            if not _same_file(ih.span.file, analysis.filename):
                continue
            h_rng = _span_to_lsp_range(ih.span, lines)
            if not _ranges_overlap(h_rng, req_range):
                continue
            seen_hole_idxs.add(ih.index)
            try:
                sol = synthesize_hole(analysis.text, analysis.filename, ih)
            except Exception:
                continue
            if sol.verified and sol.edit is not None:
                ed = sol.edit
                ed_span = SourceSpan(
                    file=ed.file or analysis.filename,
                    start_line=ed.start_line,
                    start_col=ed.start_col,
                    end_line=ed.end_line,
                    end_col=ed.end_col,
                )
                ed_rng = _span_to_lsp_range(ed_span, lines)
                matched_e2090 = [
                    d
                    for d in all_diags
                    if str(d.get("code", "")) == "E2090"
                    and _ranges_overlap(d["range"], h_rng)
                ]
                synth_action: Dict[str, Any] = {
                    "title": "Synthesize verified expression (zc synth)",
                    "kind": "quickfix",
                    "isPreferred": True,
                    "edit": {
                        "changes": {
                            analysis.uri: [
                                {"range": ed_rng, "newText": ed.new_text}
                            ]
                        }
                    },
                }
                if matched_e2090:
                    synth_action["diagnostics"] = matched_e2090
                actions.append(synth_action)

    # 1. `E4002` / `W4002`: Canonical syntax 1-click replacements
    for fix in analysis.strict_fixes:
        if fix.replacement is None:
            continue
        fix_span = SourceSpan(
            file=analysis.filename,
            start_line=fix.line,
            start_col=fix.col,
            end_line=fix.end_line,
            end_col=fix.end_col,
        )
        fix_rng = _span_to_lsp_range(fix_span, lines)
        if not _ranges_overlap(fix_rng, req_range):
            continue
        matched = [
            d
            for d in all_diags
            if str(d.get("code", "")) in ("E4002", "W4002")
            and _ranges_overlap(d["range"], fix_rng)
        ]
        action: Dict[str, Any] = {
            "title": fix.title,
            "kind": "quickfix",
            "edit": {
                "changes": {
                    analysis.uri: [
                        {"range": fix_rng, "newText": fix.replacement}
                    ]
                }
            },
        }
        if matched:
            action["diagnostics"] = matched
        actions.append(action)

    seen_w4001_lines: Set[int] = set()
    seen_e5001_lines: Set[int] = set()
    seen_e2011_keys: Set[Tuple[str, str, str]] = set()

    for diag in all_diags:
        code = str(diag.get("code", ""))
        d_rng = diag.get("range")
        if not isinstance(d_rng, dict) or not _ranges_overlap(d_rng, req_range):
            continue
        msg = str(diag.get("message", ""))
        d_line = max(0, min(int((d_rng.get("start") or {}).get("line", 0)), max(0, len(lines) - 1)))

        # 2. `W4001` (`PackedCompact` spillover): insert `#[storage(packed)]\n`
        if code == "W4001":
            if d_line in seen_w4001_lines:
                continue
            seen_w4001_lines.add(d_line)
            line_txt = lines[d_line] if d_line < len(lines) else ""
            indent = _leading_whitespace(line_txt)
            m_var = re.search(r"dynamic array `([^`]+)`", msg)
            var_label = f" on `{m_var.group(1)}`" if m_var else ""
            actions.append(
                {
                    "title": f"Insert `#[storage(packed)]`{var_label}",
                    "kind": "quickfix",
                    "diagnostics": [diag],
                    "edit": {
                        "changes": {
                            analysis.uri: [
                                {
                                    "range": {
                                        "start": {"line": d_line, "character": 0},
                                        "end": {"line": d_line, "character": 0},
                                    },
                                    "newText": f"{indent}#[storage(packed)]\n",
                                }
                            ]
                        }
                    },
                }
            )
            continue

        # 3. `E5001` (Unbounded AARA loop / budget): bounded loop or budget quick-fix
        if code == "E5001":
            if d_line in seen_e5001_lines:
                continue
            seen_e5001_lines.add(d_line)
            line_txt = lines[d_line] if d_line < len(lines) else ""
            indent = _leading_whitespace(line_txt)

            # 3a. `for <var> in <lo>..<hi> {` -> `for <var> in <lo>..min(<hi>, 1024) {`
            m_for = re.search(
                r"\bfor\s+([A-Za-z_][A-Za-z0-9_]*)\s+in\s+([^\s.]+)\.\.([^\{]+?)\s*\{",
                line_txt,
            )
            if m_for:
                hi_raw = m_for.group(3).strip()
                hi_start = m_for.start(3)
                hi_end = m_for.end(3)
                # Trim trailing whitespace inside group 3
                while hi_end > hi_start and line_txt[hi_end - 1] in (" ", "\t"):
                    hi_end -= 1
                while hi_start < hi_end and line_txt[hi_start] in (" ", "\t"):
                    hi_start += 1
                hi_rng = {
                    "start": {"line": d_line, "character": _py_to_utf16_col(line_txt, hi_start)},
                    "end": {"line": d_line, "character": _py_to_utf16_col(line_txt, hi_end)},
                }
                actions.append(
                    {
                        "title": f"Bound loop with `min({hi_raw}, 1024)` for AARA verification",
                        "kind": "quickfix",
                        "diagnostics": [diag],
                        "edit": {
                            "changes": {
                                analysis.uri: [
                                    {"range": hi_rng, "newText": f"min({hi_raw}, 1024)"}
                                ]
                            }
                        },
                    }
                )
                continue

            # 3b. `while <cond> {` -> bounded `for _i in 0..1024 {\n    if not (<cond>) => stop`
            m_while = re.match(r"^(\s*)while\s+(.+?)\s*\{(.*)$", line_txt)
            if m_while:
                w_indent = m_while.group(1)
                w_cond = m_while.group(2).strip()
                w_rest = m_while.group(3)
                body_indent = f"{w_indent}    "
                new_hdr = f"{w_indent}for _i in 0..1024 {{\n{body_indent}if not ({w_cond}) => stop{w_rest}"
                line_rng = {
                    "start": {"line": d_line, "character": 0},
                    "end": {"line": d_line, "character": _py_to_utf16_col(line_txt, len(line_txt))},
                }
                actions.append(
                    {
                        "title": "Replace unbounded `while` with bounded `for _i in 0..1024` loop",
                        "kind": "quickfix",
                        "diagnostics": [diag],
                        "edit": {
                            "changes": {
                                analysis.uri: [
                                    {"range": line_rng, "newText": new_hdr}
                                ]
                            }
                        },
                    }
                )
                continue

            # 3c. `#[aara(budget = N)]` below LP minimum
            m_bud = re.search(r"budget\s+(\d+)\s+B", msg)
            if m_bud:
                cur_b = int(m_bud.group(1))
                new_b = max(cur_b * 2, 1024)
                search_start = max(0, d_line - 3)
                search_end = min(len(lines), d_line + 2)
                replaced_bud = False
                for ln_i in range(search_start, search_end):
                    m_attr = re.search(r"\bbudget\s*=\s*(\d+)", lines[ln_i])
                    if m_attr:
                        b_rng = {
                            "start": {
                                "line": ln_i,
                                "character": _py_to_utf16_col(lines[ln_i], m_attr.start(1)),
                            },
                            "end": {
                                "line": ln_i,
                                "character": _py_to_utf16_col(lines[ln_i], m_attr.end(1)),
                            },
                        }
                        actions.append(
                            {
                                "title": f"Increase AARA stack budget to `{new_b}` B",
                                "kind": "quickfix",
                                "diagnostics": [diag],
                                "edit": {
                                    "changes": {
                                        analysis.uri: [
                                            {"range": b_rng, "newText": str(new_b)}
                                        ]
                                    }
                                },
                            }
                        )
                        replaced_bud = True
                        break
                if replaced_bud:
                    continue

            # 3d. General E5001 fallback: insert explicit upper-bound guard above diagnostic line
            actions.append(
                {
                    "title": "Insert AARA upper-bound guard (`MAX_N = 1024`)",
                    "kind": "quickfix",
                    "diagnostics": [diag],
                    "edit": {
                        "changes": {
                            analysis.uri: [
                                {
                                    "range": {
                                        "start": {"line": d_line, "character": 0},
                                        "end": {"line": d_line, "character": 0},
                                    },
                                    "newText": f"{indent}// TODO(AARA): bound loop or allocation (e.g. `0..min(n, 1024)`)\n",
                                }
                            ]
                        }
                    },
                }
            )
            continue

        # 4. `E2011` (Missing `contract` method): insert exact UFCS function skeleton
        if code == "E2011":
            m_miss = re.search(
                r"type `([^`]+)` does not satisfy contract `([^`]+)` required by `[^`]+`: "
                r"missing required function `([^`]+)`",
                msg,
            )
            if m_miss:
                concrete_ty = m_miss.group(1)
                contract_name = m_miss.group(2)
                exp_sig = m_miss.group(3)
                e_key = (concrete_ty, contract_name, exp_sig)
                if e_key in seen_e2011_keys:
                    continue
                seen_e2011_keys.add(e_key)
                method_name, skeleton = _build_contract_method_skeleton(
                    analysis, concrete_ty, contract_name, exp_sig
                )
                ins_line = _find_contract_skeleton_insert_line(analysis, concrete_ty, d_line)
                if ins_line >= len(lines):
                    ins_text = f"\n{skeleton}\n"
                    last_ln = max(0, len(lines) - 1)
                    last_ch = _py_to_utf16_col(lines[last_ln], len(lines[last_ln])) if lines else 0
                    ins_rng = {
                        "start": {"line": last_ln, "character": last_ch},
                        "end": {"line": last_ln, "character": last_ch},
                    }
                else:
                    ins_text = f"\n{skeleton}\n"
                    ins_rng = {
                        "start": {"line": ins_line, "character": 0},
                        "end": {"line": ins_line, "character": 0},
                    }
                actions.append(
                    {
                        "title": f"Implement missing `{contract_name}` method `fn {method_name}` for `{concrete_ty}`",
                        "kind": "quickfix",
                        "diagnostics": [diag],
                        "edit": {
                            "changes": {
                                analysis.uri: [
                                    {"range": ins_rng, "newText": ins_text}
                                ]
                            }
                        },
                    }
                )
            continue

    return actions


# ---------------------------------------------------------------------------
# Stateful LSP Server Loop
# ---------------------------------------------------------------------------


class ZcLspServer:
    """Pure-stdlib JSON-RPC 2.0 Language Server for ZC."""

    def __init__(
        self,
        in_stream: Optional[BinaryIO] = None,
        out_stream: Optional[BinaryIO] = None,
    ) -> None:
        self.in_stream: BinaryIO = in_stream if in_stream is not None else sys.stdin.buffer
        self.out_stream: BinaryIO = out_stream if out_stream is not None else sys.stdout.buffer
        self.documents: Dict[str, str] = {}
        self.analyses: Dict[str, DocumentAnalysis] = {}
        self.last_good: Dict[str, DocumentAnalysis] = {}
        self.shutdown_requested: bool = False
        self.exited: bool = False
        self.exit_code: int = 0

    def _send_response(self, req_id: Any, result: Any) -> None:
        write_message(self.out_stream, {"jsonrpc": "2.0", "id": req_id, "result": result})

    def _send_error(self, req_id: Any, code: int, message: str) -> None:
        write_message(
            self.out_stream,
            {"jsonrpc": "2.0", "id": req_id, "error": {"code": code, "message": message}},
        )

    def _send_notification(self, method: str, params: Dict[str, Any]) -> None:
        write_message(self.out_stream, {"jsonrpc": "2.0", "method": method, "params": params})

    def _analyze_and_publish(self, uri: str, text: str) -> None:
        self.documents[uri] = text
        analysis = analyze_document(uri, text)
        self.analyses[uri] = analysis
        if analysis.tc is not None:
            self.last_good[uri] = analysis
        lsp_diags = [
            _diag_to_lsp(d, analysis.filename, analysis.lines)
            for d in analysis.diagnostics
        ]
        self._send_notification(
            "textDocument/publishDiagnostics",
            {"uri": uri, "diagnostics": lsp_diags},
        )

    def _get_analysis(self, uri: str) -> Optional[DocumentAnalysis]:
        if uri in self.analyses:
            return self.analyses[uri]
        if uri in self.documents:
            analysis = analyze_document(uri, self.documents[uri])
            self.analyses[uri] = analysis
            if analysis.tc is not None:
                self.last_good[uri] = analysis
            return analysis
        return None

    def handle_message(self, msg: Dict[str, Any]) -> None:
        if not isinstance(msg, dict):
            return
        method = msg.get("method")
        req_id = msg.get("id")
        raw_params = msg.get("params")
        params: Dict[str, Any] = raw_params if isinstance(raw_params, dict) else {}

        if method == "initialize":
            self._send_response(
                req_id,
                {
                    "capabilities": {
                        "textDocumentSync": {
                            "openClose": True,
                            "change": 1,  # Full document sync
                            "save": {"includeText": True},
                        },
                        "inlayHintProvider": True,
                        "hoverProvider": True,
                        "definitionProvider": True,
                        "completionProvider": {
                            "triggerCharacters": [".", ":"],
                            "resolveProvider": False,
                        },
                        "documentFormattingProvider": True,
                        "codeActionProvider": {
                            "codeActionKinds": ["quickfix"],
                        },
                    },
                    "serverInfo": {"name": "zc-lsp", "version": "1.0.0"},
                },
            )
            return

        if method == "initialized":
            return

        if method == "shutdown":
            self.shutdown_requested = True
            self._send_response(req_id, None)
            return

        if method == "exit":
            self.exited = True
            self.exit_code = 0 if self.shutdown_requested else 1
            return

        # Notifications
        if method == "textDocument/didOpen":
            td = params.get("textDocument") or {}
            uri = td.get("uri", "")
            text = td.get("text", "")
            if uri:
                self._analyze_and_publish(uri, text)
            return

        if method == "textDocument/didChange":
            td = params.get("textDocument") or {}
            uri = td.get("uri", "")
            changes = params.get("contentChanges") or []
            if uri and changes:
                # Full sync: last change carries full document text
                new_text = changes[-1].get("text", "")
                self._analyze_and_publish(uri, new_text)
            return

        if method == "textDocument/didSave":
            td = params.get("textDocument") or {}
            uri = td.get("uri", "")
            text = params.get("text")
            if uri:
                if text is None:
                    if uri in self.documents:
                        text = self.documents[uri]
                    else:
                        disk_path = Path(uri_to_path(uri))
                        if disk_path.is_file():
                            text = disk_path.read_text(encoding="utf-8", errors="replace")
                        else:
                            return
                self._analyze_and_publish(uri, text)
            return

        if method == "textDocument/didClose":
            td = params.get("textDocument") or {}
            uri = td.get("uri", "")
            if uri:
                self.documents.pop(uri, None)
                self.analyses.pop(uri, None)
                self.last_good.pop(uri, None)
                self._send_notification(
                    "textDocument/publishDiagnostics",
                    {"uri": uri, "diagnostics": []},
                )
            return

        # Requests
        if method == "textDocument/inlayHint":
            uri = (params.get("textDocument") or {}).get("uri", "")
            req_range = params.get("range")
            analysis = self._get_analysis(uri)
            if analysis is None:
                self._send_response(req_id, [])
                return
            hints = compute_inlay_hints(analysis, req_range=req_range)
            self._send_response(req_id, hints)
            return

        if method == "textDocument/hover":
            uri = (params.get("textDocument") or {}).get("uri", "")
            pos = params.get("position") or {}
            line0 = int(pos.get("line", 0))
            char0 = int(pos.get("character", 0))
            analysis = self._get_analysis(uri)
            if analysis is None:
                self._send_response(req_id, None)
                return
            hover = compute_hover(analysis, line0, char0)
            self._send_response(req_id, hover)
            return

        if method == "textDocument/definition":
            uri = (params.get("textDocument") or {}).get("uri", "")
            pos = params.get("position") or {}
            line0 = int(pos.get("line", 0))
            char0 = int(pos.get("character", 0))
            analysis = self._get_analysis(uri)
            if analysis is None:
                self._send_response(req_id, None)
                return
            defn = compute_definition(analysis, line0, char0)
            self._send_response(req_id, defn)
            return

        if method == "textDocument/completion":
            uri = (params.get("textDocument") or {}).get("uri", "")
            pos = params.get("position") or {}
            line0 = int(pos.get("line", 0))
            char0 = int(pos.get("character", 0))
            analysis = self._get_analysis(uri)
            if analysis is None:
                self._send_response(req_id, {"isIncomplete": False, "items": []})
                return
            comp = compute_completion(analysis, self.last_good.get(uri), line0, char0)
            self._send_response(req_id, comp)
            return

        if method == "textDocument/formatting":
            uri = (params.get("textDocument") or {}).get("uri", "")
            text = self.documents.get(uri)
            if text is None:
                self._send_response(req_id, [])
                return
            edits = compute_formatting(text, uri_to_path(uri))
            self._send_response(req_id, edits)
            return

        if method == "textDocument/codeAction":
            uri = (params.get("textDocument") or {}).get("uri", "")
            req_range = params.get("range") or {
                "start": {"line": 0, "character": 0},
                "end": {"line": 0, "character": 0},
            }
            context = params.get("context")
            analysis = self._get_analysis(uri)
            if analysis is None:
                self._send_response(req_id, [])
                return
            code_actions = compute_code_actions(analysis, req_range, context=context)
            self._send_response(req_id, code_actions)
            return

        # Unknown request vs notification
        if req_id is not None:
            self._send_error(req_id, -32601, f"Method not found: {method}")

    def run(self) -> int:
        """Main stdio JSON-RPC 2.0 event loop."""
        while not self.exited:
            try:
                msg = read_message(self.in_stream)
            except Exception:
                # Ignore malformed framing and continue safely unless EOF
                continue
            if msg is None:
                break
            try:
                self.handle_message(msg)
            except Exception as exc:
                req_id = msg.get("id") if isinstance(msg, dict) else None
                if req_id is not None:
                    self._send_error(req_id, -32603, f"Internal LSP error: {exc}")
        return self.exit_code


def main(argv: Optional[Sequence[str]] = None) -> int:
    if argv is not None or len(sys.argv) > 1:
        parser = argparse.ArgumentParser(
            prog="zc lsp",
            description="ZC Language Server Protocol (JSON-RPC 2.0 over stdio)",
        )
        parser.parse_args(list(argv) if argv is not None else None)
    server = ZcLspServer()
    return server.run()


if __name__ == "__main__":
    raise SystemExit(main())
