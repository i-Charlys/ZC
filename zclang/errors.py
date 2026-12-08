"""Diagnostics, source spans, exit codes, and error formatting for ZcLang."""

from __future__ import annotations

from dataclasses import dataclass, field
import json
from pathlib import Path
import re
from typing import (
    Any,
    Dict,
    List,
    Mapping,
    Optional,
    Sequence,
    Set,
    Tuple,
    Union,
)


EXIT_OK = 0
EXIT_CLI_IO = 1
EXIT_SYNTAX = 2
EXIT_TYPE = 3
EXIT_QTT_REGION = 4
EXIT_STORAGE = 5
EXIT_AARA = 6
EXIT_C11_BACKEND = 7

_ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")


def _strip_ansi(text: str) -> str:
    return _ANSI_RE.sub("", text)


@dataclass(frozen=True)
class SourceSpan:
    """1-based line/column and 0-based byte/char offset span in a source file."""

    file: str
    start_line: int
    start_col: int
    end_line: int
    end_col: int
    start_offset: int = 0
    end_offset: int = 0

    def merge(self, other: SourceSpan) -> SourceSpan:
        """Return the smallest span covering both `self` and `other`."""
        if self.file != other.file:
            return self
        if (self.start_line, self.start_col) <= (other.start_line, other.start_col):
            s_line, s_col, s_off = self.start_line, self.start_col, self.start_offset
        else:
            s_line, s_col, s_off = other.start_line, other.start_col, other.start_offset

        if (self.end_line, self.end_col) >= (other.end_line, other.end_col):
            e_line, e_col, e_off = self.end_line, self.end_col, self.end_offset
        else:
            e_line, e_col, e_off = other.end_line, other.end_col, other.end_offset

        return SourceSpan(
            file=self.file,
            start_line=s_line,
            start_col=s_col,
            end_line=e_line,
            end_col=e_col,
            start_offset=s_off,
            end_offset=e_off,
        )

    def format_loc(self) -> str:
        return f"{self.file}:{self.start_line}:{self.start_col}"

    def to_dict(self) -> Dict[str, Any]:
        return {
            "file": self.file,
            "start_line": self.start_line,
            "start_col": self.start_col,
            "end_line": self.end_line,
            "end_col": self.end_col,
            "start_offset": self.start_offset,
            "end_offset": self.end_offset,
        }


UNKNOWN_SPAN = SourceSpan("<unknown>", 1, 1, 1, 1, 0, 0)


@dataclass(frozen=True)
class RelatedSpan:
    """Secondary source span providing declaration, conflict, or context information."""

    span: SourceSpan
    label: str
    role: str = "context"  # "context" | "definition" | "conflict" | "expected" | "origin" | "branch"

    def to_dict(self) -> Dict[str, Any]:
        return {
            "span": self.span.to_dict(),
            "label": self.label,
            "role": self.role,
        }


@dataclass(frozen=True)
class TextEdit:
    """1-based line/column text replacement `[start_line:start_col, end_line:end_col)`."""

    file: str
    start_line: int
    start_col: int
    end_line: int
    end_col: int
    new_text: str

    @classmethod
    def from_span(cls, span: SourceSpan, new_text: str) -> TextEdit:
        return cls(
            file=span.file,
            start_line=span.start_line,
            start_col=span.start_col,
            end_line=span.end_line,
            end_col=span.end_col,
            new_text=new_text,
        )

    def to_dict(self) -> Dict[str, Any]:
        return {
            "file": self.file,
            "start_line": self.start_line,
            "start_col": self.start_col,
            "end_line": self.end_line,
            "end_col": self.end_col,
            "new_text": self.new_text,
        }


@dataclass(frozen=True)
class DiagnosticFix:
    """Machine-applicable fix candidate attached to a Diagnostic."""

    title: str
    edits: Tuple[TextEdit, ...]
    confidence: str = "likely"  # "exact" | "likely" | "heuristic"
    verified: Optional[bool] = None

    def with_verified(self, verified: Optional[bool]) -> DiagnosticFix:
        return DiagnosticFix(
            title=self.title,
            edits=self.edits,
            confidence=self.confidence,
            verified=verified,
        )

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "title": self.title,
            "edits": [e.to_dict() for e in self.edits],
            "confidence": self.confidence,
        }
        if self.verified is not None:
            d["verified"] = self.verified
        return d


def exit_code_for_code(code: str) -> int:
    """Map diagnostic code prefix (`E1xxx`..`E6xxx`) to deterministic CLI exit code."""
    if not code:
        return EXIT_CLI_IO
    if code.startswith("W") or code.startswith("N"):
        return EXIT_OK
    if code.startswith("E0"):
        return EXIT_CLI_IO
    if code.startswith("E1"):
        return EXIT_SYNTAX
    if code.startswith("E2"):
        return EXIT_TYPE
    if code.startswith("E3"):
        return EXIT_QTT_REGION
    if code.startswith("E4"):
        return EXIT_STORAGE
    if code.startswith("E5"):
        return EXIT_AARA
    if code.startswith("E6"):
        return EXIT_C11_BACKEND
    return EXIT_CLI_IO


@dataclass(frozen=True)
class Diagnostic:
    """Structured compiler diagnostic (100% backward compatible with 5-arg construction)."""

    code: str
    severity: str  # "error" | "warning" | "note" | "hint"
    message: str
    span: Optional[SourceSpan] = None
    hint: Optional[str] = None
    kind: str = ""
    root: bool = True
    related: Tuple[RelatedSpan, ...] = ()
    facts: Dict[str, Any] = field(default_factory=dict)
    fixes: Tuple[DiagnosticFix, ...] = ()

    def is_error(self) -> bool:
        return self.severity == "error"

    def with_fixes(self, fixes: Sequence[DiagnosticFix]) -> Diagnostic:
        return Diagnostic(
            code=self.code,
            severity=self.severity,
            message=self.message,
            span=self.span,
            hint=self.hint,
            kind=self.kind,
            root=self.root,
            related=self.related,
            facts=dict(self.facts),
            fixes=tuple(fixes),
        )

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "code": self.code,
            "severity": self.severity,
            "message": self.message,
            "span": self.span.to_dict() if self.span is not None else None,
            "hint": self.hint,
        }
        if self.kind:
            d["kind"] = self.kind
        if not self.root:
            d["root"] = self.root
        if self.related:
            d["related"] = [r.to_dict() for r in self.related]
        if self.facts:
            d["facts"] = dict(self.facts)
        if self.fixes:
            d["fixes"] = [f.to_dict() for f in self.fixes]
        return d

    def format_human(
        self,
        source: Optional[str] = None,
        *,
        sources: Optional[Mapping[str, str]] = None,
    ) -> str:
        return format_diagnostic_human(self, source=source, sources=sources)


class ErrorCollector:
    """Multi-error diagnostic accumulator with deduplication and error capping."""

    def __init__(self, max_errors: int = 50) -> None:
        self.max_errors: int = max_errors
        self.diagnostics: List[Diagnostic] = []
        self._error_count: int = 0
        self._seen: Set[
            Tuple[str, Optional[Tuple[str, int, int, int, int]], str]
        ] = set()

    def add(self, diag: Diagnostic) -> None:
        key = (
            diag.code,
            (
                diag.span.file,
                diag.span.start_line,
                diag.span.start_col,
                diag.span.end_line,
                diag.span.end_col,
            )
            if diag.span is not None
            else None,
            diag.message,
        )
        if key in self._seen:
            return
        if diag.is_error():
            if self._error_count >= self.max_errors:
                return
            self._error_count += 1
        self._seen.add(key)
        self.diagnostics.append(diag)

    def error(
        self,
        code: str,
        message: str,
        span: Optional[SourceSpan] = None,
        *,
        hint: Optional[str] = None,
        kind: str = "",
        root: bool = True,
        related: Sequence[RelatedSpan] = (),
        facts: Optional[Dict[str, Any]] = None,
        fixes: Sequence[DiagnosticFix] = (),
    ) -> Diagnostic:
        diag = Diagnostic(
            code=code,
            severity="error",
            message=message,
            span=span,
            hint=hint,
            kind=kind,
            root=root,
            related=tuple(related),
            facts=dict(facts) if facts else {},
            fixes=tuple(fixes),
        )
        self.add(diag)
        return diag

    def warning(
        self,
        code: str,
        message: str,
        span: Optional[SourceSpan] = None,
        *,
        hint: Optional[str] = None,
        kind: str = "",
        root: bool = True,
        related: Sequence[RelatedSpan] = (),
        facts: Optional[Dict[str, Any]] = None,
        fixes: Sequence[DiagnosticFix] = (),
    ) -> Diagnostic:
        diag = Diagnostic(
            code=code,
            severity="warning",
            message=message,
            span=span,
            hint=hint,
            kind=kind,
            root=root,
            related=tuple(related),
            facts=dict(facts) if facts else {},
            fixes=tuple(fixes),
        )
        self.add(diag)
        return diag

    def extend(self, diags: Sequence[Diagnostic]) -> None:
        for d in diags:
            self.add(d)

    def has_errors(self) -> bool:
        return self._error_count > 0

    def count(self) -> int:
        return self._error_count

    def errors(self) -> List[Diagnostic]:
        return [d for d in self.diagnostics if d.is_error()]

    def warnings(self) -> List[Diagnostic]:
        return [d for d in self.diagnostics if not d.is_error()]

    def to_zc_error(self, exit_code: Optional[int] = None) -> Optional[ZcError]:
        errs = self.errors()
        if not errs:
            return None
        return ZcError(errs, exit_code=exit_code)

    def raise_if_errors(self, exit_code: Optional[int] = None) -> None:
        err = self.to_zc_error(exit_code=exit_code)
        if err is not None:
            raise err

    def __bool__(self) -> bool:
        return self.has_errors()

    def __len__(self) -> int:
        return len(self.diagnostics)


def exit_code_for_diagnostics(diagnostics: Sequence[Diagnostic]) -> int:
    """Return the exit code for the first error diagnostic, or 0 if no errors exist."""
    for diag in diagnostics:
        if diag.is_error():
            return exit_code_for_code(diag.code)
    return EXIT_OK


# ---------------------------------------------------------------------------
# Source Lookup & Snippet Extraction Helpers
# ---------------------------------------------------------------------------


def _same_source_file(a: str, b: str) -> bool:
    if a == b:
        return True
    if a.startswith("<") or b.startswith("<"):
        return False
    try:
        return Path(a).resolve() == Path(b).resolve()
    except OSError:
        return False


def _resolve_source_lines(
    filename: str,
    *,
    primary_file: Optional[str],
    source: Optional[str],
    sources: Optional[Mapping[str, str]],
    disk_cache: Dict[str, Optional[List[str]]],
) -> Optional[List[str]]:
    if filename in disk_cache:
        return disk_cache[filename]

    if sources is not None:
        if filename in sources:
            lines = sources[filename].splitlines()
            disk_cache[filename] = lines
            return lines
        for k, v in sources.items():
            if _same_source_file(k, filename):
                lines = v.splitlines()
                disk_cache[filename] = lines
                return lines

    if source is not None and (
        primary_file is None or _same_source_file(filename, primary_file)
    ):
        lines = source.splitlines()
        disk_cache[filename] = lines
        return lines

    if filename and not (filename.startswith("<") and filename.endswith(">")):
        try:
            p = Path(filename)
            if p.is_file():
                lines = p.read_text(encoding="utf-8").splitlines()
                disk_cache[filename] = lines
                return lines
        except OSError:
            pass

    disk_cache[filename] = None
    return None


def _extract_line_snippet(
    span: Optional[SourceSpan],
    *,
    primary_file: Optional[str],
    source: Optional[str],
    sources: Optional[Mapping[str, str]],
    disk_cache: Dict[str, Optional[List[str]]],
) -> str:
    if span is None or span.start_line < 1:
        return ""
    src_lines = _resolve_source_lines(
        span.file,
        primary_file=primary_file,
        source=source,
        sources=sources,
        disk_cache=disk_cache,
    )
    if src_lines is None:
        return ""
    idx = span.start_line - 1
    if 0 <= idx < len(src_lines):
        return src_lines[idx]
    return ""


def _underline_for_span(span: SourceSpan, src_line: str, marker: str) -> str:
    col_start = max(1, span.start_col)
    if span.end_line == span.start_line:
        caret_len = max(1, span.end_col - col_start)
    else:
        caret_len = max(1, len(src_line) - col_start + 1)
    return (" " * (col_start - 1)) + (marker * caret_len)


def _format_counterexample(ce: Any) -> str:
    if isinstance(ce, dict):
        parts = [f"{k}={v}" for k, v in ce.items()]
        return ", ".join(parts)
    return str(ce)


# ---------------------------------------------------------------------------
# Human Multi-Span Renderer (Ariadne / Rust Style)
# ---------------------------------------------------------------------------


def format_diagnostic_human(
    diag: Diagnostic,
    source: Optional[str] = None,
    *,
    sources: Optional[Mapping[str, str]] = None,
) -> str:
    """Render a diagnostic in concise multi-span Ariadne/Rust-style human format."""
    loc = diag.span.format_loc() if diag.span is not None else "<unknown>"
    lines: List[str] = [f"{loc}: {diag.severity}[{diag.code}]: {diag.message}"]
    disk_cache: Dict[str, Optional[List[str]]] = {}
    primary_file = diag.span.file if diag.span is not None else None

    same_file_related: List[RelatedSpan] = []
    cross_file_related: List[RelatedSpan] = []
    for rel in diag.related:
        if primary_file is not None and _same_source_file(rel.span.file, primary_file):
            same_file_related.append(rel)
        else:
            cross_file_related.append(rel)

    # Render primary file spans (primary + same-file related) in line order
    if diag.span is not None and diag.span.start_line >= 1:
        prim_lines = _resolve_source_lines(
            diag.span.file,
            primary_file=primary_file,
            source=source,
            sources=sources,
            disk_cache=disk_cache,
        )
        if prim_lines is not None:
            # Entries: (line_no, is_primary, span, label)
            entries: List[Tuple[int, bool, SourceSpan, str]] = []
            if 1 <= diag.span.start_line <= len(prim_lines):
                entries.append((diag.span.start_line, True, diag.span, ""))
            for rel in same_file_related:
                if 1 <= rel.span.start_line <= len(prim_lines):
                    entries.append((rel.span.start_line, False, rel.span, rel.label))

            if entries:
                # Sort by line number, primary first when on same line
                entries.sort(key=lambda e: (e[0], 0 if e[1] else 1, e[2].start_col))
                gutter_w = max(len(str(e[0])) for e in entries)
                blank_gutter = " " * gutter_w
                lines.append(f"  {blank_gutter} |")
                prev_line_no: Optional[int] = None
                for line_no, is_primary, sp, label in entries:
                    src_line = prim_lines[line_no - 1]
                    if prev_line_no is not None and line_no > prev_line_no + 1:
                        lines.append(f"  {blank_gutter} ...")
                    if prev_line_no != line_no:
                        lines.append(f"  {str(line_no).rjust(gutter_w)} | {src_line}")
                    marker = "^" if is_primary else "-"
                    pointer = _underline_for_span(sp, src_line, marker)
                    if label:
                        lines.append(f"  {blank_gutter} | {pointer} {label}")
                    else:
                        lines.append(f"  {blank_gutter} | {pointer}")
                    prev_line_no = line_no
        else:
            for rel in same_file_related:
                lines.append(f"  = note ({rel.span.format_loc()}): {rel.label}")

    # Render cross-file related spans with `::: file:line:col`
    for rel in cross_file_related:
        lines.append(f"  ::: {rel.span.format_loc()}")
        rel_lines = _resolve_source_lines(
            rel.span.file,
            primary_file=primary_file,
            source=source,
            sources=sources,
            disk_cache=disk_cache,
        )
        if rel_lines is not None and 1 <= rel.span.start_line <= len(rel_lines):
            src_line = rel_lines[rel.span.start_line - 1]
            line_no_s = str(rel.span.start_line)
            gutter = " " * len(line_no_s)
            pointer = _underline_for_span(rel.span, src_line, "-")
            lines.append(f"  {line_no_s} | {src_line}")
            if rel.label:
                lines.append(f"  {gutter} | {pointer} {rel.label}")
            else:
                lines.append(f"  {gutter} | {pointer}")
        elif rel.label:
            lines.append(f"      {rel.label}")

    if "counterexample" in diag.facts and diag.facts["counterexample"]:
        ce_str = _format_counterexample(diag.facts["counterexample"])
        lines.append(f"  = counterexample: {ce_str}")

    if diag.hint:
        lines.append(f"  = hint: {diag.hint}")

    for fix in diag.fixes:
        badge = ""
        if fix.verified is True:
            badge = " [verified]"
        elif fix.verified is False:
            badge = " [unverified]"
        preview = ""
        if len(fix.edits) == 1:
            ed = fix.edits[0]
            if "\n" not in ed.new_text and len(ed.new_text) <= 60:
                if ed.new_text and ed.new_text not in fix.title:
                    preview = f" -> `{ed.new_text}`"
        lines.append(f"  = fix{badge}: {fix.title}{preview}")

    return "\n".join(lines)


def format_diagnostics_human(
    diagnostics: Sequence[Diagnostic],
    source: Optional[str] = None,
    *,
    sources: Optional[Mapping[str, str]] = None,
) -> str:
    return "\n".join(
        format_diagnostic_human(d, source=source, sources=sources) for d in diagnostics
    )


# ---------------------------------------------------------------------------
# AI-First Token-Dense JSON Renderer (`--diag=ai`)
# ---------------------------------------------------------------------------


def format_diagnostics_ai(
    diagnostics: Sequence[Diagnostic],
    *,
    source: Optional[str] = None,
    sources: Optional[Mapping[str, str]] = None,
    exit_code: Optional[int] = None,
) -> str:
    """Render ultra token-dense, zero-ANSI JSON for AI coding agents."""
    code = (
        exit_code
        if exit_code is not None
        else exit_code_for_diagnostics(diagnostics)
    )
    disk_cache: Dict[str, Optional[List[str]]] = {}
    items: List[Dict[str, Any]] = []
    for diag in diagnostics:
        primary_file = diag.span.file if diag.span is not None else None
        loc = diag.span.format_loc() if diag.span is not None else "<unknown>"
        src = _extract_line_snippet(
            diag.span,
            primary_file=primary_file,
            source=source,
            sources=sources,
            disk_cache=disk_cache,
        )
        rel_list: List[Dict[str, Any]] = []
        for rel in diag.related:
            rel_src = _extract_line_snippet(
                rel.span,
                primary_file=primary_file,
                source=source,
                sources=sources,
                disk_cache=disk_cache,
            )
            rel_entry: Dict[str, Any] = {
                "loc": rel.span.format_loc(),
                "role": rel.role,
                "label": _strip_ansi(rel.label),
            }
            if rel_src:
                rel_entry["src"] = _strip_ansi(rel_src)
            rel_list.append(rel_entry)

        fix_list: List[Dict[str, Any]] = []
        for fx in diag.fixes:
            fx_entry: Dict[str, Any] = {
                "title": _strip_ansi(fx.title),
                "confidence": fx.confidence,
                "edits": [e.to_dict() for e in fx.edits],
            }
            if fx.verified is not None:
                fx_entry["verified"] = fx.verified
            fix_list.append(fx_entry)

        entry: Dict[str, Any] = {
            "code": diag.code,
            "severity": diag.severity,
            "kind": diag.kind,
            "root": diag.root,
            "loc": loc,
            "src": _strip_ansi(src),
            "message": _strip_ansi(diag.message),
            "related": rel_list,
            "facts": dict(diag.facts) if diag.facts else {},
            "fixes": fix_list,
        }
        if diag.hint:
            entry["hint"] = _strip_ansi(diag.hint)
        items.append(entry)

    payload = {
        "exit_code": code,
        "diagnostics": items,
    }
    return json.dumps(payload, separators=(",", ":"), ensure_ascii=False)


# ---------------------------------------------------------------------------
# Standard JSON & SARIF 2.1.0 Renderers
# ---------------------------------------------------------------------------


def format_diagnostics_json(
    diagnostics: Sequence[Diagnostic],
    exit_code: Optional[int] = None,
    indent: Optional[int] = 2,
) -> str:
    code = (
        exit_code
        if exit_code is not None
        else exit_code_for_diagnostics(diagnostics)
    )
    payload = {
        "exit_code": code,
        "diagnostics": [d.to_dict() for d in diagnostics],
    }
    return json.dumps(payload, indent=indent)


def _sarif_level(severity: str) -> str:
    if severity == "error":
        return "error"
    if severity == "warning":
        return "warning"
    return "note"


def _sarif_physical_location(span: SourceSpan) -> Dict[str, Any]:
    region: Dict[str, Any] = {
        "startLine": max(1, span.start_line),
        "startColumn": max(1, span.start_col),
    }
    if span.end_line >= span.start_line:
        region["endLine"] = max(1, span.end_line)
    if span.end_col >= 1:
        region["endColumn"] = max(1, span.end_col)
    return {
        "artifactLocation": {"uri": span.file},
        "region": region,
    }


def format_diagnostics_sarif(
    diagnostics: Sequence[Diagnostic],
    *,
    tool_name: str = "zc",
    tool_version: str = "4.5.0",
    indent: Optional[int] = 2,
) -> str:
    """Render diagnostics in SARIF 2.1.0 format."""
    rules_by_id: Dict[str, Dict[str, Any]] = {}
    results: List[Dict[str, Any]] = []

    for diag in diagnostics:
        if diag.code and diag.code not in rules_by_id:
            rule: Dict[str, Any] = {"id": diag.code}
            if diag.kind:
                rule["name"] = diag.kind
            rules_by_id[diag.code] = rule

        msg_text = diag.message
        if diag.hint:
            msg_text = f"{msg_text} (hint: {diag.hint})"

        res: Dict[str, Any] = {
            "ruleId": diag.code,
            "level": _sarif_level(diag.severity),
            "message": {"text": _strip_ansi(msg_text)},
        }

        if diag.span is not None:
            res["locations"] = [
                {"physicalLocation": _sarif_physical_location(diag.span)}
            ]
        else:
            res["locations"] = []

        if diag.related:
            rel_locs: List[Dict[str, Any]] = []
            for idx, rel in enumerate(diag.related, start=1):
                rel_locs.append(
                    {
                        "id": idx,
                        "physicalLocation": _sarif_physical_location(rel.span),
                        "message": {"text": _strip_ansi(rel.label)},
                    }
                )
            res["relatedLocations"] = rel_locs

        if diag.fixes:
            sarif_fixes: List[Dict[str, Any]] = []
            for fx in diag.fixes:
                changes_by_file: Dict[str, List[Dict[str, Any]]] = {}
                for ed in fx.edits:
                    changes_by_file.setdefault(ed.file, []).append(
                        {
                            "deletedRegion": {
                                "startLine": max(1, ed.start_line),
                                "startColumn": max(1, ed.start_col),
                                "endLine": max(1, ed.end_line),
                                "endColumn": max(1, ed.end_col),
                            },
                            "insertedContent": {"text": ed.new_text},
                        }
                    )
                sarif_fixes.append(
                    {
                        "description": {"text": _strip_ansi(fx.title)},
                        "artifactChanges": [
                            {
                                "artifactLocation": {"uri": fname},
                                "replacements": repls,
                            }
                            for fname, repls in changes_by_file.items()
                        ],
                    }
                )
            res["fixes"] = sarif_fixes

        props: Dict[str, Any] = {}
        if diag.kind:
            props["kind"] = diag.kind
        if not diag.root:
            props["root"] = diag.root
        if diag.facts:
            props["facts"] = dict(diag.facts)
        if props:
            res["properties"] = props

        results.append(res)

    sarif = {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": tool_name,
                        "version": tool_version,
                        "rules": list(rules_by_id.values()),
                    }
                },
                "results": results,
            }
        ],
    }
    return json.dumps(sarif, indent=indent)


# ---------------------------------------------------------------------------
# Compiler Exception Wrapper
# ---------------------------------------------------------------------------


class ZcError(Exception):
    """Compiler exception carrying one or more structured Diagnostics and exit code."""

    def __init__(
        self,
        diagnostics: Union[Diagnostic, Sequence[Diagnostic]],
        exit_code: Optional[int] = None,
    ) -> None:
        if isinstance(diagnostics, Diagnostic):
            diag_tuple: Tuple[Diagnostic, ...] = (diagnostics,)
        else:
            diag_tuple = tuple(diagnostics)
        if not diag_tuple:
            raise ValueError("ZcError requires at least one Diagnostic")
        self.diagnostics: Tuple[Diagnostic, ...] = diag_tuple
        self.primary: Diagnostic = diag_tuple[0]
        self.exit_code: int = (
            exit_code
            if exit_code is not None
            else exit_code_for_diagnostics(diag_tuple)
        )
        if self.exit_code == EXIT_OK:
            self.exit_code = exit_code_for_code(self.primary.code)
        super().__init__(self.format_human())

    @classmethod
    def single(
        cls,
        code: str,
        message: str,
        span: Optional[SourceSpan] = None,
        hint: Optional[str] = None,
        severity: str = "error",
        exit_code: Optional[int] = None,
        *,
        kind: str = "",
        root: bool = True,
        related: Sequence[RelatedSpan] = (),
        facts: Optional[Dict[str, Any]] = None,
        fixes: Sequence[DiagnosticFix] = (),
    ) -> ZcError:
        return cls(
            Diagnostic(
                code=code,
                severity=severity,
                message=message,
                span=span,
                hint=hint,
                kind=kind,
                root=root,
                related=tuple(related),
                facts=dict(facts) if facts else {},
                fixes=tuple(fixes),
            ),
            exit_code=exit_code,
        )

    def format_human(
        self,
        source: Optional[str] = None,
        *,
        sources: Optional[Mapping[str, str]] = None,
    ) -> str:
        return format_diagnostics_human(
            self.diagnostics, source=source, sources=sources
        )

    def format_ai(
        self,
        source: Optional[str] = None,
        *,
        sources: Optional[Mapping[str, str]] = None,
    ) -> str:
        return format_diagnostics_ai(
            self.diagnostics,
            source=source,
            sources=sources,
            exit_code=self.exit_code,
        )

    def to_json(self, indent: Optional[int] = 2) -> str:
        return format_diagnostics_json(
            self.diagnostics, exit_code=self.exit_code, indent=indent
        )

    def to_sarif(
        self,
        *,
        tool_name: str = "zc",
        tool_version: str = "4.5.0",
        indent: Optional[int] = 2,
    ) -> str:
        return format_diagnostics_sarif(
            self.diagnostics,
            tool_name=tool_name,
            tool_version=tool_version,
            indent=indent,
        )
