"""Diagnostics, source spans, exit codes, and error formatting for ZcLang."""

from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Any, Dict, Optional, Sequence, Tuple, Union


EXIT_OK = 0
EXIT_CLI_IO = 1
EXIT_SYNTAX = 2
EXIT_TYPE = 3
EXIT_QTT_REGION = 4
EXIT_STORAGE = 5
EXIT_AARA = 6
EXIT_C11_BACKEND = 7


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
    """Structured compiler diagnostic."""

    code: str
    severity: str  # "error" | "warning" | "note"
    message: str
    span: Optional[SourceSpan] = None
    hint: Optional[str] = None

    def is_error(self) -> bool:
        return self.severity == "error"

    def to_dict(self) -> Dict[str, Any]:
        return {
            "code": self.code,
            "severity": self.severity,
            "message": self.message,
            "span": self.span.to_dict() if self.span is not None else None,
            "hint": self.hint,
        }

    def format_human(self, source: Optional[str] = None) -> str:
        return format_diagnostic_human(self, source=source)


def exit_code_for_diagnostics(diagnostics: Sequence[Diagnostic]) -> int:
    """Return the exit code for the first error diagnostic, or 0 if no errors exist."""
    for diag in diagnostics:
        if diag.is_error():
            return exit_code_for_code(diag.code)
    return EXIT_OK


def format_diagnostic_human(diag: Diagnostic, source: Optional[str] = None) -> str:
    """Render a diagnostic in human-readable compiler format with optional source underline."""
    loc = diag.span.format_loc() if diag.span is not None else "<unknown>"
    lines = [f"{loc}: {diag.severity}[{diag.code}]: {diag.message}"]
    if source is not None and diag.span is not None and diag.span.start_line >= 1:
        src_lines = source.splitlines()
        line_idx = diag.span.start_line - 1
        if 0 <= line_idx < len(src_lines):
            src_line = src_lines[line_idx]
            line_no = str(diag.span.start_line)
            gutter = " " * len(line_no)
            col_start = max(1, diag.span.start_col)
            if diag.span.end_line == diag.span.start_line:
                caret_len = max(1, diag.span.end_col - col_start)
            else:
                caret_len = max(1, len(src_line) - col_start + 1)
            pointer = (" " * (col_start - 1)) + ("^" * caret_len)
            lines.append(f"  {gutter} |")
            lines.append(f"  {line_no} | {src_line}")
            lines.append(f"  {gutter} | {pointer}")
    if diag.hint:
        lines.append(f"  = hint: {diag.hint}")
    return "\n".join(lines)


def format_diagnostics_human(
    diagnostics: Sequence[Diagnostic], source: Optional[str] = None
) -> str:
    return "\n".join(format_diagnostic_human(d, source=source) for d in diagnostics)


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
    ) -> ZcError:
        return cls(
            Diagnostic(
                code=code,
                severity=severity,
                message=message,
                span=span,
                hint=hint,
            ),
            exit_code=exit_code,
        )

    def format_human(self, source: Optional[str] = None) -> str:
        return format_diagnostics_human(self.diagnostics, source=source)

    def to_json(self, indent: Optional[int] = 2) -> str:
        return format_diagnostics_json(
            self.diagnostics, exit_code=self.exit_code, indent=indent
        )
