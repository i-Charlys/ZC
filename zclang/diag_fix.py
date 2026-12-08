"""Machine-applicable text edits, Speculative Fix Verification, and `zc fix` support."""

from __future__ import annotations

import difflib
from pathlib import Path
from typing import Callable, List, Optional, Sequence, Set, Tuple

from zclang.errors import Diagnostic, DiagnosticFix, TextEdit, ZcError


_VERIFYING_DEPTH = 0


def _same_file(a: str, b: str) -> bool:
    if a == b:
        return True
    if a.startswith("<") or b.startswith("<"):
        return False
    try:
        return Path(a).resolve() == Path(b).resolve()
    except OSError:
        return False


def _compute_line_offsets(source: str) -> Tuple[List[int], List[int]]:
    """Return `(line_starts, line_content_ends)` for 0-based line indices.

    `line_content_ends[i]` excludes trailing `\\r` / `\\n` so 1-based column clamping
    never eats a newline unless the edit explicitly spans across lines.
    """
    raw_lines = source.splitlines(keepends=True)
    if not raw_lines:
        return [0], [0]
    starts: List[int] = []
    content_ends: List[int] = []
    pos = 0
    for ln in raw_lines:
        starts.append(pos)
        trimmed = ln.rstrip("\r\n")
        content_ends.append(pos + len(trimmed))
        pos += len(ln)
    if source.endswith(("\n", "\r")):
        starts.append(pos)
        content_ends.append(pos)
    return starts, content_ends


def _line_col_to_offset(
    source_len: int,
    starts: Sequence[int],
    content_ends: Sequence[int],
    line: int,
    col: int,
) -> int:
    """Convert 1-based `(line, col)` to exact 0-based character offset in `source`."""
    if line <= 0:
        return 0
    idx = line - 1
    if idx >= len(starts):
        return source_len
    base = starts[idx]
    limit = content_ends[idx]
    offset = base + max(0, col - 1)
    return min(offset, limit)


def _edit_to_offsets(
    source: str,
    starts: Sequence[int],
    content_ends: Sequence[int],
    edit: TextEdit,
) -> Tuple[int, int]:
    src_len = len(source)
    s_off = _line_col_to_offset(src_len, starts, content_ends, edit.start_line, edit.start_col)
    e_off = _line_col_to_offset(src_len, starts, content_ends, edit.end_line, edit.end_col)
    if e_off < s_off:
        e_off = s_off
    return s_off, e_off


def _edits_overlap(ranges: Sequence[Tuple[int, int]]) -> bool:
    """Return True if any two `[start, end)` intervals overlap."""
    ordered = sorted(ranges)
    for i in range(1, len(ordered)):
        prev_s, prev_e = ordered[i - 1]
        cur_s, cur_e = ordered[i]
        if cur_s < prev_e:
            return True
        # Two distinct non-empty edits at same point or duplicate zero-width insertions
        if cur_s == prev_s and cur_e == prev_e and (cur_s == cur_e):
            return True
    return False


def apply_text_edits(
    source: str,
    edits: Sequence[TextEdit],
    *,
    filename: Optional[str] = None,
) -> str:
    """Apply exact 1-based line/column `TextEdit`s to `source` (reverse-sorted, overlap-safe).

    Raises `ValueError` if two edits overlap.
    """
    relevant: List[TextEdit] = []
    for ed in edits:
        if filename is not None and ed.file and not _same_file(ed.file, filename):
            continue
        relevant.append(ed)
    if not relevant:
        return source

    starts, content_ends = _compute_line_offsets(source)
    resolved: List[Tuple[int, int, int, TextEdit]] = []
    for idx, ed in enumerate(relevant):
        s_off, e_off = _edit_to_offsets(source, starts, content_ends, ed)
        resolved.append((s_off, e_off, idx, ed))

    if _edits_overlap([(s, e) for s, e, _, _ in resolved]):
        raise ValueError("overlapping text edits cannot be applied simultaneously")

    # Apply from end to start so earlier offsets remain valid
    resolved.sort(key=lambda item: (item[0], item[1], item[2]), reverse=True)
    out = source
    for s_off, e_off, _, ed in resolved:
        out = out[:s_off] + ed.new_text + out[e_off:]
    return out


def _diag_signature(diag: Diagnostic) -> Tuple[str, str]:
    return (diag.code, diag.message)


def _diag_loc_key(diag: Diagnostic) -> Tuple[str, int, int]:
    if diag.span is None:
        return (diag.code, -1, -1)
    return (diag.code, diag.span.start_line, diag.span.start_col)


def _edit_line_delta(edits: Sequence[TextEdit]) -> int:
    delta = 0
    for ed in edits:
        old_span_lines = max(0, ed.end_line - ed.start_line)
        new_span_lines = ed.new_text.count("\n")
        delta += new_span_lines - old_span_lines
    return delta


def verify_diagnostic_fixes(
    source: str,
    filename: str,
    diagnostics: Sequence[Diagnostic],
    compile_fn: Callable[[str, str], Sequence[Diagnostic]],
    *,
    max_candidates_per_diag: int = 2,
    max_total_checks: int = 8,
) -> List[Diagnostic]:
    """Speculative Fix Verification: test top 1-2 candidate fixes in memory.

    Sets `verified=True` on a `DiagnosticFix` iff applying its edits makes the target
    diagnostic disappear without introducing any new error diagnostics.
    Guarded against recursion and arbitrary exceptions.
    """
    global _VERIFYING_DEPTH
    diags_list = list(diagnostics)
    if not diags_list or _VERIFYING_DEPTH > 0:
        return diags_list

    if not any(d.fixes for d in diags_list):
        return diags_list

    baseline_errors = [d for d in diags_list if d.is_error()]
    baseline_err_sigs: Set[Tuple[str, str]] = {_diag_signature(d) for d in baseline_errors}
    baseline_err_codes_lines: Set[Tuple[str, int]] = {
        (d.code, d.span.start_line if d.span is not None else -1) for d in baseline_errors
    }

    checks_used = 0
    result: List[Diagnostic] = []

    _VERIFYING_DEPTH += 1
    try:
        for diag in diags_list:
            if not diag.fixes:
                result.append(diag)
                continue

            target_sig = _diag_signature(diag)
            target_loc = _diag_loc_key(diag)
            tested_for_diag = 0
            updated_fixes: List[DiagnosticFix] = []

            for fx in diag.fixes:
                if fx.verified is not None:
                    updated_fixes.append(fx)
                    continue
                if (
                    tested_for_diag >= max_candidates_per_diag
                    or checks_used >= max_total_checks
                ):
                    updated_fixes.append(fx)
                    continue

                # Only speculatively verify single-file edits targeting `filename`
                if not fx.edits or any(
                    ed.file and not _same_file(ed.file, filename) for ed in fx.edits
                ):
                    updated_fixes.append(fx)
                    continue

                tested_for_diag += 1
                checks_used += 1

                try:
                    patched = apply_text_edits(source, fx.edits, filename=filename)
                except Exception:
                    updated_fixes.append(fx.with_verified(False))
                    continue

                if patched == source:
                    updated_fixes.append(fx.with_verified(False))
                    continue

                try:
                    new_diags = list(compile_fn(patched, filename))
                except ZcError as exc:
                    new_diags = list(exc.diagnostics)
                except Exception:
                    updated_fixes.append(fx.with_verified(False))
                    continue

                new_errors = [d for d in new_diags if d.is_error()]
                line_delta = _edit_line_delta(fx.edits)

                # Check target disappeared
                if diag.is_error():
                    target_still_present = any(
                        _diag_signature(d) == target_sig
                        or (
                            line_delta == 0
                            and diag.span is not None
                            and _diag_loc_key(d) == target_loc
                        )
                        for d in new_errors
                    )
                    # Check no new errors introduced
                    no_new_errors = True
                    if len(new_errors) >= len(baseline_errors):
                        no_new_errors = False
                    else:
                        for ne in new_errors:
                            ne_sig = _diag_signature(ne)
                            if ne_sig in baseline_err_sigs:
                                continue
                            ne_line = ne.span.start_line if ne.span is not None else -1
                            if (ne.code, ne_line) in baseline_err_codes_lines:
                                continue
                            if (ne.code, ne_line - line_delta) in baseline_err_codes_lines:
                                continue
                            no_new_errors = False
                            break
                    is_ok = (not target_still_present) and no_new_errors
                else:
                    # Warning/hint fix: target diagnostic gone & no new errors introduced
                    target_still_present = any(
                        _diag_signature(d) == target_sig
                        or (
                            line_delta == 0
                            and diag.span is not None
                            and _diag_loc_key(d) == target_loc
                        )
                        for d in new_diags
                    )
                    no_new_errors = len(new_errors) <= len(baseline_errors) and all(
                        _diag_signature(ne) in baseline_err_sigs for ne in new_errors
                    )
                    is_ok = (not target_still_present) and no_new_errors

                updated_fixes.append(fx.with_verified(is_ok))

            # Promote verified fixes to the front while preserving relative order
            updated_fixes.sort(
                key=lambda f: (0 if f.verified is True else 1 if f.verified is None else 2)
            )
            result.append(diag.with_fixes(updated_fixes))
    finally:
        _VERIFYING_DEPTH -= 1

    return result


def apply_verified_fixes(
    source: str,
    diagnostics: Sequence[Diagnostic],
    *,
    filename: Optional[str] = None,
    include_exact_unverified: bool = False,
) -> Tuple[str, List[DiagnosticFix]]:
    """Apply all non-overlapping verified fixes from `diagnostics` to `source`.

    Returns `(updated_source, applied_fixes)`.
    """
    starts, content_ends = _compute_line_offsets(source)
    accepted_edits: List[TextEdit] = []
    accepted_ranges: List[Tuple[int, int]] = []
    applied_fixes: List[DiagnosticFix] = []

    for diag in diagnostics:
        chosen: Optional[DiagnosticFix] = None
        for fx in diag.fixes:
            if fx.verified is True:
                chosen = fx
                break
        if chosen is None and include_exact_unverified:
            for fx in diag.fixes:
                if fx.verified is None and fx.confidence == "exact":
                    chosen = fx
                    break
        if chosen is None or not chosen.edits:
            continue

        file_edits: List[TextEdit] = []
        foreign = False
        for ed in chosen.edits:
            if filename is not None and ed.file and not _same_file(ed.file, filename):
                foreign = True
                break
            file_edits.append(ed)
        if foreign or not file_edits:
            continue

        cand_ranges = [
            _edit_to_offsets(source, starts, content_ends, ed) for ed in file_edits
        ]
        if _edits_overlap(cand_ranges):
            continue
        if _edits_overlap(accepted_ranges + cand_ranges):
            continue

        accepted_ranges.extend(cand_ranges)
        accepted_edits.extend(file_edits)
        applied_fixes.append(chosen)

    if not accepted_edits:
        return source, []

    updated = apply_text_edits(source, accepted_edits, filename=filename)
    return updated, applied_fixes


def format_unified_diff(old_source: str, new_source: str, filename: str) -> str:
    """Return a unified diff string comparing `old_source` and `new_source`."""
    diff_lines = difflib.unified_diff(
        old_source.splitlines(keepends=True),
        new_source.splitlines(keepends=True),
        fromfile=f"a/{filename}",
        tofile=f"b/{filename}",
    )
    return "".join(diff_lines)
