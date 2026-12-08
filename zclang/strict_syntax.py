"""Canonical ZC strict syntax checker (`E4002`) and quick-fix generator.

Token-aware scanner built on `zclang.lexer.tokenize` so comments, string literals,
and character literals are never false-positived.

Detects legacy v0/v4.5 syntax constructs and produces exact replacement spans:
  1. `let [mut|own|shared|erased] x[: T] = ...` -> canonical `[own|shared|erased] x[: T] := ...`
     (tuple destructuring `let (a, b) = ...` is preserved because ZC has no `(a, b) :=` form)
  2. `Slice<T>` -> `const T[]`
  3. `MutSlice<T>` -> `mut x: T[]` (in parameter position) or `T[]` (when already `mut` or standalone)
  4. `Result<T, E>` -> `T ! E`
  5. `Option<T>` -> `?T`
  6. `ptr<T>` -> `*T` (or `const *T` for `ptr<const T>`)
  7. `match` -> `switch`
  8. `break` -> `stop`
  9. `continue` -> `next`
  10. `Enum::Variant` / `Type::member` (`::`) -> `.`

Pure exact integer arithmetic (zero floats).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Optional, Sequence, Tuple

from zclang.errors import DiagnosticFix, SourceSpan, TextEdit, ZcError
from zclang.lexer import Token, TokenKind, tokenize


@dataclass(frozen=True)
class StrictFix:
    """Single legacy-syntax finding with 1-based span and optional exact replacement."""

    code: str
    message: str
    hint: str
    line: int
    col: int
    end_line: int
    end_col: int
    replacement: Optional[str]
    title: str


_MULT_KINDS = frozenset({TokenKind.KW_OWN, TokenKind.KW_SHARED, TokenKind.KW_ERASED})

_ANGLE_LEGACY_NAMES = frozenset({"Slice", "MutSlice"})


def _find_matching_angle(
    tokens: Sequence[Token], lt_idx: int
) -> Optional[Tuple[int, int, int, int, List[int]]]:
    """Match `< ... >` starting at `lt_idx` (which must be `TokenKind.LT`).

    Returns `(close_idx, end_line, end_col, end_offset, top_level_comma_indices)`
    handling nested `<...>`, `[...]`, `(...)`, and `>>` (`TokenKind.SHR`).
    Returns `None` if unbalanced.
    """
    n = len(tokens)
    if lt_idx >= n or tokens[lt_idx].kind != TokenKind.LT:
        return None

    angle_depth = 0
    paren_depth = 0
    bracket_depth = 0
    commas: List[int] = []

    idx = lt_idx
    while idx < n:
        tok = tokens[idx]
        k = tok.kind
        if k == TokenKind.EOF:
            return None
        if k == TokenKind.LPAREN:
            paren_depth += 1
        elif k == TokenKind.RPAREN:
            if paren_depth > 0:
                paren_depth -= 1
            else:
                return None
        elif k == TokenKind.LBRACKET:
            bracket_depth += 1
        elif k == TokenKind.RBRACKET:
            if bracket_depth > 0:
                bracket_depth -= 1
            else:
                return None
        elif k == TokenKind.COMMA and angle_depth == 1 and paren_depth == 0 and bracket_depth == 0:
            commas.append(idx)
        elif k == TokenKind.LT:
            angle_depth += 1
        elif k == TokenKind.GT:
            angle_depth -= 1
            if angle_depth == 0:
                return (
                    idx,
                    tok.span.end_line,
                    tok.span.end_col,
                    tok.span.end_offset,
                    commas,
                )
        elif k == TokenKind.SHR:
            if angle_depth == 1:
                # Only the first `>` of `>>` closes this angle list.
                return (
                    idx,
                    tok.span.start_line,
                    tok.span.start_col + 1,
                    tok.span.start_offset + 1,
                    commas,
                )
            if angle_depth == 2:
                return (
                    idx,
                    tok.span.end_line,
                    tok.span.end_col,
                    tok.span.end_offset,
                    commas,
                )
            angle_depth -= 2
        elif k in (TokenKind.SEMI, TokenKind.LBRACE, TokenKind.RBRACE) and bracket_depth == 0 and paren_depth == 0:
            return None
        idx += 1
    return None


def _canonicalize_type_fragment(frag: str) -> str:
    """Recursively rewrite legacy type wrappers inside a type argument fragment."""
    text = frag.strip()
    if not text:
        return text
    try:
        toks = tokenize(text, filename="<type>")
    except ZcError:
        return text

    edits: List[Tuple[int, int, str]] = []
    i = 0
    n = len(toks)
    while i < n:
        tok = toks[i]
        nxt_lt = (i + 1 < n) and (toks[i + 1].kind == TokenKind.LT)
        if nxt_lt and (
            tok.kind in (TokenKind.KW_OPTION, TokenKind.KW_RESULT, TokenKind.KW_PTR)
            or (tok.kind == TokenKind.IDENT and tok.lexeme in _ANGLE_LEGACY_NAMES)
        ):
            matched = _find_matching_angle(toks, i + 1)
            if matched is not None:
                close_idx, _el, _ec, end_off, commas = matched
                inner_start = toks[i + 1].span.end_offset
                inner_end = end_off - 1
                repl: Optional[str] = None
                if tok.kind == TokenKind.IDENT and tok.lexeme == "Slice":
                    inner = _canonicalize_type_fragment(text[inner_start:inner_end])
                    repl = f"const {inner}[]"
                elif tok.kind == TokenKind.IDENT and tok.lexeme == "MutSlice":
                    inner = _canonicalize_type_fragment(text[inner_start:inner_end])
                    repl = f"{inner}[]"
                elif tok.kind == TokenKind.KW_OPTION:
                    inner = _canonicalize_type_fragment(text[inner_start:inner_end])
                    repl = f"?{inner}"
                elif tok.kind == TokenKind.KW_PTR:
                    inner = _canonicalize_type_fragment(text[inner_start:inner_end])
                    if inner.startswith("const "):
                        repl = f"const *{inner[6:].strip()}"
                    else:
                        repl = f"*{inner}"
                elif tok.kind == TokenKind.KW_RESULT and len(commas) == 1:
                    c_tok = toks[commas[0]]
                    ok_t = _canonicalize_type_fragment(text[inner_start : c_tok.span.start_offset])
                    err_t = _canonicalize_type_fragment(text[c_tok.span.end_offset : inner_end])
                    repl = f"{ok_t} ! {err_t}"
                if repl is not None:
                    edits.append((tok.span.start_offset, end_off, repl))
                    i = close_idx + 1
                    continue
        i += 1

    if not edits:
        return text
    out_parts: List[str] = []
    cursor = 0
    for s_off, e_off, rep in edits:
        out_parts.append(text[cursor:s_off])
        out_parts.append(rep)
        cursor = e_off
    out_parts.append(text[cursor:])
    return "".join(out_parts)


def _scan_let_binding(
    tokens: Sequence[Token], src: str, let_idx: int
) -> Optional[StrictFix]:
    """Analyze a `let` token at `let_idx` and return a `StrictFix`, or `None` for tuple destructuring."""
    n = len(tokens)
    let_tok = tokens[let_idx]
    if let_idx + 1 >= n:
        return None
    next_tok = tokens[let_idx + 1]

    # Preserve tuple destructuring `let (a, b) = ...` (no `(a, b) :=` parser syntax exists yet).
    if next_tok.kind == TokenKind.LPAREN:
        return None

    j = let_idx + 1
    mult_prefix = ""
    is_mut_kw = False
    if j < n and tokens[j].kind in _MULT_KINDS:
        mult_prefix = f"{tokens[j].lexeme} "
        j += 1
    elif j < n and tokens[j].kind == TokenKind.KW_MUT:
        is_mut_kw = True
        j += 1

    if j >= n or tokens[j].kind == TokenKind.EOF:
        return StrictFix(
            code="E4002",
            message="legacy `let` binding; use canonical `x := expr` syntax",
            hint="replace `let [mut] x = expr` with `x := expr`",
            line=let_tok.span.start_line,
            col=let_tok.span.start_col,
            end_line=let_tok.span.end_line,
            end_col=let_tok.span.end_col,
            replacement=None,
            title="Use canonical `:=` variable binding",
        )

    # Tuple destructuring with modifier `let mut (a, b) = ...`
    if tokens[j].kind == TokenKind.LPAREN:
        return None

    name_tok = tokens[j]
    name_text = name_tok.lexeme
    j += 1

    # Scan for the binding `=` at nesting depth 0 before statement boundary
    eq_idx: Optional[int] = None
    has_colon = j < n and tokens[j].kind == TokenKind.COLON
    angle_d = 0
    paren_d = 0
    bracket_d = 0
    scan = j
    while scan < n:
        tk = tokens[scan].kind
        if tk == TokenKind.EOF or (
            tk in (TokenKind.SEMI, TokenKind.LBRACE, TokenKind.RBRACE)
            and angle_d == 0
            and paren_d == 0
            and bracket_d == 0
        ):
            break
        if tk == TokenKind.LPAREN:
            paren_d += 1
        elif tk == TokenKind.RPAREN:
            if paren_d > 0:
                paren_d -= 1
        elif tk == TokenKind.LBRACKET:
            bracket_d += 1
        elif tk == TokenKind.RBRACKET:
            if bracket_d > 0:
                bracket_d -= 1
        elif tk == TokenKind.LT:
            angle_d += 1
        elif tk == TokenKind.GT:
            if angle_d > 0:
                angle_d -= 1
        elif tk == TokenKind.SHR:
            angle_d = max(0, angle_d - 2)
        elif tk == TokenKind.EQ and angle_d == 0 and paren_d == 0 and bracket_d == 0:
            eq_idx = scan
            break
        scan += 1

    if eq_idx is not None:
        eq_tok = tokens[eq_idx]
        if has_colon:
            type_slice = src[tokens[j + 1].span.start_offset : eq_tok.span.start_offset].strip()
            canon_ty = _canonicalize_type_fragment(type_slice)
            repl = f"{mult_prefix}{name_text}: {canon_ty} :="
        else:
            repl = f"{mult_prefix}{name_text} :="
        legacy_head = "let mut" if is_mut_kw else (f"let {mult_prefix.strip()}" if mult_prefix else "let")
        return StrictFix(
            code="E4002",
            message=f"legacy `{legacy_head}` declaration; use canonical `{repl} ...`",
            hint=f"replace `{src[let_tok.span.start_offset : eq_tok.span.end_offset]}` with `{repl}`",
            line=let_tok.span.start_line,
            col=let_tok.span.start_col,
            end_line=eq_tok.span.end_line,
            end_col=eq_tok.span.end_col,
            replacement=repl,
            title=f"Convert `{legacy_head} {name_text}` to `{repl}`",
        )

    return StrictFix(
        code="E4002",
        message="legacy `let` declaration; use canonical `:=` binding",
        hint="replace `let [mut] x = expr` with `x := expr`",
        line=let_tok.span.start_line,
        col=let_tok.span.start_col,
        end_line=let_tok.span.end_line,
        end_col=let_tok.span.end_col,
        replacement=None,
        title="Convert `let` to canonical `:=`",
    )


def find_legacy_syntax(src: str, filename: str = "<input>") -> List[StrictFix]:
    """Scan `src` via the ZC lexer and return all legacy syntax constructs with exact fixes.

    Comments and string/character literals are automatically skipped by `zclang.lexer.tokenize`.
    Returns `[]` safely if `src` cannot be lexed (e.g., mid-typing unterminated string).
    """
    if not src:
        return []
    try:
        tokens = tokenize(src, filename=filename)
    except ZcError:
        return []

    fixes: List[StrictFix] = []
    n = len(tokens)
    i = 0

    while i < n:
        tok = tokens[i]
        kind = tok.kind
        prev_kind = tokens[i - 1].kind if i > 0 else None

        if kind == TokenKind.EOF:
            break

        # 1. `let [mut|own|shared|erased] x[: T] = ...` -> `[own|shared|erased] x[: T] := ...`
        if kind == TokenKind.KW_LET and prev_kind != TokenKind.DOT:
            fix = _scan_let_binding(tokens, src, i)
            if fix is not None:
                fixes.append(fix)
            i += 1
            continue

        # 2. `Slice<T>` -> `const T[]`
        if (
            kind == TokenKind.IDENT
            and tok.lexeme == "Slice"
            and i + 1 < n
            and tokens[i + 1].kind == TokenKind.LT
        ):
            matched = _find_matching_angle(tokens, i + 1)
            if matched is not None:
                _close_idx, end_line, end_col, end_off, _commas = matched
                inner_raw = src[tokens[i + 1].span.end_offset : end_off - 1].strip()
                inner = _canonicalize_type_fragment(inner_raw)
                repl = f"const {inner}[]"
                orig = src[tok.span.start_offset : end_off]
                fixes.append(
                    StrictFix(
                        code="E4002",
                        message=f"legacy slice type `{orig}`; use canonical `{repl}`",
                        hint=f"replace `{orig}` with `{repl}`",
                        line=tok.span.start_line,
                        col=tok.span.start_col,
                        end_line=end_line,
                        end_col=end_col,
                        replacement=repl,
                        title=f"Replace `{orig}` with `{repl}`",
                    )
                )
            i += 1
            continue

        # 3. `MutSlice<T>` -> `mut name: T[]` (param without `mut`) or `T[]` (param with `mut` / standalone)
        if (
            kind == TokenKind.IDENT
            and tok.lexeme == "MutSlice"
            and i + 1 < n
            and tokens[i + 1].kind == TokenKind.LT
        ):
            matched = _find_matching_angle(tokens, i + 1)
            if matched is not None:
                _close_idx, end_line, end_col, end_off, _commas = matched
                inner_raw = src[tokens[i + 1].span.end_offset : end_off - 1].strip()
                inner = _canonicalize_type_fragment(inner_raw)
                orig = src[tok.span.start_offset : end_off]

                # Check if immediately preceded by `<param_name>:` (without `mut`) in a parameter list
                if (
                    i >= 2
                    and tokens[i - 1].kind == TokenKind.COLON
                    and tokens[i - 2].kind in (TokenKind.IDENT, TokenKind.KW_FLAGS)
                    and (i < 3 or tokens[i - 3].kind in (TokenKind.LPAREN, TokenKind.COMMA))
                ):
                    pname_tok = tokens[i - 2]
                    repl = f"mut {pname_tok.lexeme}: {inner}[]"
                    fixes.append(
                        StrictFix(
                            code="E4002",
                            message=f"legacy mutable slice type `{orig}`; use canonical `mut {pname_tok.lexeme}: {inner}[]`",
                            hint=f"replace `{pname_tok.lexeme}: {orig}` with `{repl}`",
                            line=pname_tok.span.start_line,
                            col=pname_tok.span.start_col,
                            end_line=end_line,
                            end_col=end_col,
                            replacement=repl,
                            title=f"Replace `{pname_tok.lexeme}: {orig}` with `{repl}`",
                        )
                    )
                else:
                    repl = f"{inner}[]"
                    fixes.append(
                        StrictFix(
                            code="E4002",
                            message=f"legacy mutable slice type `{orig}`; use canonical `mut <name>: {inner}[]` / `{repl}`",
                            hint=f"replace `{orig}` with `{repl}` (mutable slice)",
                            line=tok.span.start_line,
                            col=tok.span.start_col,
                            end_line=end_line,
                            end_col=end_col,
                            replacement=repl,
                            title=f"Replace `{orig}` with `{repl}`",
                        )
                    )
            i += 1
            continue

        # 4. `Result<T, E>` -> `T ! E`
        if kind == TokenKind.KW_RESULT and i + 1 < n and tokens[i + 1].kind == TokenKind.LT:
            matched = _find_matching_angle(tokens, i + 1)
            if matched is not None:
                _close_idx, end_line, end_col, end_off, commas = matched
                orig = src[tok.span.start_offset : end_off]
                if len(commas) == 1:
                    c_tok = tokens[commas[0]]
                    ok_raw = src[tokens[i + 1].span.end_offset : c_tok.span.start_offset].strip()
                    err_raw = src[c_tok.span.end_offset : end_off - 1].strip()
                    ok_t = _canonicalize_type_fragment(ok_raw)
                    err_t = _canonicalize_type_fragment(err_raw)
                    repl = f"{ok_t} ! {err_t}"
                else:
                    repl = None
                fixes.append(
                    StrictFix(
                        code="E4002",
                        message=f"legacy result type `{orig}`; use canonical `{repl or 'T ! E'}`",
                        hint=f"replace `{orig}` with `{repl or 'T ! E'}`",
                        line=tok.span.start_line,
                        col=tok.span.start_col,
                        end_line=end_line,
                        end_col=end_col,
                        replacement=repl,
                        title=f"Replace `{orig}` with `{repl or 'T ! E'}`",
                    )
                )
            i += 1
            continue

        # 5. `Option<T>` -> `?T`
        if kind == TokenKind.KW_OPTION and i + 1 < n and tokens[i + 1].kind == TokenKind.LT:
            matched = _find_matching_angle(tokens, i + 1)
            if matched is not None:
                _close_idx, end_line, end_col, end_off, _commas = matched
                inner_raw = src[tokens[i + 1].span.end_offset : end_off - 1].strip()
                inner = _canonicalize_type_fragment(inner_raw)
                repl = f"?{inner}"
                orig = src[tok.span.start_offset : end_off]
                fixes.append(
                    StrictFix(
                        code="E4002",
                        message=f"legacy option type `{orig}`; use canonical `{repl}`",
                        hint=f"replace `{orig}` with `{repl}`",
                        line=tok.span.start_line,
                        col=tok.span.start_col,
                        end_line=end_line,
                        end_col=end_col,
                        replacement=repl,
                        title=f"Replace `{orig}` with `{repl}`",
                    )
                )
            i += 1
            continue

        # 6. `ptr<T>` -> `*T` (or `const *T` for `ptr<const T>`)
        if kind == TokenKind.KW_PTR and i + 1 < n and tokens[i + 1].kind == TokenKind.LT:
            matched = _find_matching_angle(tokens, i + 1)
            if matched is not None:
                _close_idx, end_line, end_col, end_off, _commas = matched
                inner_raw = src[tokens[i + 1].span.end_offset : end_off - 1].strip()
                inner = _canonicalize_type_fragment(inner_raw)
                if inner.startswith("const "):
                    repl = f"const *{inner[6:].strip()}"
                else:
                    repl = f"*{inner}"
                orig = src[tok.span.start_offset : end_off]
                fixes.append(
                    StrictFix(
                        code="E4002",
                        message=f"legacy pointer type `{orig}`; use canonical `{repl}`",
                        hint=f"replace `{orig}` with `{repl}`",
                        line=tok.span.start_line,
                        col=tok.span.start_col,
                        end_line=end_line,
                        end_col=end_col,
                        replacement=repl,
                        title=f"Replace `{orig}` with `{repl}`",
                    )
                )
            i += 1
            continue

        # 7. `match` -> `switch`
        if kind == TokenKind.KW_MATCH and prev_kind != TokenKind.DOT:
            fixes.append(
                StrictFix(
                    code="E4002",
                    message="legacy `match` keyword; use canonical `switch`",
                    hint="replace `match` with `switch`",
                    line=tok.span.start_line,
                    col=tok.span.start_col,
                    end_line=tok.span.end_line,
                    end_col=tok.span.end_col,
                    replacement="switch",
                    title="Replace `match` with `switch`",
                )
            )
            i += 1
            continue

        # 8. `break` -> `stop`
        if kind == TokenKind.KW_BREAK and prev_kind != TokenKind.DOT:
            fixes.append(
                StrictFix(
                    code="E4002",
                    message="legacy `break` keyword; use canonical `stop`",
                    hint="replace `break` with `stop`",
                    line=tok.span.start_line,
                    col=tok.span.start_col,
                    end_line=tok.span.end_line,
                    end_col=tok.span.end_col,
                    replacement="stop",
                    title="Replace `break` with `stop`",
                )
            )
            i += 1
            continue

        # 9. `continue` -> `next`
        if kind == TokenKind.KW_CONTINUE and prev_kind != TokenKind.DOT:
            fixes.append(
                StrictFix(
                    code="E4002",
                    message="legacy `continue` keyword; use canonical `next`",
                    hint="replace `continue` with `next`",
                    line=tok.span.start_line,
                    col=tok.span.start_col,
                    end_line=tok.span.end_line,
                    end_col=tok.span.end_col,
                    replacement="next",
                    title="Replace `continue` with `next`",
                )
            )
            i += 1
            continue

        # 10. `Enum::Variant` / `Type::member` (`::`) -> `.`
        if kind == TokenKind.COLON_COLON:
            lhs = tokens[i - 1].lexeme if i > 0 else ""
            rhs = tokens[i + 1].lexeme if i + 1 < n else ""
            pair_desc = f"`{lhs}::{rhs}` -> `{lhs}.{rhs}`" if lhs and rhs else "`::` -> `.`"
            fixes.append(
                StrictFix(
                    code="E4002",
                    message=f"legacy `::` path separator ({pair_desc}); use canonical `.`",
                    hint=f"replace `::` with `.` ({pair_desc})",
                    line=tok.span.start_line,
                    col=tok.span.start_col,
                    end_line=tok.span.end_line,
                    end_col=tok.span.end_col,
                    replacement=".",
                    title=f"Replace `::` with `.` ({pair_desc})",
                )
            )
            i += 1
            continue

        # 11. `flags enum` -> canonical `flags`
        if kind == TokenKind.KW_FLAGS and i + 1 < n and tokens[i + 1].kind == TokenKind.KW_ENUM:
            enum_tok = tokens[i + 1]
            fixes.append(
                StrictFix(
                    code="E4002",
                    message="non-canonical `flags enum`; ZC uses `flags Name[: uN] { ... }` directly",
                    hint="replace `flags enum` with `flags`",
                    line=tok.span.start_line,
                    col=tok.span.start_col,
                    end_line=enum_tok.span.end_line,
                    end_col=enum_tok.span.end_col,
                    replacement="flags",
                    title="Replace `flags enum` with `flags`",
                )
            )
            i += 2
            continue

        i += 1

    return fixes


def check_strict_syntax(src: str, filename: str = "<input>") -> List[ZcError]:
    """Return one `ZcError` (`E4002`) per legacy syntax finding in `src`."""
    fixes = find_legacy_syntax(src, filename=filename)
    errors: List[ZcError] = []
    for fix in fixes:
        span = SourceSpan(
            file=filename,
            start_line=fix.line,
            start_col=fix.col,
            end_line=fix.end_line,
            end_col=fix.end_col,
        )
        diag_fixes: Tuple[DiagnosticFix, ...] = ()
        if fix.replacement is not None:
            diag_fixes = (
                DiagnosticFix(
                    title=fix.title,
                    edits=(TextEdit.from_span(span, fix.replacement),),
                    confidence="exact",
                ),
            )
        errors.append(
            ZcError.single(
                code="E4002",
                message=fix.message,
                span=span,
                hint=fix.hint,
                kind="legacy_syntax",
                fixes=diag_fixes,
            )
        )
    return errors
