"""Canonical ZC strict syntax checker (`E4002`) and quick-fix generator.

Token-aware scanner built on `zclang.lexer.tokenize` so comments, string literals,
and character literals are never false-positived.

Detects legacy v0/v4.5 syntax constructs and produces exact replacement spans:
  1. `let [mut|own|shared|erased] x[: T] = ...` -> canonical `[own|shared|erased] x[: T] := ...`
     (tuple destructuring `let (a, b) = ...` is preserved because ZC has no `(a, b) :=` form)
  2. `Slice<T>` -> `const T[]`
  3. `MutSlice<T>` -> `T[]` (slices are mutable by default)
  4. `Result<T, E>` -> `T ! E`
  5. `Option<T>` -> `?T`
  6. `ptr<T>` -> `*T` (or `const *T` for `ptr<const T>`)
  7. `match` -> `switch`
  8. `break` -> `stop`
  9. `continue` -> `next`
  10. `Enum::Variant` / `Type::member` (`::`) -> `.`
  11. `flags enum` -> `flags`
  12. Legacy `mut` in parameters (`mut dst: T[]` -> `dst: T[]`, `mut self` -> `&self`,
      `mut r: T` -> `r: &T`) and call-arg/subslice expressions (`mut pkt[0..n]` -> `pkt[0..n]`)
  13. Legacy `VarArray<T>` -> `T[..]`, `vararray<T>(cap)` -> `T[..cap]`,
      `vararray<T>[...]` -> `T[..][...]`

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

_ANGLE_LEGACY_NAMES = frozenset({"Slice", "MutSlice", "VarArray"})

_CONTEXTUAL_IDENT_KINDS = frozenset(
    {
        TokenKind.IDENT,
        TokenKind.KW_NEXT,
        TokenKind.KW_RAW,
        TokenKind.KW_PACKED,
        TokenKind.KW_COLD,
        TokenKind.KW_HOT,
        TokenKind.KW_PIPE,
        TokenKind.KW_CSOURCE,
        TokenKind.KW_LINK,
        TokenKind.KW_FLAGS,
    }
)


def _find_matching_delim(
    tokens: Sequence[Token], open_idx: int, open_kind: TokenKind, close_kind: TokenKind
) -> Optional[int]:
    """Return index of matching closing delimiter for `tokens[open_idx]`, or `None`."""
    n = len(tokens)
    if open_idx >= n or tokens[open_idx].kind != open_kind:
        return None
    depth = 0
    idx = open_idx
    while idx < n:
        k = tokens[idx].kind
        if k == TokenKind.EOF:
            return None
        if k == open_kind:
            depth += 1
        elif k == close_kind:
            depth -= 1
            if depth == 0:
                return idx
        idx += 1
    return None


def _is_let_tuple_context(tokens: Sequence[Token], idx: int) -> bool:
    """Return True if `idx` sits inside the `( ... )` LHS of a `let (...) = ...` tuple binding."""
    depth = 0
    j = idx - 1
    while j >= 0:
        k = tokens[j].kind
        if k == TokenKind.RPAREN:
            depth += 1
        elif k == TokenKind.LPAREN:
            if depth == 0:
                return j > 0 and tokens[j - 1].kind == TokenKind.KW_LET
            depth -= 1
        elif k in (TokenKind.SEMI, TokenKind.LBRACE, TokenKind.RBRACE):
            return False
        j -= 1
    return False


def _is_mutable_slice_type_text(canon_ty: str) -> bool:
    """Return True if canonical type text is a mutable slice `T[]` (not `const T[]`)."""
    t = canon_ty.strip()
    return t.endswith("[]") and not t.startswith("const ")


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
                elif tok.kind == TokenKind.IDENT and tok.lexeme == "VarArray":
                    inner = _canonicalize_type_fragment(text[inner_start:inner_end])
                    repl = f"{inner}[..]"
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
) -> Tuple[Optional[StrictFix], int]:
    """Analyze a `let` token at `let_idx` and return `(StrictFix | None, next_idx)`.

    Returns `(None, let_idx + 1)` for tuple destructuring `let (a, b) = ...`.
    """
    n = len(tokens)
    let_tok = tokens[let_idx]
    if let_idx + 1 >= n:
        return None, let_idx + 1
    next_tok = tokens[let_idx + 1]

    # Legacy tuple destructuring `let [mut] (a, b) = ...` -> `(a, b) := ...`
    if next_tok.kind == TokenKind.LPAREN or (
        next_tok.kind == TokenKind.KW_MUT
        and let_idx + 2 < n
        and tokens[let_idx + 2].kind == TokenKind.LPAREN
    ):
        lp_idx = let_idx + 1 if next_tok.kind == TokenKind.LPAREN else let_idx + 2
        rp_idx = _find_matching_delim(tokens, lp_idx, TokenKind.LPAREN, TokenKind.RPAREN)
        if rp_idx is not None:
            eq_scan = rp_idx + 1
            if eq_scan < n and tokens[eq_scan].kind == TokenKind.EQ:
                tuple_inner = src[tokens[lp_idx].span.start_offset : tokens[rp_idx].span.end_offset]
                repl = f"{tuple_inner} :="
                orig = src[let_tok.span.start_offset : tokens[eq_scan].span.end_offset]
                return (
                    StrictFix(
                        code="E4002",
                        message=f"legacy `let` tuple binding `{orig}`; use canonical `{repl} ...`",
                        hint=f"replace `{orig}` with `{repl}`",
                        line=let_tok.span.start_line,
                        col=let_tok.span.start_col,
                        end_line=tokens[eq_scan].span.end_line,
                        end_col=tokens[eq_scan].span.end_col,
                        replacement=repl,
                        title=f"Convert `{orig}` to `{repl}`",
                    ),
                    eq_scan + 1,
                )
        return (
            StrictFix(
                code="E4002",
                message="legacy `let` tuple binding; use canonical `(a, b) := ...` syntax",
                hint="replace `let (a, b) = expr` with `(a, b) := expr`",
                line=let_tok.span.start_line,
                col=let_tok.span.start_col,
                end_line=let_tok.span.end_line,
                end_col=let_tok.span.end_col,
                replacement=None,
                title="Use canonical `:=` tuple binding",
            ),
            let_idx + 1,
        )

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
        return (
            StrictFix(
                code="E4002",
                message="legacy `let` binding; use canonical `x := expr` syntax",
                hint="replace `let [mut] x = expr` with `x := expr`",
                line=let_tok.span.start_line,
                col=let_tok.span.start_col,
                end_line=let_tok.span.end_line,
                end_col=let_tok.span.end_col,
                replacement=None,
                title="Use canonical `:=` variable binding",
            ),
            let_idx + 1,
        )

    # Tuple destructuring with modifier `let own/shared/erased (a, b) = ...`
    if tokens[j].kind == TokenKind.LPAREN:
        return (
            StrictFix(
                code="E4002",
                message="legacy `let` tuple binding; use canonical `(a, b) := ...` syntax",
                hint="replace `let (a, b) = expr` with `(a, b) := expr`",
                line=let_tok.span.start_line,
                col=let_tok.span.start_col,
                end_line=let_tok.span.end_line,
                end_col=let_tok.span.end_col,
                replacement=None,
                title="Use canonical `:=` tuple binding",
            ),
            j + 1,
        )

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
        return (
            StrictFix(
                code="E4002",
                message=f"legacy `{legacy_head}` declaration; use canonical `{repl} ...`",
                hint=f"replace `{src[let_tok.span.start_offset : eq_tok.span.end_offset]}` with `{repl}`",
                line=let_tok.span.start_line,
                col=let_tok.span.start_col,
                end_line=eq_tok.span.end_line,
                end_col=eq_tok.span.end_col,
                replacement=repl,
                title=f"Convert `{legacy_head} {name_text}` to `{repl}`",
            ),
            eq_idx + 1,
        )

    return (
        StrictFix(
            code="E4002",
            message="legacy `let` declaration; use canonical `:=` binding",
            hint="replace `let [mut] x = expr` with `x := expr`",
            line=let_tok.span.start_line,
            col=let_tok.span.start_col,
            end_line=let_tok.span.end_line,
            end_col=let_tok.span.end_col,
            replacement=None,
            title="Convert `let` to canonical `:=`",
        ),
        let_idx + 1,
    )


def _scan_mut_usage(
    tokens: Sequence[Token], src: str, mut_idx: int
) -> Tuple[Optional[StrictFix], int]:
    """Analyze a standalone `mut` token in parameter or expression/call-arg position."""
    n = len(tokens)
    mut_tok = tokens[mut_idx]
    prev_kind = tokens[mut_idx - 1].kind if mut_idx > 0 else None

    # Ignore `let [own|shared|erased] mut ...` and tuple destructuring `let (mut a, mut b) = ...`
    if prev_kind == TokenKind.KW_LET:
        return None, mut_idx + 1
    if prev_kind in _MULT_KINDS and mut_idx >= 2 and tokens[mut_idx - 2].kind == TokenKind.KW_LET:
        return None, mut_idx + 1
    if _is_let_tuple_context(tokens, mut_idx):
        return None, mut_idx + 1
    if mut_idx + 1 >= n or tokens[mut_idx + 1].kind == TokenKind.EOF:
        return None, mut_idx + 1

    nxt = tokens[mut_idx + 1]

    # Case 1: `mut self` -> `&self`
    if (
        nxt.kind == TokenKind.IDENT
        and nxt.lexeme == "self"
        and (mut_idx + 2 >= n or tokens[mut_idx + 2].kind != TokenKind.COLON)
    ):
        return (
            StrictFix(
                code="E4002",
                message="legacy `mut self` receiver; use canonical `&self`",
                hint="replace `mut self` with `&self`",
                line=mut_tok.span.start_line,
                col=mut_tok.span.start_col,
                end_line=nxt.span.end_line,
                end_col=nxt.span.end_col,
                replacement="&self",
                title="Replace `mut self` with `&self`",
            ),
            mut_idx + 2,
        )

    # Case 2: Parameter position `mut name: Type`
    if (
        nxt.kind in _CONTEXTUAL_IDENT_KINDS
        and mut_idx + 2 < n
        and tokens[mut_idx + 2].kind == TokenKind.COLON
    ):
        ty_start = mut_idx + 3
        paren_d = 0
        bracket_d = 0
        angle_d = 0
        scan = ty_start
        while scan < n:
            tk = tokens[scan].kind
            if tk == TokenKind.EOF:
                break
            if paren_d == 0 and bracket_d == 0 and angle_d == 0 and tk in (
                TokenKind.COMMA,
                TokenKind.RPAREN,
                TokenKind.SEMI,
                TokenKind.LBRACE,
                TokenKind.RBRACE,
                TokenKind.EQ,
                TokenKind.COLON_EQ,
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
            scan += 1

        ty_end_idx = scan - 1
        if ty_end_idx >= ty_start:
            raw_ty = src[tokens[ty_start].span.start_offset : tokens[ty_end_idx].span.end_offset].strip()
            canon_ty = _canonicalize_type_fragment(raw_ty)
            orig = src[mut_tok.span.start_offset : tokens[ty_end_idx].span.end_offset]
            if _is_mutable_slice_type_text(canon_ty):
                repl = f"{nxt.lexeme}: {canon_ty}"
                msg = (
                    f"legacy `mut` on slice parameter `{orig}`; "
                    f"slices `{canon_ty}` are mutable by default — use `{repl}`"
                )
            else:
                ref_ty = canon_ty if canon_ty.startswith("&") else f"&{canon_ty}"
                repl = f"{nxt.lexeme}: {ref_ty}"
                msg = (
                    f"legacy `mut` parameter `{orig}`; "
                    f"use canonical single-level reference `{repl}`"
                )
            return (
                StrictFix(
                    code="E4002",
                    message=msg,
                    hint=f"replace `{orig}` with `{repl}`",
                    line=mut_tok.span.start_line,
                    col=mut_tok.span.start_col,
                    end_line=tokens[ty_end_idx].span.end_line,
                    end_col=tokens[ty_end_idx].span.end_col,
                    replacement=repl,
                    title=f"Replace `{orig}` with `{repl}`",
                ),
                ty_end_idx + 1,
            )

    # Case 3: Call-argument / subslice expression `mut pkt[0..n]` -> `pkt[0..n]`
    j = mut_idx + 1
    if tokens[j].kind in _CONTEXTUAL_IDENT_KINDS:
        end_idx = j
        j += 1
        while j < n:
            tk = tokens[j].kind
            if tk == TokenKind.DOT and j + 1 < n and tokens[j + 1].kind in _CONTEXTUAL_IDENT_KINDS:
                end_idx = j + 1
                j += 2
            elif tk == TokenKind.LBRACKET:
                rb = _find_matching_delim(tokens, j, TokenKind.LBRACKET, TokenKind.RBRACKET)
                if rb is None:
                    break
                end_idx = rb
                j = rb + 1
            else:
                break
        expr_text = src[tokens[mut_idx + 1].span.start_offset : tokens[end_idx].span.end_offset]
        orig = src[mut_tok.span.start_offset : tokens[end_idx].span.end_offset]
        return (
            StrictFix(
                code="E4002",
                message=f"legacy `mut` in expression `{orig}`; slices and mutable buffers do not need `mut` — use `{expr_text}`",
                hint=f"replace `{orig}` with `{expr_text}`",
                line=mut_tok.span.start_line,
                col=mut_tok.span.start_col,
                end_line=tokens[end_idx].span.end_line,
                end_col=tokens[end_idx].span.end_col,
                replacement=expr_text,
                title=f"Replace `{orig}` with `{expr_text}`",
            ),
            end_idx + 1,
        )

    return (
        StrictFix(
            code="E4002",
            message="legacy `mut` keyword; ZC uses `const` + `&T` and mutable-by-default slices `T[]`",
            hint="remove `mut` (or use `r: &T` for mutable reference parameters)",
            line=mut_tok.span.start_line,
            col=mut_tok.span.start_col,
            end_line=mut_tok.span.end_line,
            end_col=mut_tok.span.end_col,
            replacement=None,
            title="Remove legacy `mut`",
        ),
        mut_idx + 1,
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
            fix, next_i = _scan_let_binding(tokens, src, i)
            if fix is not None:
                fixes.append(fix)
            i = next_i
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

        # 3. `MutSlice<T>` -> `T[]` (slices are mutable by default in canonical ZC)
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
                repl = f"{inner}[]"
                fixes.append(
                    StrictFix(
                        code="E4002",
                        message=f"legacy mutable slice type `{orig}`; use canonical `{repl}` (slices are mutable by default)",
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

        # 12. Legacy `mut` in parameter (`mut dst: T[]` -> `dst: T[]`, `mut r: T` -> `r: &T`,
        #     `mut self` -> `&self`) or call-arg/subslice expression (`mut pkt[0..n]` -> `pkt[0..n]`)
        if kind == TokenKind.KW_MUT and prev_kind != TokenKind.DOT:
            fix, next_i = _scan_mut_usage(tokens, src, i)
            if fix is not None:
                fixes.append(fix)
            i = next_i
            continue

        # 13. Legacy `VarArray<T>` -> `T[..]`
        if (
            kind == TokenKind.IDENT
            and tok.lexeme == "VarArray"
            and i + 1 < n
            and tokens[i + 1].kind == TokenKind.LT
        ):
            matched = _find_matching_angle(tokens, i + 1)
            if matched is not None:
                close_idx, end_line, end_col, end_off, _commas = matched
                inner_raw = src[tokens[i + 1].span.end_offset : end_off - 1].strip()
                inner = _canonicalize_type_fragment(inner_raw)
                repl = f"{inner}[..]"
                orig = src[tok.span.start_offset : end_off]
                fixes.append(
                    StrictFix(
                        code="E4002",
                        message=f"legacy VarArray type `{orig}`; use canonical `{repl}`",
                        hint=f"replace `{orig}` with `{repl}`",
                        line=tok.span.start_line,
                        col=tok.span.start_col,
                        end_line=end_line,
                        end_col=end_col,
                        replacement=repl,
                        title=f"Replace `{orig}` with `{repl}`",
                    )
                )
                i = close_idx + 1
                continue
            i += 1
            continue

        # 14. Legacy `vararray<T>(cap)` -> `T[..cap]` and `vararray<T>[...]` -> `T[..][...]`
        if kind == TokenKind.KW_VARARRAY and i + 1 < n and tokens[i + 1].kind == TokenKind.LT:
            matched = _find_matching_angle(tokens, i + 1)
            if matched is not None:
                close_idx, end_line, end_col, end_off, _commas = matched
                inner_raw = src[tokens[i + 1].span.end_offset : end_off - 1].strip()
                inner = _canonicalize_type_fragment(inner_raw)
                if close_idx + 1 < n and tokens[close_idx + 1].kind == TokenKind.LPAREN:
                    rp_idx = _find_matching_delim(
                        tokens, close_idx + 1, TokenKind.LPAREN, TokenKind.RPAREN
                    )
                    if rp_idx is not None:
                        cap_raw = src[
                            tokens[close_idx + 1].span.end_offset : tokens[rp_idx].span.start_offset
                        ].strip()
                        repl = f"{inner}[..{cap_raw}]"
                        orig = src[tok.span.start_offset : tokens[rp_idx].span.end_offset]
                        fixes.append(
                            StrictFix(
                                code="E4002",
                                message=f"legacy VarArray constructor `{orig}`; use canonical `{repl}`",
                                hint=f"replace `{orig}` with `{repl}`",
                                line=tok.span.start_line,
                                col=tok.span.start_col,
                                end_line=tokens[rp_idx].span.end_line,
                                end_col=tokens[rp_idx].span.end_col,
                                replacement=repl,
                                title=f"Replace `{orig}` with `{repl}`",
                            )
                        )
                        i = rp_idx + 1
                        continue
                elif close_idx + 1 < n and tokens[close_idx + 1].kind == TokenKind.LBRACKET:
                    rb_idx = _find_matching_delim(
                        tokens, close_idx + 1, TokenKind.LBRACKET, TokenKind.RBRACKET
                    )
                    if rb_idx is not None:
                        elems_raw = src[
                            tokens[close_idx + 1].span.end_offset : tokens[rb_idx].span.start_offset
                        ].strip()
                        repl = f"{inner}[..][{elems_raw}]"
                        orig = src[tok.span.start_offset : tokens[rb_idx].span.end_offset]
                        fixes.append(
                            StrictFix(
                                code="E4002",
                                message=f"legacy VarArray literal `{orig}`; use canonical `{repl}`",
                                hint=f"replace `{orig}` with `{repl}`",
                                line=tok.span.start_line,
                                col=tok.span.start_col,
                                end_line=tokens[rb_idx].span.end_line,
                                end_col=tokens[rb_idx].span.end_col,
                                replacement=repl,
                                title=f"Replace `{orig}` with `{repl}`",
                            )
                        )
                        i = rb_idx + 1
                        continue
                orig = src[tok.span.start_offset : end_off]
                repl = f"{inner}[..]"
                fixes.append(
                    StrictFix(
                        code="E4002",
                        message=f"legacy `vararray` syntax `{orig}`; use canonical `{repl}`",
                        hint=f"replace `{orig}` with `{repl}`",
                        line=tok.span.start_line,
                        col=tok.span.start_col,
                        end_line=end_line,
                        end_col=end_col,
                        replacement=repl,
                        title=f"Replace `{orig}` with `{repl}`",
                    )
                )
                i = close_idx + 1
                continue
            i += 1
            continue

        # 15. Legacy fixed-array type `[T; N]` -> canonical `T[N]`
        if kind == TokenKind.LBRACKET:
            rb_idx = _find_matching_delim(tokens, i, TokenKind.LBRACKET, TokenKind.RBRACKET)
            if rb_idx is not None and rb_idx > i + 2:
                # Find top-level `;` inside `[...]`
                semi_idx: Optional[int] = None
                p_d = 0
                b_d = 0
                a_d = 0
                for k in range(i + 1, rb_idx):
                    tk = tokens[k].kind
                    if tk == TokenKind.LPAREN:
                        p_d += 1
                    elif tk == TokenKind.RPAREN:
                        p_d -= 1
                    elif tk == TokenKind.LBRACKET:
                        b_d += 1
                    elif tk == TokenKind.RBRACKET:
                        b_d -= 1
                    elif tk == TokenKind.LT:
                        a_d += 1
                    elif tk == TokenKind.GT:
                        a_d = max(0, a_d - 1)
                    elif tk == TokenKind.SEMI and p_d == 0 and b_d == 0 and a_d == 0:
                        semi_idx = k
                        break
                if semi_idx is not None and semi_idx > i + 1 and semi_idx + 1 < rb_idx:
                    first_tok = tokens[i + 1]
                    _LITERAL_HEADS = (
                        TokenKind.INT_LIT,
                        TokenKind.FLOAT_LIT,
                        TokenKind.STR_LIT,
                        TokenKind.CSTR_LIT,
                        TokenKind.BYTES_LIT,
                        TokenKind.CHAR_LIT,
                        TokenKind.KW_TRUE,
                        TokenKind.KW_FALSE,
                        TokenKind.KW_NONE,
                        TokenKind.KW_UNINIT,
                        TokenKind.MINUS,
                        TokenKind.BANG,
                        TokenKind.TILDE,
                    )
                    _PRIM_TYPE_KINDS = (
                        TokenKind.KW_I32,
                        TokenKind.KW_I64,
                        TokenKind.KW_U64,
                        TokenKind.KW_BOOL,
                        TokenKind.KW_UNIT,
                        TokenKind.KW_VOID,
                        TokenKind.KW_CSTR,
                        TokenKind.KW_OPTION,
                        TokenKind.KW_RESULT,
                        TokenKind.KW_PTR,
                        TokenKind.KW_CONST,
                        TokenKind.QUESTION,
                        TokenKind.STAR,
                    )
                    _PRIM_TYPE_NAMES = frozenset({
                        "u8", "u16", "u32", "u64", "usize",
                        "i8", "i16", "i32", "i64", "isize",
                        "f32", "f64", "bool", "cstr", "unit", "void",
                        "u8x16", "i32x4", "u32x4", "f32x4",
                        "u8x32", "i32x8", "u32x8", "f32x8",
                    })
                    is_prim_head = (
                        first_tok.kind in _PRIM_TYPE_KINDS
                        or (first_tok.kind == TokenKind.IDENT and first_tok.lexeme in _PRIM_TYPE_NAMES)
                    )
                    in_type_pos = prev_kind in (
                        TokenKind.ARROW,
                        TokenKind.QUESTION,
                        TokenKind.STAR,
                        TokenKind.KW_CONST,
                        TokenKind.KW_AS,
                    )
                    if prev_kind == TokenKind.COLON:
                        # Distinguish `x: [T; N]` / `fn f(x: [T; N])` from ternary `c ? a : [0; N]`
                        # Look back on the same statement for `?` before `:`
                        has_ternary_q = False
                        scan_b = i - 2
                        while scan_b >= 0 and tokens[scan_b].kind not in (
                            TokenKind.SEMI, TokenKind.LBRACE, TokenKind.RBRACE, TokenKind.COMMA, TokenKind.LPAREN
                        ):
                            if tokens[scan_b].kind == TokenKind.QUESTION:
                                has_ternary_q = True
                                break
                            scan_b -= 1
                        if not has_ternary_q:
                            in_type_pos = True
                    elif prev_kind == TokenKind.EQ and i >= 3 and tokens[i - 3].kind == TokenKind.IDENT and tokens[i - 3].lexeme == "type":
                        in_type_pos = True
                    if first_tok.kind not in _LITERAL_HEADS and (is_prim_head or in_type_pos):
                        # Make sure element slice doesn't look like a function call/struct literal expression
                        inner_slice = tokens[i + 1 : semi_idx]
                        has_expr_op = any(
                            t.kind in (TokenKind.LBRACE, TokenKind.PLUS, TokenKind.MINUS, TokenKind.SLASH, TokenKind.EQ_EQ)
                            for t in inner_slice
                        )
                        if not has_expr_op and (is_prim_head or (len(inner_slice) == 1 and first_tok.kind == TokenKind.IDENT and first_tok.lexeme[:1].isupper())):
                            elem_raw = src[tokens[i + 1].span.start_offset : tokens[semi_idx].span.start_offset].strip()
                            len_raw = src[tokens[semi_idx + 1].span.start_offset : tokens[rb_idx].span.start_offset].strip()
                            canon_elem = _canonicalize_type_fragment(elem_raw)
                            repl = f"{canon_elem}[{len_raw}]"
                            orig = src[tok.span.start_offset : tokens[rb_idx].span.end_offset]
                            fixes.append(
                                StrictFix(
                                    code="E4002",
                                    message=f"legacy fixed-array type `{orig}`; use canonical `{repl}`",
                                    hint=f"replace `{orig}` with `{repl}`",
                                    line=tok.span.start_line,
                                    col=tok.span.start_col,
                                    end_line=tokens[rb_idx].span.end_line,
                                    end_col=tokens[rb_idx].span.end_col,
                                    replacement=repl,
                                    title=f"Replace `{orig}` with `{repl}`",
                                )
                            )
                            i = rb_idx + 1
                            continue

        # 16. Legacy uppercase `None` expression -> canonical lowercase `none`
        #     (Preserve `None =>` switch patterns, `Option.None` / `Enum.None`, and `enum ... { None }` variants)
        if kind == TokenKind.IDENT and tok.lexeme == "None" and prev_kind not in (TokenKind.DOT, TokenKind.COLON_COLON):
            next_kind = tokens[i + 1].kind if i + 1 < n else TokenKind.EOF
            is_pattern_or_decl = False
            if next_kind in (TokenKind.FAT_ARROW, TokenKind.PIPE, TokenKind.COLON) or prev_kind == TokenKind.PIPE:
                is_pattern_or_decl = True
            else:
                # Check if inside a `switch`/`match` arm pattern (reaches `=>` before `;`/`{`/`}`/`=`/`:=`/`return`)
                k = i + 1
                p_d = 0
                while k < n:
                    tk = tokens[k].kind
                    if tk == TokenKind.EOF:
                        break
                    if tk == TokenKind.LPAREN:
                        p_d += 1
                    elif tk == TokenKind.RPAREN:
                        if p_d > 0:
                            p_d -= 1
                    elif p_d == 0 and tk == TokenKind.FAT_ARROW:
                        is_pattern_or_decl = True
                        break
                    elif p_d == 0 and tk in (
                        TokenKind.SEMI,
                        TokenKind.LBRACE,
                        TokenKind.RBRACE,
                        TokenKind.EQ,
                        TokenKind.COLON_EQ,
                        TokenKind.KW_RETURN,
                    ):
                        break
                    k += 1
            if not is_pattern_or_decl:
                # Check if inside an `enum ... { ... }` or `flags ... { ... }` definition
                b_d = 0
                j_b = i - 1
                while j_b >= 0:
                    tk = tokens[j_b].kind
                    if tk == TokenKind.RBRACE:
                        b_d += 1
                    elif tk == TokenKind.LBRACE:
                        if b_d == 0:
                            # Look back past the enum/flags header name
                            h = j_b - 1
                            while h >= 0 and tokens[h].kind not in (
                                TokenKind.SEMI, TokenKind.LBRACE, TokenKind.RBRACE, TokenKind.KW_FN, TokenKind.KW_STRUCT
                            ):
                                if tokens[h].kind in (TokenKind.KW_ENUM, TokenKind.KW_FLAGS):
                                    is_pattern_or_decl = True
                                    break
                                h -= 1
                            break
                        b_d -= 1
                    j_b -= 1
            if not is_pattern_or_decl:
                fixes.append(
                    StrictFix(
                        code="E4002",
                        message="legacy `None` expression; use canonical lowercase `none`",
                        hint="replace `None` with `none`",
                        line=tok.span.start_line,
                        col=tok.span.start_col,
                        end_line=tok.span.end_line,
                        end_col=tok.span.end_col,
                        replacement="none",
                        title="Replace `None` with `none`",
                    )
                )
            i += 1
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
