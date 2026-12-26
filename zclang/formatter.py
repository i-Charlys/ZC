"""Canonical comment-preserving source formatter for ZC (`zc fmt`).

Pure Python 3 stdlib only. Guarantees:
  - Preserves all line (`// ...`) and nested block (`/* ... */`) comments verbatim.
  - Preserves all string literals, byte string literals (`b"..."`), char/byte literals
    (`'a'`, `'\n'`, `'\x41'`, `b'a'`), numeric literals (including `_` digit separators
    and `u1..u64`/`i1..i64`/`f32`/`f64` suffixes).
  - Normalizes 4-space indentation by `{`/`(`/ `[` nesting, strips trailing whitespace,
    collapses excessive consecutive blank lines to a single blank line, ensures a single
    trailing newline (or empty string for empty input), and normalizes horizontal spacing
    around ZC 1.0/2.0 operators without breaking unary `-`, `!`, `~`, `&T`, `&expr`, `*T`,
    `?T`, `expr?`, `T ! E`, `..`, `::`, `+%`/`-%`/`*%`, `+|`/`-|`, `??`, `:=`, `=>`, `->`,
    `#[...]`, `T[..][...]`, closures `|x|`, or generic `<...>` brackets.
  - Strict idempotence: `format_source(format_source(s)) == format_source(s)`.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import sys
from typing import Dict, List, Optional, Sequence, Set, Tuple, Union


# ---------------------------------------------------------------------------
# Lossless Formatting Tokenizer
# ---------------------------------------------------------------------------

_THREE_CHAR_OPS = frozenset({"<<=", ">>=", "..="})
_TWO_CHAR_OPS = frozenset(
    {
        "#[",
        "::",
        ":=",
        "=>",
        "->",
        "..",
        "==",
        "!=",
        "<=",
        ">=",
        "><",
        "&&",
        "||",
        "|>",
        "??",
        "+%",
        "-%",
        "*%",
        "+|",
        "-|",
        "<<",
        ">>",
        "+=",
        "-=",
        "*=",
        "/=",
        "%=",
        "&=",
        "|=",
        "^=",
    }
)
_ONE_CHAR_OPS = frozenset("@+-*/%&|^~!?=<>(){}[].,;:")

_ALWAYS_BINARY_SPACE_OPS = frozenset(
    {
        ":=",
        "=>",
        "->",
        "|>",
        "??",
        "==",
        "!=",
        "<=",
        ">=",
        "><",
        "&&",
        "||",
        "+%",
        "-%",
        "*%",
        "+|",
        "-|",
        "<<",
        ">>",
        "+=",
        "-=",
        "*=",
        "/=",
        "%=",
        "&=",
        "|=",
        "^=",
        "<<=",
        ">>=",
        "=",
        "+",
        "/",
        "%",
        "^",
    }
)

_NO_SPACE_AROUND_OPS = frozenset({".", "::", "..", "..="})

_SPACE_BEFORE_LPAREN_WORDS = frozenset(
    {
        "if",
        "else",
        "while",
        "for",
        "in",
        "switch",
        "match",
        "return",
        "and",
        "or",
        "not",
        "as",
        "cold",
        "hot",
        "comptime",
        "let",
        "const",
        "mut",
        "own",
        "shared",
        "erased",
        "region",
        "raw",
        "where",
    }
)

_UNARY_PRECEDING_WORDS = frozenset(
    {
        "return",
        "if",
        "else",
        "while",
        "for",
        "in",
        "and",
        "or",
        "not",
        "switch",
        "match",
        "cold",
        "hot",
        "as",
        "let",
        "const",
        "mut",
        "own",
        "shared",
        "erased",
        "comptime",
        "pipe",
    }
)

_UNARY_PRECEDING_OPS = frozenset(
    {
        "(",
        "[",
        "{",
        ",",
        ";",
        ":",
        "=",
        ":=",
        "=>",
        "->",
        "..",
        "..=",
        "?",
        "??",
        "+",
        "-",
        "*",
        "/",
        "%",
        "&",
        "|",
        "^",
        "!",
        "~",
        "==",
        "!=",
        "<",
        ">",
        "<=",
        ">=",
        "><",
        "&&",
        "||",
        "<<",
        ">>",
        "+%",
        "-%",
        "*%",
        "+|",
        "-|",
        "+=",
        "-=",
        "*=",
        "/=",
        "%=",
        "&=",
        "|=",
        "^=",
        "<<=",
        ">>=",
        "#[",
    }
)

_TYPE_PREFIX_PRECEDING_OPS = frozenset(
    {"->", ":", ",", "(", "[", "<", "=", ":=", "=>", "?", "!"}
)

_TYPE_PREFIX_PRECEDING_WORDS = frozenset(
    {"const", "mut", "own", "shared", "erased", "pipe", "return", "as"}
)

_GENERIC_HEAD_NAMES = frozenset(
    {
        "VarArray",
        "vararray",
        "Slice",
        "MutSlice",
        "chan",
        "Option",
        "Result",
        "ptr",
        "impl",
    }
)

_VALUE_KEYWORDS = frozenset({"true", "false", "none", "self", "uninit"})
_TYPE_KEYWORDS = frozenset(
    {"i32", "i64", "u64", "bool", "unit", "void", "cstr", "Option", "Result"}
)


@dataclass(frozen=True)
class _FmtTok:
    kind: str  # "WORD" | "NUMBER" | "STRING" | "CHAR" | "OP" | "LINE_COMMENT" | "BLOCK_COMMENT"
    text: str


def _is_ident_start(ch: str) -> bool:
    return ("a" <= ch <= "z") or ("A" <= ch <= "Z") or ch == "_"


def _is_ident_cont(ch: str) -> bool:
    return _is_ident_start(ch) or ("0" <= ch <= "9")


def _is_digit(ch: str) -> bool:
    return "0" <= ch <= "9"


def _is_hex_digit(ch: str) -> bool:
    return ch in "0123456789abcdefABCDEF"


def _tokenize_source(src: str) -> List[List[_FmtTok]]:
    """Losslessly tokenize normalized-LF source into a list of logical lines of tokens.

    Multi-line block comments stay as a single `BLOCK_COMMENT` token on their starting
    line (containing internal `\\n`) so they are never mangled across lines.
    """
    lines: List[List[_FmtTok]] = []
    cur_line: List[_FmtTok] = []
    n = len(src)
    i = 0

    while i < n:
        ch = src[i]

        if ch == "\n":
            lines.append(cur_line)
            cur_line = []
            i += 1
            continue

        if ch in " \t\x0b\x0c":
            i += 1
            continue

        # Line comment `// ...`
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            start = i
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            cur_line.append(_FmtTok("LINE_COMMENT", src[start:i].rstrip()))
            continue

        # Nested block comment `/* ... */`
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            start = i
            i += 2
            depth = 1
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "*":
                    depth += 1
                    i += 2
                elif src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            cur_line.append(_FmtTok("BLOCK_COMMENT", src[start:i]))
            continue

        # Prefixed string literal `b"..."` or `c"..."`
        if ch in ("b", "c") and i + 1 < n and src[i + 1] == '"':
            start = i
            i += 2  # skip `b"` / `c"`
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    i += 2
                    continue
                if c == '"':
                    i += 1
                    break
                if c == "\n":
                    break
                i += 1
            cur_line.append(_FmtTok("STRING", src[start:i]))
            continue

        # String literal `"..."`
        if ch == '"':
            start = i
            i += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    i += 2
                    continue
                if c == '"':
                    i += 1
                    break
                if c == "\n":
                    break
                i += 1
            cur_line.append(_FmtTok("STRING", src[start:i]))
            continue

        # Byte char literal `b'...'` or char literal `'...'`
        if (ch == "b" and i + 1 < n and src[i + 1] == "'") or ch == "'":
            start = i
            if ch == "b":
                i += 1
            i += 1  # opening "'"
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    i += 2
                    continue
                if c == "'":
                    i += 1
                    break
                if c == "\n":
                    break
                i += 1
            cur_line.append(_FmtTok("CHAR", src[start:i]))
            continue

        # Numeric literal (hex, bin, oct, decimal/float with `_` separators and suffixes)
        if _is_digit(ch):
            start = i
            if ch == "0" and i + 1 < n and src[i + 1] in "xXbBoO":
                prefix = src[i + 1].lower()
                i += 2
                if prefix == "x":
                    while i < n and (_is_hex_digit(src[i]) or src[i] == "_"):
                        i += 1
                elif prefix == "b":
                    while i < n and (src[i] in "01_"):
                        i += 1
                else:
                    while i < n and (src[i] in "01234567_"):
                        i += 1
            else:
                while i < n and (_is_digit(src[i]) or src[i] == "_"):
                    i += 1
                if i + 1 < n and src[i] == "." and _is_digit(src[i + 1]):
                    i += 1
                    while i < n and (_is_digit(src[i]) or src[i] == "_"):
                        i += 1
                if i < n and src[i] in "eE":
                    j = i + 1
                    if j < n and src[j] in "+-":
                        j += 1
                    if j < n and _is_digit(src[j]):
                        i = j
                        while i < n and (_is_digit(src[i]) or src[i] == "_"):
                            i += 1
            # Optional type suffix (e.g. u32, i7, f32)
            if i < n and _is_ident_start(src[i]):
                while i < n and _is_ident_cont(src[i]):
                    i += 1
            cur_line.append(_FmtTok("NUMBER", src[start:i]))
            continue

        # Typed hole `_?` (must stay contiguous with no space)
        if ch == "_" and i + 1 < n and src[i + 1] == "?":
            cur_line.append(_FmtTok("WORD", "_?"))
            i += 2
            continue

        # Identifier or keyword
        if _is_ident_start(ch):
            start = i
            i += 1
            while i < n and _is_ident_cont(src[i]):
                i += 1
            cur_line.append(_FmtTok("WORD", src[start:i]))
            continue

        # Operators (longest match: 3, 2, 1)
        if i + 2 < n and src[i : i + 3] in _THREE_CHAR_OPS:
            cur_line.append(_FmtTok("OP", src[i : i + 3]))
            i += 3
            continue
        if i + 1 < n and src[i : i + 2] in _TWO_CHAR_OPS:
            cur_line.append(_FmtTok("OP", src[i : i + 2]))
            i += 2
            continue
        if ch in _ONE_CHAR_OPS:
            cur_line.append(_FmtTok("OP", ch))
            i += 1
            continue

        # Fallback: preserve unknown character verbatim so formatter never crashes
        cur_line.append(_FmtTok("OP", ch))
        i += 1

    lines.append(cur_line)
    return lines


# ---------------------------------------------------------------------------
# Per-Line Context Classification (Generics `<...>`, Ternary `? :`, Closures `|...|`)
# ---------------------------------------------------------------------------


def _prev_code_index(tokens: Sequence[_FmtTok], idx: int) -> Optional[int]:
    """Return the index of the nearest preceding non-comment token, or None."""
    j = idx - 1
    while j >= 0:
        if tokens[j].kind not in ("LINE_COMMENT", "BLOCK_COMMENT"):
            return j
        j -= 1
    return None


def _is_upper_camel_type_name(name: str) -> bool:
    """True for multi-char UpperCamelCase type names (`Box`, `RingArq`), False for single-letter/ALL_CAPS."""
    if len(name) < 2 or not ("A" <= name[0] <= "Z"):
        return False
    # Must contain at least one lowercase letter so `MAX_SLOTS` / `N_BODIES` are excluded
    return any("a" <= ch <= "z" for ch in name)


_INVALID_GENERIC_ARG_OPS = frozenset(
    {
        ";",
        "{",
        "}",
        "=>",
        "=",
        ":=",
        "==",
        "!=",
        "<=",
        ">=",
        "><",
        "&&",
        "||",
        "+=",
        "-=",
        "*=",
        "/=",
        "%=",
        "&=",
        "|=",
        "^=",
        "<<=",
        ">>=",
        "??",
    }
)
_INVALID_GENERIC_ARG_WORDS = frozenset(
    {"and", "or", "not", "if", "else", "while", "for", "return", "switch", "match", "let"}
)
_VALID_AFTER_USER_GENERIC_OPS = frozenset(
    {"(", "[", "{", "::", ",", ")", "]", ";", "!", "->", "=", ":=", "=>", "?"}
)


def _classify_generic_angles(tokens: Sequence[_FmtTok]) -> Tuple[Set[int], Set[int]]:
    """Identify indices of `<` and `>` tokens that act as generic parameter brackets."""
    open_angles: Set[int] = set()
    close_angles: Set[int] = set()
    n = len(tokens)

    def _generic_trigger_kind(idx: int) -> int:
        """Return 2 for explicit generic trigger, 1 for UpperCamelCase type heuristic, 0 for none."""
        p1 = _prev_code_index(tokens, idx)
        if p1 is None:
            return 0
        prev = tokens[p1]
        if prev.kind == "OP" and prev.text == "::":
            return 2
        if prev.kind == "WORD" and prev.text in _GENERIC_HEAD_NAMES:
            return 2
        if prev.kind == "WORD":
            p2 = _prev_code_index(tokens, p1)
            if p2 is not None:
                prev2 = tokens[p2]
                if prev2.kind == "WORD" and prev2.text in ("fn", "struct", "enum", "impl", "contract"):
                    return 2
            if _is_upper_camel_type_name(prev.text):
                return 1
        return 0

    def _next_code_token(start_idx: int) -> Optional[_FmtTok]:
        k = start_idx
        while k < n:
            if tokens[k].kind not in ("LINE_COMMENT", "BLOCK_COMMENT"):
                return tokens[k]
            k += 1
        return None

    i = 0
    while i < n:
        tok = tokens[i]
        trig = _generic_trigger_kind(i) if (tok.kind == "OP" and tok.text == "<") else 0
        if trig > 0:
            # Try to match a balanced `>` on this line without hitting statement/expr operators
            depth = 1
            j = i + 1
            stack = [i]
            matched_pairs: List[Tuple[int, int]] = []
            valid = True
            has_inner = False
            while j < n and depth > 0:
                tj = tokens[j]
                if tj.kind in ("LINE_COMMENT", "BLOCK_COMMENT"):
                    j += 1
                    continue
                if tj.kind == "WORD" and tj.text in _INVALID_GENERIC_ARG_WORDS:
                    valid = False
                    break
                if tj.kind == "OP":
                    if tj.text in _INVALID_GENERIC_ARG_OPS:
                        valid = False
                        break
                    if tj.text == "<":
                        depth += 1
                        stack.append(j)
                    elif tj.text == ">":
                        depth -= 1
                        if stack:
                            matched_pairs.append((stack.pop(), j))
                    elif tj.text == ">>":
                        # Nested generic closing e.g. `Option<VarArray<i64>>`
                        if depth >= 2:
                            depth -= 2
                            if stack:
                                matched_pairs.append((stack.pop(), j))
                            if stack:
                                matched_pairs.append((stack.pop(), j))
                        else:
                            valid = False
                            break
                    else:
                        has_inner = True
                else:
                    has_inner = True
                j += 1
            if valid and depth == 0 and has_inner:
                if trig == 1:
                    nxt = _next_code_token(j)
                    if nxt is not None and not (
                        nxt.kind == "OP" and nxt.text in _VALID_AFTER_USER_GENERIC_OPS
                    ):
                        i += 1
                        continue
                for oi, ci in matched_pairs:
                    open_angles.add(oi)
                    close_angles.add(ci)
                i = j
                continue
        i += 1

    return open_angles, close_angles


def _classify_ternary(tokens: Sequence[_FmtTok]) -> Tuple[Set[int], Set[int]]:
    """Identify indices of `?` and `:` tokens belonging to `cond ? then : else`."""
    ternary_q: Set[int] = set()
    ternary_colon: Set[int] = set()
    n = len(tokens)

    def _is_value_end(tok: _FmtTok) -> bool:
        if tok.kind in ("NUMBER", "STRING", "CHAR"):
            return True
        if tok.kind == "WORD":
            return tok.text not in _UNARY_PRECEDING_WORDS or tok.text in _VALUE_KEYWORDS
        if tok.kind == "OP" and tok.text in (")", "]", "}"):
            return True
        return False

    for i, tok in enumerate(tokens):
        if tok.kind != "OP" or tok.text != "?":
            continue
        p1 = _prev_code_index(tokens, i)
        if p1 is None or not _is_value_end(tokens[p1]):
            continue
        # Search forward at the same bracket depth for a matching `:`
        depth = 0
        for j in range(i + 1, n):
            tj = tokens[j]
            if tj.kind != "OP":
                continue
            if tj.text in ("(", "[", "{", "#["):
                depth += 1
            elif tj.text in (")", "]", "}"):
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and tj.text == ":":
                ternary_q.add(i)
                ternary_colon.add(j)
                break
            elif depth == 0 and tj.text in (";", ","):
                break

    return ternary_q, ternary_colon


def _classify_closures(tokens: Sequence[_FmtTok]) -> Tuple[Set[int], Set[int]]:
    """Identify opening and closing `|` indices of closure parameter lists `|x: i64|`."""
    open_bars: Set[int] = set()
    close_bars: Set[int] = set()
    n = len(tokens)

    def _starts_closure(idx: int) -> bool:
        p1 = _prev_code_index(tokens, idx)
        if p1 is None:
            return True
        prev = tokens[p1]
        if prev.kind == "OP" and prev.text in ("=", ":=", "(", "[", "{", ",", "=>", ";"):
            return True
        if prev.kind == "WORD" and prev.text in ("return", "in", "else"):
            return True
        return False

    i = 0
    while i < n:
        tok = tokens[i]
        if tok.kind == "OP" and tok.text == "|" and _starts_closure(i):
            # Look for matching closing `|` on same line at depth 0
            depth = 0
            for j in range(i + 1, n):
                tj = tokens[j]
                if tj.kind == "OP":
                    if tj.text in ("(", "[", "{"):
                        depth += 1
                    elif tj.text in (")", "]", "}"):
                        if depth == 0:
                            break
                        depth -= 1
                    elif tj.text == ";" and depth == 0:
                        break
                    elif tj.text == "|" and depth == 0:
                        open_bars.add(i)
                        close_bars.add(j)
                        i = j
                        break
        i += 1

    return open_bars, close_bars


def _is_value_or_type_token(tok: _FmtTok) -> bool:
    if tok.kind in ("NUMBER", "STRING", "CHAR"):
        return True
    if tok.kind == "WORD":
        if tok.text in _VALUE_KEYWORDS or tok.text in _TYPE_KEYWORDS:
            return True
        return tok.text not in _UNARY_PRECEDING_WORDS
    if tok.kind == "OP" and tok.text in (")", "]", "}", ">"):
        return True
    return False


def _is_unary_context(prev: Optional[_FmtTok]) -> bool:
    if prev is None:
        return True
    if prev.kind == "OP":
        return prev.text in _UNARY_PRECEDING_OPS
    if prev.kind == "WORD":
        return prev.text in _UNARY_PRECEDING_WORDS
    return False


def _is_type_prefix_context(prev: Optional[_FmtTok]) -> bool:
    if prev is None:
        return True
    if prev.kind == "OP":
        return prev.text in _TYPE_PREFIX_PRECEDING_OPS
    if prev.kind == "WORD":
        return prev.text in _TYPE_PREFIX_PRECEDING_WORDS
    return False


def _format_line_tokens(tokens: Sequence[_FmtTok]) -> str:
    """Format a single logical line's tokens into canonical spacing."""
    if not tokens:
        return ""

    open_angles, close_angles = _classify_generic_angles(tokens)
    ternary_q, ternary_colon = _classify_ternary(tokens)
    closure_open, closure_close = _classify_closures(tokens)

    # Pre-classify roles for ambiguous 1-char ops: `-`, `!`, `?`, `*`, `&`, `|`, `<`, `>`, `:`
    roles: Dict[int, str] = {}

    def _is_label_target_word(idx_word: Optional[int]) -> bool:
        if idx_word is None or tokens[idx_word].kind != "WORD":
            return False
        pp = _prev_code_index(tokens, idx_word)
        return pp is not None and roles.get(pp) == "LABEL_COLON"

    for idx, tok in enumerate(tokens):
        p_idx = _prev_code_index(tokens, idx)
        prev = tokens[p_idx] if p_idx is not None else None
        if tok.kind != "OP":
            continue
        t = tok.text
        if t == "-":
            roles[idx] = "UNARY" if (_is_unary_context(prev) or _is_label_target_word(p_idx)) else "BINARY"
        elif t == "!":
            # `T ! E` result type vs `!cond` unary not
            if prev is not None and _is_value_or_type_token(prev) and not _is_label_target_word(p_idx):
                roles[idx] = "BINARY"
            else:
                roles[idx] = "UNARY"
        elif t == "?":
            if idx in ternary_q:
                roles[idx] = "TERNARY_Q"
            elif _is_type_prefix_context(prev):
                roles[idx] = "UNARY"
            else:
                roles[idx] = "POSTFIX"
        elif t == ":":
            if idx in ternary_colon:
                roles[idx] = "TERNARY_COLON"
            elif prev is not None and prev.kind == "OP" and prev.text == "=>":
                roles[idx] = "LABEL_COLON"
            else:
                roles[idx] = "COLON"
        elif t == "*":
            if _is_type_prefix_context(prev) or _is_unary_context(prev) or _is_label_target_word(p_idx):
                roles[idx] = "UNARY"
            else:
                roles[idx] = "BINARY"
        elif t == "&":
            if _is_type_prefix_context(prev) or _is_unary_context(prev) or _is_label_target_word(p_idx):
                roles[idx] = "UNARY"
            else:
                roles[idx] = "BINARY"
        elif t == "|":
            if idx in closure_open:
                roles[idx] = "CLOSURE_OPEN"
            elif idx in closure_close:
                roles[idx] = "CLOSURE_CLOSE"
            else:
                roles[idx] = "BINARY"
        elif t == "<":
            roles[idx] = "GEN_OPEN" if idx in open_angles else "BINARY"
        elif t == ">":
            roles[idx] = "GEN_CLOSE" if idx in close_angles else "BINARY"
        elif t == ">>" and idx in close_angles:
            roles[idx] = "GEN_CLOSE"
        elif t == "~":
            roles[idx] = "UNARY"
        elif t in ("+", "^"):
            # `par reduce(+)` / `par reduce(^)` operator token inside parens
            if (
                prev is not None
                and prev.kind == "OP"
                and prev.text == "("
                and idx + 1 < len(tokens)
                and tokens[idx + 1].kind == "OP"
                and tokens[idx + 1].text == ")"
            ):
                roles[idx] = "REDUCE_OP"

    out: List[str] = []

    def _needs_space(i_prev: int, i_cur: int) -> bool:
        prev = tokens[i_prev]
        cur = tokens[i_cur]
        r_prev = roles.get(i_prev)
        r_cur = roles.get(i_cur)

        # Comments
        if cur.kind == "LINE_COMMENT":
            return True
        if cur.kind == "BLOCK_COMMENT":
            if prev.kind == "OP" and prev.text in ("(", "[", "#["):
                return False
            return True
        if prev.kind == "BLOCK_COMMENT":
            if cur.kind == "OP" and cur.text in (",", ";", ")", "]", "."):
                return False
            return True

        # Empty braces `{}` or `()` or `[]`
        if prev.kind == "OP" and cur.kind == "OP":
            if (prev.text, cur.text) in (("{", "}"), ("(", ")"), ("[", "]")):
                return False

        # Space after `,` or `;` before `..` (e.g. `[1, 2, ..0]`, `[0; ..]`, `[0..4 = 0xFF, ..0]`)
        if (
            prev.kind == "OP"
            and prev.text in (",", ";")
            and cur.kind == "OP"
            and cur.text == ".."
        ):
            return True

        # Never space around `.`, `::`, `..`, `..=`
        if prev.kind == "OP" and prev.text in _NO_SPACE_AROUND_OPS:
            return False
        if cur.kind == "OP" and cur.text in _NO_SPACE_AROUND_OPS:
            return False

        # Never space after `@` (e.g. `@spatial(morton)`)
        if prev.kind == "OP" and prev.text == "@":
            return False

        # Preserve space between consecutive `?` option prefixes (`? ?i64`),
        # so they never merge into the `??` null-coalescing operator token.
        if prev.kind == "OP" and prev.text == "?" and cur.kind == "OP" and cur.text == "?":
            return True

        # Never space after opening `(`, `[`, `#[`, `<`(generic), unary ops, closure open `|`, or label `:`
        if prev.kind == "OP":
            if prev.text in ("(", "[", "#["):
                return False
            if r_prev in ("UNARY", "GEN_OPEN", "CLOSURE_OPEN", "LABEL_COLON"):
                return False

        # Never space before `,`, `;`, `)`, `]`, generic `>`, postfix `?`, closure close `|`, non-ternary `:`
        if cur.kind == "OP":
            if cur.text in (",", ";", ")", "]"):
                return False
            if r_cur in ("GEN_CLOSE", "POSTFIX", "CLOSURE_CLOSE", "COLON"):
                return False

        # Space after `,`, `;`, non-ternary `:`
        if prev.kind == "OP" and (prev.text in (",", ";") or r_prev == "COLON"):
            return True

        # Space around always-binary operators & classified binary / ternary ops
        if prev.kind == "OP" and (
            prev.text in _ALWAYS_BINARY_SPACE_OPS
            or r_prev in ("BINARY", "TERNARY_Q", "TERNARY_COLON")
        ):
            return True
        if cur.kind == "OP" and (
            cur.text in _ALWAYS_BINARY_SPACE_OPS
            or r_cur in ("BINARY", "TERNARY_Q", "TERNARY_COLON")
        ):
            return True

        # Generic `<`: no space before `<`
        if cur.kind == "OP" and r_cur == "GEN_OPEN":
            return False

        # After generic `>`: no space before `(`, `[`, `,`, `;`, `)`, `]`, `>`
        if prev.kind == "OP" and r_prev == "GEN_CLOSE":
            if cur.kind == "OP" and cur.text in ("(", "["):
                return False
            return True

        # Space after closure closing `|` (e.g. `|x| -> i64` or `|x| {`)
        if prev.kind == "OP" and r_prev == "CLOSURE_CLOSE":
            return True

        # Opening `(`: space after control keywords, no space after identifiers/types/fn/sizeof/parallel/)/]/`>`
        if cur.kind == "OP" and cur.text == "(":
            if prev.kind == "WORD" and prev.text in _SPACE_BEFORE_LPAREN_WORDS:
                return True
            if prev.kind == "OP" and prev.text == "{":
                return True
            return False

        # Opening `[`: no space after identifiers, types, byte strings (`b"GPU"[0]`), `]`, `)`, `>`
        # Exception: `table Name [cap N]` keeps a single space before `[cap ...]`.
        if cur.kind == "OP" and cur.text == "[":
            if prev.kind == "WORD":
                p2 = _prev_code_index(tokens, i_prev)
                if p2 is not None and tokens[p2].kind == "WORD" and tokens[p2].text == "table":
                    return True
                if prev.text not in _SPACE_BEFORE_LPAREN_WORDS:
                    return False
            if prev.kind == "STRING":
                return False
            if prev.kind == "OP" and prev.text in (")", "]"):
                return False
            return True

        # Opening `{`: space before `{` unless preceded by `(`, `[`, `{`
        if cur.kind == "OP" and cur.text == "{":
            if prev.kind == "OP" and prev.text in ("(", "[", "{"):
                return False
            return True

        # Inline `{ ... }`: space after `{` and before `}`
        if prev.kind == "OP" and prev.text == "{":
            return True
        if cur.kind == "OP" and cur.text == "}":
            return True

        # After `}`: space before `else`, words, etc. (already handled `,`, `;`, `)`, `]`, `.`)
        if prev.kind == "OP" and prev.text == "}":
            return True

        # Postfix `?`: space before subsequent words/tokens (e.g. `x? else`)
        if prev.kind == "OP" and r_prev == "POSTFIX":
            return True

        # `||` empty closure `|| -> i64` vs logical OR: `||` is in `_ALWAYS_BINARY_SPACE_OPS`
        # Default between words/numbers/strings/etc.: single space
        return True

    for idx, tok in enumerate(tokens):
        if idx > 0 and _needs_space(idx - 1, idx):
            out.append(" ")
        out.append(tok.text)

    return "".join(out)


# ---------------------------------------------------------------------------
# Public API: `format_source` & `format_files`
# ---------------------------------------------------------------------------


def _apply_line_indent_stack(
    tokens: Sequence[_FmtTok], indent_stack: List[int]
) -> int:
    """Compute this line's indent level and update `indent_stack` for `{`/`(`/ `[` nesting.

    Multiple unclosed openers on the same line (e.g. `Ok(FrameHeader {`) contribute at
    most +1 indent level total (attributed to the innermost unclosed opener), so closing
    `})` restores the exact outer indent without double-indenting the body.
    """
    # Pop leading closing delimiters before computing this line's indent
    idx = 0
    n = len(tokens)
    while idx < n:
        tok = tokens[idx]
        if tok.kind in ("LINE_COMMENT", "BLOCK_COMMENT"):
            idx += 1
            continue
        if tok.kind == "OP" and tok.text in ("}", ")", "]"):
            if indent_stack:
                indent_stack.pop()
            idx += 1
            continue
        break

    line_depth = sum(indent_stack)

    # Track remaining delimiters on this line, cancelling same-line open/close pairs
    line_openers = 0
    while idx < n:
        tok = tokens[idx]
        if tok.kind == "OP":
            if tok.text in ("{", "(", "[", "#["):
                line_openers += 1
            elif tok.text in ("}", ")", "]"):
                if line_openers > 0:
                    line_openers -= 1
                elif indent_stack:
                    indent_stack.pop()
        idx += 1

    if line_openers > 0:
        # Earlier unclosed openers on this line add 0; the innermost adds 1.
        for _ in range(line_openers - 1):
            indent_stack.append(0)
        indent_stack.append(1)

    return line_depth


_VIEW_CLAUSE_WORDS = frozenset(
    {
        "from",
        "join",
        "fixpoint",
        "where",
        "group_by",
        "on",
        "via",
        "select",
        "map",
        "sum",
        "count",
        "min",
        "max",
    }
)
_PHASE_CLAUSE_WORDS = frozenset({"reads", "writes", "transitions", "on"})


def format_source(src: str, filename: str = "<input>") -> str:
    """Format ZC source code canonically while preserving all comments and literals."""
    _ = filename
    if not src or not src.strip():
        return ""

    normalized = src.replace("\r\n", "\n").replace("\r", "\n")
    raw_lines = _tokenize_source(normalized)

    formatted_lines: List[str] = []
    indent_stack: List[int] = []
    blank_run = 0
    in_view_body = False
    in_phase_header = False

    for tokens in raw_lines:
        if not tokens:
            in_view_body = False
            if formatted_lines:
                blank_run += 1
                if blank_run == 1:
                    formatted_lines.append("")
            continue

        blank_run = 0
        line_depth = _apply_line_indent_stack(tokens, indent_stack)
        code = [t for t in tokens if t.kind not in ("LINE_COMMENT", "BLOCK_COMMENT")]
        extra_indent = 0
        if line_depth == 0 and code:
            if in_view_body:
                if code[0].kind == "WORD" and code[0].text in _VIEW_CLAUSE_WORDS:
                    extra_indent = 1
                else:
                    in_view_body = False
            if in_phase_header:
                if code[0].kind == "OP" and code[0].text == "{":
                    in_phase_header = False
                elif code[0].kind == "WORD" and code[0].text in _PHASE_CLAUSE_WORDS:
                    extra_indent = 1
                    if any(t.kind == "OP" and t.text == "{" for t in code):
                        in_phase_header = False
                elif code[0].kind == "OP" and code[0].text == ")":
                    extra_indent = 1
                else:
                    in_phase_header = False

            head_idx = 1 if (len(code) >= 2 and code[0].kind == "WORD" and code[0].text == "pub") else 0
            if (
                len(code) >= head_idx + 4
                and code[head_idx].kind == "WORD"
                and code[head_idx].text == "incremental"
                and code[head_idx + 1].kind == "WORD"
                and code[head_idx + 1].text == "view"
            ):
                in_view_body = True
            elif (
                len(code) >= head_idx + 2
                and code[head_idx].kind == "WORD"
                and code[head_idx].text == "phase"
            ):
                if not any(t.kind == "OP" and t.text == "{" for t in code):
                    in_phase_header = True

        indent = "    " * (line_depth + extra_indent)

        # Special care for lines containing a multi-line block comment
        if len(tokens) == 1 and tokens[0].kind == "BLOCK_COMMENT" and "\n" in tokens[0].text:
            bc_lines = tokens[0].text.split("\n")
            formatted_lines.append((indent + bc_lines[0].lstrip()).rstrip())
            for sub in bc_lines[1:]:
                formatted_lines.append(sub.rstrip())
        else:
            body = _format_line_tokens(tokens)
            if "\n" in body:
                sub_lines = body.split("\n")
                formatted_lines.append((indent + sub_lines[0]).rstrip())
                for sub in sub_lines[1:]:
                    formatted_lines.append(sub.rstrip())
            else:
                formatted_lines.append((indent + body).rstrip())

    # Strip trailing blank lines
    while formatted_lines and formatted_lines[-1] == "":
        formatted_lines.pop()

    if not formatted_lines:
        return ""

    return "\n".join(formatted_lines) + "\n"


def format_files(
    paths: Sequence[Union[str, Path]],
    check: bool = False,
    stdout: bool = False,
) -> int:
    """Format one or more `.zc` files (or directories recursively) in-place, check formatting (`--check`), or emit to stdout (`--stdout`).

    Returns:
      - `0` if all files are formatted (or successfully rewritten / written to stdout).
      - `1` if `check=True` and at least one file differs from canonical format,
        or if an I/O error occurs.
    """
    target_files: List[Path] = []
    for raw_path in paths:
        p = Path(raw_path)
        if p.is_dir():
            target_files.extend(sorted(c for c in p.rglob("*.zc") if c.is_file()))
        else:
            target_files.append(p)

    rc = 0
    for p in target_files:
        try:
            original = p.read_text(encoding="utf-8")
        except OSError as exc:
            print(f"zc fmt: cannot read `{p}`: {exc}", file=sys.stderr)
            rc = 1
            continue

        formatted = format_source(original, filename=str(p))
        if stdout:
            sys.stdout.write(formatted)
            if check and formatted != original:
                rc = 1
        elif formatted != original:
            if check:
                print(f"zc fmt: `{p}` is not formatted", file=sys.stderr)
                rc = 1
            else:
                try:
                    p.write_text(formatted, encoding="utf-8")
                except OSError as exc:
                    print(f"zc fmt: cannot write `{p}`: {exc}", file=sys.stderr)
                    rc = 1
    return rc


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="zc fmt",
        description="Canonical comment-preserving ZC source formatter",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Check whether files are canonically formatted without modifying them",
    )
    parser.add_argument(
        "--stdout",
        action="store_true",
        help="Print formatted source to stdout without modifying files in-place",
    )
    parser.add_argument("files", nargs="+", help="ZC source files or directories to format")
    args = parser.parse_args(list(argv) if argv is not None else None)
    return format_files(args.files, check=args.check, stdout=args.stdout)


if __name__ == "__main__":
    raise SystemExit(main())
