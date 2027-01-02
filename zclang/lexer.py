"""Lexer / tokenizer for ZcLang (`docs/syntax.md`)."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import re
from typing import Dict, List, Optional

from zclang.errors import SourceSpan, ZcError


class TokenKind(str, Enum):
    """All lexical token kinds in ZcLang."""

    # Literals & identifiers
    IDENT = "IDENT"
    INT_LIT = "INT_LIT"
    FLOAT_LIT = "FLOAT_LIT"
    STR_LIT = "STR_LIT"
    CSTR_LIT = "CSTR_LIT"
    CHAR_LIT = "CHAR_LIT"
    BYTES_LIT = "BYTES_LIT"

    # Reserved keywords (`docs/syntax.md`)
    KW_ENUM = "enum"
    KW_STRUCT = "struct"
    KW_FN = "fn"
    KW_PUB = "pub"
    KW_EXTERN = "extern"
    KW_IMPORT = "import"
    KW_LET = "let"
    KW_MUT = "mut"
    KW_OWN = "own"
    KW_ERASED = "erased"
    KW_SHARED = "shared"
    KW_IF = "if"
    KW_ELSE = "else"
    KW_WHILE = "while"
    KW_FOR = "for"
    KW_IN = "in"
    KW_MATCH = "match"
    KW_RETURN = "return"
    KW_BREAK = "break"
    KW_CONTINUE = "continue"
    KW_IMPL = "impl"
    KW_CONST = "const"
    KW_PARALLEL = "parallel"
    KW_REGION = "region"
    KW_VARARRAY = "vararray"
    KW_CHAN = "chan"
    KW_TRUE = "true"
    KW_FALSE = "false"
    KW_AS = "as"
    KW_I32 = "i32"
    KW_I64 = "i64"
    KW_U64 = "u64"
    KW_BOOL = "bool"
    KW_UNIT = "unit"
    KW_PTR = "ptr"
    KW_VOID = "void"
    KW_CSTR = "cstr"
    KW_OPTION = "Option"
    KW_RESULT = "Result"
    KW_AND = "and"
    KW_OR = "or"
    KW_NOT = "not"
    KW_SWITCH = "switch"
    KW_STOP = "stop"
    KW_NEXT = "next"
    KW_COLD = "cold"
    KW_HOT = "hot"
    KW_PACKED = "packed"
    KW_PIPE = "pipe"
    KW_NONE = "none"
    KW_RAW = "raw"
    KW_COMPTIME = "comptime"
    KW_CIMPORT = "cimport"
    KW_CSOURCE = "csource"
    KW_LINK = "link"
    KW_CONTRACT = "contract"
    KW_FLAGS = "flags"
    KW_UNINIT = "uninit"

    # Multi-character operators / delimiters
    HASH_LBRACKET = "#["
    COLON_COLON = "::"
    COLON_EQ = ":="
    FAT_ARROW = "=>"
    ARROW = "->"
    DOT_DOT_EQ = "..="
    ELLIPSIS = "..."
    DOT_DOT = ".."
    EQ_EQ = "=="
    BANG_EQ = "!="
    LT_EQ = "<="
    GT_EQ = ">="
    AMP_AMP = "&&"
    PIPE_PIPE = "||"
    PIPE_GT = "|>"
    QUESTION_QUESTION = "??"
    PLUS_PERCENT = "+%"
    MINUS_PERCENT = "-%"
    STAR_PERCENT = "*%"
    PLUS_PIPE = "+|"
    MINUS_PIPE = "-|"
    SHL_EQ = "<<="
    SHR_EQ = ">>="
    SHL = "<<"
    SHR = ">>"
    PLUS_EQ = "+="
    MINUS_EQ = "-="
    STAR_EQ = "*="
    SLASH_EQ = "/="
    PERCENT_EQ = "%="
    AMP_EQ = "&="
    PIPE_EQ = "|="
    CARET_EQ = "^="

    # Single-character operators / delimiters
    AT = "@"
    PLUS = "+"
    MINUS = "-"
    STAR = "*"
    SLASH = "/"
    PERCENT = "%"
    AMP = "&"
    PIPE = "|"
    CARET = "^"
    TILDE = "~"
    BANG = "!"
    QUESTION = "?"
    EQ = "="
    LT = "<"
    GT = ">"
    LPAREN = "("
    RPAREN = ")"
    LBRACE = "{"
    RBRACE = "}"
    LBRACKET = "["
    RBRACKET = "]"
    COMMA = ","
    COLON = ":"
    SEMI = ";"
    DOT = "."

    EOF = "EOF"


KEYWORDS: Dict[str, TokenKind] = {
    "enum": TokenKind.KW_ENUM,
    "struct": TokenKind.KW_STRUCT,
    "fn": TokenKind.KW_FN,
    "pub": TokenKind.KW_PUB,
    "extern": TokenKind.KW_EXTERN,
    "import": TokenKind.KW_IMPORT,
    "let": TokenKind.KW_LET,
    "mut": TokenKind.KW_MUT,
    "own": TokenKind.KW_OWN,
    "erased": TokenKind.KW_ERASED,
    "shared": TokenKind.KW_SHARED,
    "if": TokenKind.KW_IF,
    "else": TokenKind.KW_ELSE,
    "while": TokenKind.KW_WHILE,
    "for": TokenKind.KW_FOR,
    "in": TokenKind.KW_IN,
    "match": TokenKind.KW_MATCH,
    "return": TokenKind.KW_RETURN,
    "break": TokenKind.KW_BREAK,
    "continue": TokenKind.KW_CONTINUE,
    "impl": TokenKind.KW_IMPL,
    "const": TokenKind.KW_CONST,
    "parallel": TokenKind.KW_PARALLEL,
    "region": TokenKind.KW_REGION,
    "vararray": TokenKind.KW_VARARRAY,
    "chan": TokenKind.KW_CHAN,
    "true": TokenKind.KW_TRUE,
    "false": TokenKind.KW_FALSE,
    "as": TokenKind.KW_AS,
    "i32": TokenKind.KW_I32,
    "i64": TokenKind.KW_I64,
    "u64": TokenKind.KW_U64,
    "bool": TokenKind.KW_BOOL,
    "unit": TokenKind.KW_UNIT,
    "ptr": TokenKind.KW_PTR,
    "void": TokenKind.KW_VOID,
    "cstr": TokenKind.KW_CSTR,
    "Option": TokenKind.KW_OPTION,
    "Result": TokenKind.KW_RESULT,
    "and": TokenKind.KW_AND,
    "or": TokenKind.KW_OR,
    "not": TokenKind.KW_NOT,
    "switch": TokenKind.KW_SWITCH,
    "stop": TokenKind.KW_STOP,
    "next": TokenKind.KW_NEXT,
    "cold": TokenKind.KW_COLD,
    "hot": TokenKind.KW_HOT,
    "packed": TokenKind.KW_PACKED,
    "pipe": TokenKind.KW_PIPE,
    "none": TokenKind.KW_NONE,
    "raw": TokenKind.KW_RAW,
    "comptime": TokenKind.KW_COMPTIME,
    "cimport": TokenKind.KW_CIMPORT,
    "csource": TokenKind.KW_CSOURCE,
    "link": TokenKind.KW_LINK,
    "contract": TokenKind.KW_CONTRACT,
    "flags": TokenKind.KW_FLAGS,
    "uninit": TokenKind.KW_UNINIT,
}


def _is_valid_int_suffix(suffix: str) -> bool:
    if len(suffix) < 2 or len(suffix) > 3:
        return False
    if suffix[0] not in ("u", "i"):
        return False
    rest = suffix[1:]
    if not rest.isdigit() or rest[0] == "0":
        return False
    w = int(rest)
    return 1 <= w <= 64


_VALID_INT_SUFFIXES = frozenset(
    {f"u{w}" for w in range(1, 65)} | {f"i{w}" for w in range(1, 65)}
)
_VALID_FLOAT_SUFFIXES = frozenset({"f32", "f64"})
_ASCII_WHITESPACE = frozenset(" \t\r\n\x0b\x0c")
# One match per run, instead of one method call per character.
_IDENT_TAIL_RE = re.compile(r"[A-Za-z0-9_]*")
_BLANK_RE = re.compile(r"(?:[ \t\r\n\x0b\x0c]+|//[^\n]*)*")
_HEX_DIGITS = frozenset("0123456789abcdefABCDEF")
_OCT_DIGITS = frozenset("01234567")

_THREE_CHAR_TOKENS: Dict[str, TokenKind] = {
    "<<=": TokenKind.SHL_EQ,
    ">>=": TokenKind.SHR_EQ,
    "..=": TokenKind.DOT_DOT_EQ,
    "...": TokenKind.ELLIPSIS,
}

_TWO_CHAR_TOKENS: Dict[str, TokenKind] = {
    "#[": TokenKind.HASH_LBRACKET,
    "::": TokenKind.COLON_COLON,
    ":=": TokenKind.COLON_EQ,
    "=>": TokenKind.FAT_ARROW,
    "->": TokenKind.ARROW,
    "..": TokenKind.DOT_DOT,
    "==": TokenKind.EQ_EQ,
    "!=": TokenKind.BANG_EQ,
    "<=": TokenKind.LT_EQ,
    ">=": TokenKind.GT_EQ,
    "&&": TokenKind.AMP_AMP,
    "||": TokenKind.PIPE_PIPE,
    "|>": TokenKind.PIPE_GT,
    "??": TokenKind.QUESTION_QUESTION,
    "+%": TokenKind.PLUS_PERCENT,
    "-%": TokenKind.MINUS_PERCENT,
    "*%": TokenKind.STAR_PERCENT,
    "+|": TokenKind.PLUS_PIPE,
    "-|": TokenKind.MINUS_PIPE,
    "<<": TokenKind.SHL,
    ">>": TokenKind.SHR,
    "+=": TokenKind.PLUS_EQ,
    "-=": TokenKind.MINUS_EQ,
    "*=": TokenKind.STAR_EQ,
    "/=": TokenKind.SLASH_EQ,
    "%=": TokenKind.PERCENT_EQ,
    "&=": TokenKind.AMP_EQ,
    "|=": TokenKind.PIPE_EQ,
    "^=": TokenKind.CARET_EQ,
}

_ONE_CHAR_TOKENS: Dict[str, TokenKind] = {
    "@": TokenKind.AT,
    "+": TokenKind.PLUS,
    "-": TokenKind.MINUS,
    "*": TokenKind.STAR,
    "/": TokenKind.SLASH,
    "%": TokenKind.PERCENT,
    "&": TokenKind.AMP,
    "|": TokenKind.PIPE,
    "^": TokenKind.CARET,
    "~": TokenKind.TILDE,
    "!": TokenKind.BANG,
    "?": TokenKind.QUESTION,
    "=": TokenKind.EQ,
    "<": TokenKind.LT,
    ">": TokenKind.GT,
    "(": TokenKind.LPAREN,
    ")": TokenKind.RPAREN,
    "{": TokenKind.LBRACE,
    "}": TokenKind.RBRACE,
    "[": TokenKind.LBRACKET,
    "]": TokenKind.RBRACKET,
    ",": TokenKind.COMMA,
    ":": TokenKind.COLON,
    ";": TokenKind.SEMI,
    ".": TokenKind.DOT,
}


@dataclass(frozen=True)
class Token:
    """Single lexical token with exact source span."""

    kind: TokenKind
    lexeme: str
    span: SourceSpan
    int_value: Optional[int] = None
    int_suffix: Optional[str] = None
    float_text: Optional[str] = None
    float_suffix: Optional[str] = None
    str_value: Optional[str] = None
    bytes_value: Optional[bytes] = None


def _is_ident_start(ch: str) -> bool:
    return ("a" <= ch <= "z") or ("A" <= ch <= "Z") or ch == "_"


def _is_ident_cont(ch: str) -> bool:
    return _is_ident_start(ch) or ("0" <= ch <= "9")


def _is_digit(ch: str) -> bool:
    return "0" <= ch <= "9"


class Lexer:
    """Stateful single-pass lexer for ZcLang."""

    def __init__(self, source: str, filename: str = "<input>") -> None:
        self.source = source
        self.filename = filename
        self.n = len(source)
        self.pos = 0
        self.line = 1
        self.col = 1

    def _peek(self, offset: int = 0) -> str:
        idx = self.pos + offset
        if idx >= self.n:
            return ""
        return self.source[idx]

    def _advance(self) -> str:
        ch = self.source[self.pos]
        self.pos += 1
        if ch == "\n":
            self.line += 1
            self.col = 1
        else:
            self.col += 1
        return ch

    def _make_span(
        self,
        start_line: int,
        start_col: int,
        start_offset: int,
    ) -> SourceSpan:
        return SourceSpan(
            file=self.filename,
            start_line=start_line,
            start_col=start_col,
            end_line=self.line,
            end_col=self.col,
            start_offset=start_offset,
            end_offset=self.pos,
        )

    def _skip_whitespace_and_comments(self) -> None:
        source = self.source
        while True:
            start = self.pos
            end = _BLANK_RE.match(source, start).end()
            if end != start:
                newlines = source.count("\n", start, end)
                if newlines:
                    self.line += newlines
                    self.col = end - source.rindex("\n", start, end)
                else:
                    self.col += end - start
                self.pos = end
            if not source.startswith("/*", end):
                break
            self._skip_block_comment()

    def _skip_block_comment(self) -> None:
        start_line, start_col, start_off = self.line, self.col, self.pos
        self._advance()  # '/'
        self._advance()  # '*'
        depth = 1
        while self.pos < self.n and depth > 0:
            ch = self._peek()
            if ch == "/" and self._peek(1) == "*":
                self._advance()
                self._advance()
                depth += 1
            elif ch == "*" and self._peek(1) == "/":
                self._advance()
                self._advance()
                depth -= 1
            else:
                self._advance()
        if depth > 0:
            span = SourceSpan(
                file=self.filename,
                start_line=start_line,
                start_col=start_col,
                end_line=start_line,
                end_col=start_col + 2,
                start_offset=start_off,
                end_offset=min(self.n, start_off + 2),
            )
            raise ZcError.single(
                code="E1002",
                message="unterminated block comment",
                span=span,
                hint="add a matching `*/` to close the block comment",
            )

    def _lex_ident_or_keyword(self) -> Token:
        start_line, start_col, start_off = self.line, self.col, self.pos
        end = _IDENT_TAIL_RE.match(self.source, start_off).end()
        self.col += end - start_off
        self.pos = end
        lexeme = self.source[start_off:self.pos]
        span = self._make_span(start_line, start_col, start_off)
        kind = KEYWORDS.get(lexeme, TokenKind.IDENT)
        return Token(kind=kind, lexeme=lexeme, span=span)

    def _lex_int(self) -> Token:
        start_line, start_col, start_off = self.line, self.col, self.pos
        is_hex = self._peek() == "0" and self._peek(1) in ("x", "X")
        is_bin = self._peek() == "0" and self._peek(1) in ("b", "B")
        is_oct = self._peek() == "0" and self._peek(1) in ("o", "O")
        if is_hex:
            self._advance()  # '0'
            self._advance()  # 'x'
            digits: List[str] = []
            while self.pos < self.n:
                ch = self._peek()
                if ch in _HEX_DIGITS:
                    digits.append(ch)
                    self._advance()
                elif ch == "_":
                    self._advance()
                else:
                    break
            if not digits:
                span = self._make_span(start_line, start_col, start_off)
                raise ZcError.single(
                    code="E1003",
                    message="hexadecimal integer literal requires at least one hex digit after `0x`",
                    span=span,
                )
            value = int("".join(digits), 16)
            is_float = False
            float_parts: List[str] = []
        elif is_bin:
            self._advance()  # '0'
            self._advance()  # 'b'
            digits = []
            while self.pos < self.n:
                ch = self._peek()
                if ch in ("0", "1"):
                    digits.append(ch)
                    self._advance()
                elif ch == "_":
                    self._advance()
                else:
                    break
            if not digits:
                span = self._make_span(start_line, start_col, start_off)
                raise ZcError.single(
                    code="E1003",
                    message="binary integer literal requires at least one bit after `0b`",
                    span=span,
                )
            value = int("".join(digits), 2)
            is_float = False
            float_parts = []
        elif is_oct:
            self._advance()  # '0'
            self._advance()  # 'o'
            digits = []
            while self.pos < self.n:
                ch = self._peek()
                if ch in _OCT_DIGITS:
                    digits.append(ch)
                    self._advance()
                elif ch == "_":
                    self._advance()
                elif _is_digit(ch):
                    self._advance()
                    span = self._make_span(start_line, start_col, start_off)
                    raise ZcError.single(
                        code="E1003",
                        message=f"invalid digit `{ch}` in octal integer literal",
                        span=span,
                        hint="octal literals may only contain digits `0`..`7`",
                    )
                else:
                    break
            if not digits:
                span = self._make_span(start_line, start_col, start_off)
                raise ZcError.single(
                    code="E1003",
                    message="octal integer literal requires at least one digit after `0o`",
                    span=span,
                )
            value = int("".join(digits), 8)
            is_float = False
            float_parts = []
        else:
            digits = []
            while self.pos < self.n:
                ch = self._peek()
                if _is_digit(ch):
                    digits.append(ch)
                    self._advance()
                elif ch == "_":
                    self._advance()
                else:
                    break
            is_float = False
            float_parts = ["".join(digits)]
            if self._peek() == "." and _is_digit(self._peek(1)):
                is_float = True
                self._advance()  # '.'
                frac_digits: List[str] = []
                while self.pos < self.n:
                    ch = self._peek()
                    if _is_digit(ch):
                        frac_digits.append(ch)
                        self._advance()
                    elif ch == "_":
                        self._advance()
                    else:
                        break
                float_parts.append(".")
                float_parts.append("".join(frac_digits))
            if self._peek() in ("e", "E"):
                is_float = True
                float_parts.append(self._advance())
                if self._peek() in ("+", "-"):
                    float_parts.append(self._advance())
                exp_digits: List[str] = []
                while self.pos < self.n:
                    ch = self._peek()
                    if _is_digit(ch):
                        exp_digits.append(ch)
                        self._advance()
                    elif ch == "_":
                        self._advance()
                    else:
                        break
                if not exp_digits:
                    span = self._make_span(start_line, start_col, start_off)
                    raise ZcError.single(
                        code="E1003",
                        message="floating-point exponent requires at least one digit",
                        span=span,
                    )
                float_parts.append("".join(exp_digits))
            if not is_float and len(digits) > 1 and digits[0] == "0":
                raw = self.source[start_off:self.pos]
                span = self._make_span(start_line, start_col, start_off)
                rest = raw[1:].lstrip("_")
                hint = (
                    f"use `0o{rest}` for octal or remove the leading zero for decimal"
                    if rest and all(c in _OCT_DIGITS or c == "_" for c in rest)
                    else "remove the leading zero for decimal, or use `0o...` for octal"
                )
                raise ZcError.single(
                    code="E1003",
                    message=f"leading-zero integer literal `{raw}` is forbidden to prevent C octal confusion",
                    span=span,
                    hint=hint,
                )
            value = 0 if is_float else int("".join(digits), 10)

        suffix: Optional[str] = None
        if self.pos < self.n and _is_ident_start(self._peek()):
            suf_off = self.pos
            while self.pos < self.n and _is_ident_cont(self._peek()):
                self._advance()
            suffix = self.source[suf_off:self.pos]
            if is_float:
                if suffix not in _VALID_FLOAT_SUFFIXES:
                    span = self._make_span(start_line, start_col, start_off)
                    raise ZcError.single(
                        code="E1003",
                        message=f"invalid floating-point literal suffix `{suffix}`",
                        span=span,
                        hint="valid float suffixes are `f32` and `f64`",
                    )
            elif suffix in _VALID_FLOAT_SUFFIXES and not is_hex and not is_bin and not is_oct:
                is_float = True
                float_parts = [f"{value}.0"]
            elif not _is_valid_int_suffix(suffix):
                span = self._make_span(start_line, start_col, start_off)
                raise ZcError.single(
                    code="E1003",
                    message=f"invalid integer literal suffix `{suffix}`",
                    span=span,
                    hint="valid integer suffixes are `u1`..`u64` and `i1`..`i64`",
                )

        lexeme = self.source[start_off:self.pos]
        span = self._make_span(start_line, start_col, start_off)
        if is_float:
            return Token(
                kind=TokenKind.FLOAT_LIT,
                lexeme=lexeme,
                span=span,
                float_text="".join(float_parts),
                float_suffix=suffix,
            )
        return Token(
            kind=TokenKind.INT_LIT,
            lexeme=lexeme,
            span=span,
            int_value=value,
            int_suffix=suffix,
        )

    def _lex_string(self, *, is_cstr: bool = False) -> Token:
        start_line, start_col, start_off = self.line, self.col, self.pos
        if is_cstr:
            self._advance()  # 'c'
        self._advance()  # opening '"'
        chars: List[str] = []
        raw_bytes = bytearray()
        while self.pos < self.n:
            ch = self._peek()
            if ch == '"':
                self._advance()
                lexeme = self.source[start_off:self.pos]
                span = self._make_span(start_line, start_col, start_off)
                return Token(
                    kind=TokenKind.CSTR_LIT if is_cstr else TokenKind.STR_LIT,
                    lexeme=lexeme,
                    span=span,
                    str_value="".join(chars),
                    bytes_value=bytes(raw_bytes),
                )
            if ch == "\n" or ch == "\r":
                span = self._make_span(start_line, start_col, start_off)
                raise ZcError.single(
                    code="E1004",
                    message="unterminated string literal",
                    span=span,
                    hint="close the string literal with `\"` before the end of the line",
                )
            if ch == "\\":
                esc_line, esc_col, esc_off = self.line, self.col, self.pos
                self._advance()  # '\'
                if self.pos >= self.n:
                    span = self._make_span(start_line, start_col, start_off)
                    raise ZcError.single(
                        code="E1004",
                        message="unterminated string literal",
                        span=span,
                    )
                esc = self._advance()
                if esc == "n":
                    chars.append("\n")
                    raw_bytes.append(0x0A)
                elif esc == "r":
                    chars.append("\r")
                    raw_bytes.append(0x0D)
                elif esc == "t":
                    chars.append("\t")
                    raw_bytes.append(0x09)
                elif esc == "\\":
                    chars.append("\\")
                    raw_bytes.append(0x5C)
                elif esc == '"':
                    chars.append('"')
                    raw_bytes.append(0x22)
                elif esc == "0":
                    chars.append("\0")
                    raw_bytes.append(0x00)
                elif esc == "x":
                    h1 = self._peek(0)
                    h2 = self._peek(1)
                    if h1 not in _HEX_DIGITS or h2 not in _HEX_DIGITS:
                        span = self._make_span(esc_line, esc_col, esc_off)
                        raise ZcError.single(
                            code="E1004",
                            message="invalid `\\x` hex escape in string literal",
                            span=span,
                            hint="expected two hexadecimal digits after `\\x`",
                        )
                    self._advance()
                    self._advance()
                    bval = int(h1 + h2, 16)
                    chars.append(chr(bval))
                    raw_bytes.append(bval)
                else:
                    span = self._make_span(esc_line, esc_col, esc_off)
                    raise ZcError.single(
                        code="E1004",
                        message=f"invalid escape sequence `\\{esc}` in string literal",
                        span=span,
                    )
            else:
                c_ch = self._advance()
                chars.append(c_ch)
                raw_bytes.extend(c_ch.encode("utf-8"))

        span = self._make_span(start_line, start_col, start_off)
        raise ZcError.single(
            code="E1004",
            message="unterminated string literal",
            span=span,
            hint="add a closing `\"`",
        )

    def _lex_raw_string(self) -> Token:
        start_line, start_col, start_off = self.line, self.col, self.pos
        self._advance()  # 'r'
        self._advance()  # opening '"'
        start_body = self.pos
        while self.pos < self.n:
            ch = self._peek()
            if ch == '"':
                body = self.source[start_body : self.pos]
                self._advance()
                lexeme = self.source[start_off : self.pos]
                span = self._make_span(start_line, start_col, start_off)
                return Token(
                    kind=TokenKind.BYTES_LIT,
                    lexeme=lexeme,
                    span=span,
                    bytes_value=body.encode("utf-8"),
                )
            self._advance()
        span = self._make_span(start_line, start_col, start_off)
        raise ZcError.single(
            code="E1004",
            message="unterminated raw string literal",
            span=span,
            hint='close the raw string literal with `"`',
        )

    def _lex_bytes_string(self) -> Token:
        start_line, start_col, start_off = self.line, self.col, self.pos
        self._advance()  # 'b'
        self._advance()  # opening '"'
        data = bytearray()
        while self.pos < self.n:
            ch = self._peek()
            if ch == '"':
                self._advance()
                lexeme = self.source[start_off:self.pos]
                span = self._make_span(start_line, start_col, start_off)
                return Token(
                    kind=TokenKind.BYTES_LIT,
                    lexeme=lexeme,
                    span=span,
                    bytes_value=bytes(data),
                )
            if ch == "\n" or ch == "\r":
                span = self._make_span(start_line, start_col, start_off)
                raise ZcError.single(
                    code="E1004",
                    message="unterminated byte string literal",
                    span=span,
                    hint='close the byte string literal with `"` before the end of the line',
                )
            if ch == "\\":
                esc_line, esc_col, esc_off = self.line, self.col, self.pos
                self._advance()  # '\'
                if self.pos >= self.n:
                    span = self._make_span(start_line, start_col, start_off)
                    raise ZcError.single(
                        code="E1004",
                        message="unterminated byte string literal",
                        span=span,
                    )
                esc = self._advance()
                if esc == "n":
                    data.append(0x0A)
                elif esc == "r":
                    data.append(0x0D)
                elif esc == "t":
                    data.append(0x09)
                elif esc == "\\":
                    data.append(0x5C)
                elif esc == '"':
                    data.append(0x22)
                elif esc == "'":
                    data.append(0x27)
                elif esc == "0":
                    data.append(0x00)
                elif esc == "x":
                    h1 = self._peek(0)
                    h2 = self._peek(1)
                    if h1 not in _HEX_DIGITS or h2 not in _HEX_DIGITS:
                        span = self._make_span(esc_line, esc_col, esc_off)
                        raise ZcError.single(
                            code="E1004",
                            message="invalid `\\x` hex escape in byte string literal",
                            span=span,
                            hint="expected two hexadecimal digits after `\\x`",
                        )
                    self._advance()
                    self._advance()
                    data.append(int(h1 + h2, 16))
                else:
                    span = self._make_span(esc_line, esc_col, esc_off)
                    raise ZcError.single(
                        code="E1004",
                        message=f"invalid escape sequence `\\{esc}` in byte string literal",
                        span=span,
                    )
            else:
                raw_ch = self._advance()
                data.extend(raw_ch.encode("utf-8"))

        span = self._make_span(start_line, start_col, start_off)
        raise ZcError.single(
            code="E1004",
            message="unterminated byte string literal",
            span=span,
            hint='add a closing `"`',
        )

    def _lex_char(self, has_byte_prefix: bool = False) -> Token:
        start_line, start_col, start_off = self.line, self.col, self.pos
        if has_byte_prefix:
            self._advance()  # 'b'
        self._advance()  # opening "'"
        if self.pos >= self.n or self._peek() in ("\n", "\r"):
            span = self._make_span(start_line, start_col, start_off)
            raise ZcError.single(
                code="E1001",
                message="unterminated character literal",
                span=span,
                hint="close the character literal with `'`",
            )
        if self._peek() == "'":
            self._advance()  # consume closing "'" for accurate span
            span = self._make_span(start_line, start_col, start_off)
            raise ZcError.single(
                code="E1001",
                message="empty character literal `''` is not allowed",
                span=span,
                hint="character literals must contain exactly one ASCII byte or escape sequence (e.g. `'A'`, `'\\n'`, `'\\x41'`)",
            )
        ch = self._advance()
        if ch == "\\":
            if self.pos >= self.n or self._peek() in ("\n", "\r"):
                span = self._make_span(start_line, start_col, start_off)
                raise ZcError.single(
                    code="E1001",
                    message="unterminated character literal",
                    span=span,
                )
            esc = self._advance()
            if esc == "n":
                val = ord("\n")
            elif esc == "r":
                val = ord("\r")
            elif esc == "t":
                val = ord("\t")
            elif esc == "\\":
                val = ord("\\")
            elif esc == "'":
                val = ord("'")
            elif esc == '"':
                val = ord('"')
            elif esc == "0":
                val = 0
            elif esc == "x":
                h1 = self._peek(0)
                h2 = self._peek(1)
                if h1 not in _HEX_DIGITS or h2 not in _HEX_DIGITS:
                    span = self._make_span(start_line, start_col, start_off)
                    raise ZcError.single(
                        code="E1001",
                        message="invalid `\\x` hex escape in character literal",
                        span=span,
                        hint="expected two hexadecimal digits after `\\x` (e.g. `'\\x41'`)",
                    )
                self._advance()
                self._advance()
                val = int(h1 + h2, 16)
            else:
                span = self._make_span(start_line, start_col, start_off)
                raise ZcError.single(
                    code="E1001",
                    message=f"invalid escape sequence `\\{esc}` in character literal",
                    span=span,
                    hint="valid escapes are `\\n`, `\\r`, `\\t`, `\\0`, `\\\\`, `\\'`, `\\\"`, and `\\xNN`",
                )
        else:
            val = ord(ch)
            if val > 127:
                span = self._make_span(start_line, start_col, start_off)
                raise ZcError.single(
                    code="E1001",
                    message=f"non-ASCII character {ch!r} in byte/character literal (code point U+{val:04X} > 0x7F)",
                    span=span,
                    hint="character literals represent a single ASCII byte (`u8`); use a `\\xNN` hex escape for raw bytes 0x80..0xFF",
                )
        if self.pos >= self.n or self._peek() in ("\n", "\r"):
            span = self._make_span(start_line, start_col, start_off)
            raise ZcError.single(
                code="E1001",
                message="unterminated character literal (expected closing `'`)",
                span=span,
            )
        if self._peek() != "'":
            while self.pos < self.n and self._peek() not in ("'", "\n", "\r"):
                self._advance()
            if self.pos < self.n and self._peek() == "'":
                self._advance()
            span = self._make_span(start_line, start_col, start_off)
            raise ZcError.single(
                code="E1001",
                message="multi-character literal is not allowed; character literals must contain exactly one byte",
                span=span,
                hint='use a byte string literal `b"..."` for multiple bytes',
            )
        self._advance()  # closing "'"
        lexeme = self.source[start_off:self.pos]
        span = self._make_span(start_line, start_col, start_off)
        return Token(
            kind=TokenKind.CHAR_LIT,
            lexeme=lexeme,
            span=span,
            int_value=val,
            int_suffix="u8",
        )

    def tokenize(self) -> List[Token]:
        """Tokenize the entire source string into a list of Tokens ending with EOF."""
        tokens: List[Token] = []
        while True:
            self._skip_whitespace_and_comments()
            if self.pos >= self.n:
                eof_span = SourceSpan(
                    file=self.filename,
                    start_line=self.line,
                    start_col=self.col,
                    end_line=self.line,
                    end_col=self.col,
                    start_offset=self.pos,
                    end_offset=self.pos,
                )
                tokens.append(Token(kind=TokenKind.EOF, lexeme="", span=eof_span))
                return tokens

            ch = self._peek()
            if ch == "c" and self._peek(1) == '"':
                tokens.append(self._lex_string(is_cstr=True))
                continue
            if ch == "b" and self._peek(1) == '"':
                tokens.append(self._lex_bytes_string())
                continue
            if ch == "r" and self._peek(1) == '"':
                tokens.append(self._lex_raw_string())
                continue
            if ch == "b" and self._peek(1) == "'":
                tokens.append(self._lex_char(has_byte_prefix=True))
                continue
            if ch == "'":
                tokens.append(self._lex_char(has_byte_prefix=False))
                continue
            if _is_ident_start(ch):
                tokens.append(self._lex_ident_or_keyword())
                continue
            if _is_digit(ch):
                tokens.append(self._lex_int())
                continue
            if ch == '"':
                tokens.append(self._lex_string())
                continue

            three = self.source[self.pos : self.pos + 3]
            if three in _THREE_CHAR_TOKENS:
                start_line, start_col, start_off = self.line, self.col, self.pos
                self._advance()
                self._advance()
                self._advance()
                span = self._make_span(start_line, start_col, start_off)
                tokens.append(Token(kind=_THREE_CHAR_TOKENS[three], lexeme=three, span=span))
                continue

            two = self.source[self.pos : self.pos + 2]
            if two in _TWO_CHAR_TOKENS:
                start_line, start_col, start_off = self.line, self.col, self.pos
                self._advance()
                self._advance()
                span = self._make_span(start_line, start_col, start_off)
                tokens.append(Token(kind=_TWO_CHAR_TOKENS[two], lexeme=two, span=span))
                continue

            if ch in _ONE_CHAR_TOKENS:
                start_line, start_col, start_off = self.line, self.col, self.pos
                self._advance()
                span = self._make_span(start_line, start_col, start_off)
                tokens.append(Token(kind=_ONE_CHAR_TOKENS[ch], lexeme=ch, span=span))
                continue

            start_line, start_col, start_off = self.line, self.col, self.pos
            bad = self._advance()
            span = self._make_span(start_line, start_col, start_off)
            raise ZcError.single(
                code="E1001",
                message=f"unexpected character {bad!r}",
                span=span,
            )


def tokenize(source: str, filename: str = "<input>") -> List[Token]:
    """Convenience wrapper to lex `source` into tokens."""
    return Lexer(source, filename=filename).tokenize()
