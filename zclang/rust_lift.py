"""Deterministic, zero-LLM Rust-to-ZC lifter (`zc lift <file.rs>`).

Pure Python stdlib. Targets the safe, heapless, data-oriented Rust systems subset:
  - `struct` (`#[repr(C)]` -> `extern struct`, `#[repr(packed)]` -> `packed struct`)
  - `enum` (unit & tuple variants)
  - `const` declarations
  - `fn` / `pub fn` with value params, `&T`, `&mut T`, `&[T]`, `&mut [T]`
  - `Result<T, E>` / `Option<T>` -> `T ! E` / `?T` + `?` propagation
  - `let` / `let mut`, `if` / `else`, `while`, `for i in lo..hi` / `lo..=hi`, `loop`, `match`
  - Wrapping/saturating methods (`.wrapping_add/sub/mul`, `.saturating_add/sub`) -> `+% -% *% +| -|`
  - Fixed arrays (`[val; N]`, `[a, b]`), slicing (`&a[lo..hi]`, `&mut a[lo..hi]`), `.len()`

Strict mode (default, `allow_raw=False`) rejects `unsafe`, raw pointers, and heap APIs
(`Vec`, `Box`, `String`, `Rc`, `Arc`, `HashMap`) explicitly — zero hidden `raw{}` or `malloc`.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Dict, List, Optional, Sequence, Set, Tuple


class RustLiftError(RuntimeError):
    """Raised when a Rust file cannot be lifted cleanly under current rules."""


@dataclass(frozen=True)
class RustLiftReport:
    filename: str
    functions: int = 0
    structs: int = 0
    enums: int = 0
    consts: int = 0
    raw_blocks: int = 0
    rewritten_wrapping: int = 0
    rewritten_saturating: int = 0
    notes: Tuple[str, ...] = ()


@dataclass(frozen=True)
class RustLiftResult:
    zc_source: str
    report: RustLiftReport


@dataclass(frozen=True)
class RustVerifyResult:
    passed: bool
    rust_rc: int
    zc_rc: int
    errors: Tuple[str, ...] = ()


# =============================================================================
# Lexer
# =============================================================================

_KEYWORDS = frozenset({
    "fn", "pub", "let", "mut", "const", "struct", "enum", "if", "else",
    "while", "for", "in", "loop", "match", "return", "break", "continue",
    "as", "true", "false", "unsafe", "type", "use", "mod", "impl",
})

_MULTI_TOKENS = (
    "..=", "..", "->", "=>", "::", "==", "!=", "<=", ">=", "&&", "||",
    "<<", ">>", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=",
)

_SINGLE_TOKENS = set("(){}[];,.:+-*/%&|^!~<>?=@#")


@dataclass(frozen=True)
class _Tok:
    kind: str  # IDENT, INT, STR, OP, EOF
    val: str
    line: int
    col: int


def _tokenize(src: str, filename: str) -> List[_Tok]:
    tokens: List[_Tok] = []
    i = 0
    n = len(src)
    line = 1
    col = 1

    def _adv(k: int = 1) -> None:
        nonlocal i, line, col
        for _ in range(k):
            if i < n and src[i] == "\n":
                line += 1
                col = 1
            else:
                col += 1
            i += 1

    while i < n:
        ch = src[i]
        if ch in " \t\r\n":
            _adv()
            continue
        # Line comment
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            while i < n and src[i] != "\n":
                _adv()
            continue
        # Nested block comment
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            depth = 1
            _adv(2)
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "*":
                    depth += 1
                    _adv(2)
                elif src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    _adv(2)
                else:
                    _adv()
            if depth > 0:
                raise RustLiftError(f"{filename}:{line}:{col}: unterminated block comment")
            continue
        start_line, start_col = line, col
        # String literal
        if ch == '"':
            buf = ['"']
            _adv()
            while i < n and src[i] != '"':
                if src[i] == "\\" and i + 1 < n:
                    buf.append(src[i : i + 2])
                    _adv(2)
                else:
                    buf.append(src[i])
                    _adv()
            if i >= n:
                raise RustLiftError(f"{filename}:{start_line}:{start_col}: unterminated string literal")
            buf.append('"')
            _adv()
            tokens.append(_Tok("STR", "".join(buf), start_line, start_col))
            continue
        # Integer literal (hex / bin / dec, optional underscores and Rust type suffix)
        if ch.isdigit():
            start = i
            if ch == "0" and i + 1 < n and src[i + 1] in "xXbBoO":
                _adv(2)
                while i < n and (src[i].isalnum() or src[i] == "_"):
                    _adv()
            else:
                while i < n and (src[i].isdigit() or src[i] == "_"):
                    _adv()
                if i < n and src[i] in "iIuU":
                    while i < n and src[i].isalnum():
                        _adv()
            tokens.append(_Tok("INT", src[start:i], start_line, start_col))
            continue
        # Identifier / keyword
        if ch.isalpha() or ch == "_":
            start = i
            while i < n and (src[i].isalnum() or src[i] == "_"):
                _adv()
            word = src[start:i]
            tokens.append(_Tok("IDENT", word, start_line, start_col))
            continue
        # Multi-char operators
        matched = False
        for op in _MULTI_TOKENS:
            if src.startswith(op, i):
                tokens.append(_Tok("OP", op, start_line, start_col))
                _adv(len(op))
                matched = True
                break
        if matched:
            continue
        if ch in _SINGLE_TOKENS:
            tokens.append(_Tok("OP", ch, start_line, start_col))
            _adv()
            continue
        raise RustLiftError(f"{filename}:{line}:{col}: unexpected character `{ch}`")

    tokens.append(_Tok("EOF", "", line, col))
    return tokens


# =============================================================================
# Type & Literal Helpers
# =============================================================================

_INT_MAP = {
    "i8": "i8", "i16": "i16", "i32": "i32", "i64": "i64", "isize": "i64",
    "u8": "u8", "u16": "u16", "u32": "u32", "u64": "u64", "usize": "u64",
    "bool": "bool", "f32": "f32", "f64": "f64",
}

_HEAP_APIS = re.compile(r"\b(Vec|Box|String|Rc|Arc|HashMap|BTreeMap|LinkedList)::")


def _map_int_literal(raw: str) -> str:
    clean = raw.replace("_", "")
    m = re.fullmatch(r"(0[xXbBoO][0-9a-fA-F]+|[0-9]+)(i8|i16|i32|i64|isize|u8|u16|u32|u64|usize)?", clean)
    if not m:
        return clean
    num, sfx = m.group(1), m.group(2)
    if not sfx:
        return num
    zc_sfx = _INT_MAP.get(sfx, sfx)
    return f"{num}{zc_sfx}"


_OP_PREC: Dict[str, int] = {
    "||": 1,
    "&&": 2,
    "|": 3,
    "^": 4,
    "&": 5,
    "==": 6, "!=": 6,
    "<": 7, "<=": 7, ">": 7, ">=": 7,
    "<<": 8, ">>": 8,
    "+": 9, "-": 9,
    "*": 10, "/": 10, "%": 10,
}


@dataclass
class _State:
    filename: str
    tokens: List[_Tok]
    pos: int = 0
    allow_raw: bool = False
    functions: int = 0
    structs: int = 0
    enums: int = 0
    consts: int = 0
    raw_blocks: int = 0
    rewritten_wrapping: int = 0
    rewritten_saturating: int = 0
    notes: List[str] = field(default_factory=list)
    enum_variants: Dict[str, str] = field(default_factory=dict)  # Variant -> EnumName

    def cur(self) -> _Tok:
        return self.tokens[self.pos]

    def peek(self, k: int = 1) -> _Tok:
        idx = self.pos + k
        return self.tokens[idx] if idx < len(self.tokens) else self.tokens[-1]

    def eat(self, val: Optional[str] = None, kind: Optional[str] = None) -> _Tok:
        t = self.cur()
        if val is not None and t.val != val:
            raise RustLiftError(f"{self.filename}:{t.line}:{t.col}: expected `{val}`, found `{t.val or t.kind}`")
        if kind is not None and t.kind != kind:
            raise RustLiftError(f"{self.filename}:{t.line}:{t.col}: expected {kind}, found `{t.val or t.kind}`")
        self.pos += 1
        return t

    def match_op(self, op: str) -> bool:
        if self.cur().kind == "OP" and self.cur().val == op:
            self.pos += 1
            return True
        return False

    def match_kw(self, kw: str) -> bool:
        if self.cur().kind == "IDENT" and self.cur().val == kw:
            self.pos += 1
            return True
        return False

    # -------------------------------------------------------------------------
    # Attributes & Types
    # -------------------------------------------------------------------------

    def _parse_attrs(self) -> List[str]:
        attrs: List[str] = []
        while self.match_op("#"):
            self.eat("[")
            parts: List[str] = []
            depth = 1
            while depth > 0:
                t = self.cur()
                if t.kind == "EOF":
                    raise RustLiftError(f"{self.filename}:{t.line}:{t.col}: unterminated attribute")
                if t.val == "[":
                    depth += 1
                elif t.val == "]":
                    depth -= 1
                    if depth == 0:
                        self.eat("]")
                        break
                parts.append(t.val)
                self.pos += 1
            attrs.append("".join(parts))
        return attrs

    def _parse_type(self) -> str:
        t = self.cur()
        if t.val == "*":
            if not self.allow_raw:
                raise RustLiftError(
                    f"{self.filename}:{t.line}:{t.col}: raw pointer type rejected in strict mode (use slices or --allow-raw)"
                )
            self.eat("*")
            if self.match_kw("const") or self.match_kw("mut"):
                pass
            inner = self._parse_type()
            return f"*{inner}"
        if self.match_op("&"):
            is_mut = self.match_kw("mut")
            if self.match_op("["):
                elem = self._parse_type()
                self.eat("]")
                return f"{elem}[]" if is_mut else f"const {elem}[]"
            inner = self._parse_type()
            return f"&{inner}"
        if self.match_op("["):
            elem = self._parse_type()
            if self.match_op(";"):
                sz = self._parse_expr()
                self.eat("]")
                return f"[{elem}; {sz}]"
            self.eat("]")
            return f"{elem}[]"
        if self.match_op("("):
            if self.match_op(")"):
                return "()"
            inner = [self._parse_type()]
            while self.match_op(","):
                if self.cur().val == ")":
                    break
                inner.append(self._parse_type())
            self.eat(")")
            return f"({', '.join(inner)})"
        name = self.eat(kind="IDENT").val
        if name in ("Vec", "Box", "String", "Rc", "Arc", "HashMap", "BTreeMap") and not self.allow_raw:
            raise RustLiftError(
                f"{self.filename}:{t.line}:{t.col}: heap type `{name}` rejected in zero-heap strict mode"
            )
        if self.match_op("<"):
            args: List[str] = [self._parse_type()]
            while self.match_op(","):
                if self.cur().val == ">":
                    break
                args.append(self._parse_type())
            self.eat(">")
            if name == "Result" and len(args) == 2:
                return f"{args[0]} ! {args[1]}"
            if name == "Option" and len(args) == 1:
                return f"?{args[0]}"
            return f"{name}<{', '.join(args)}>"
        return _INT_MAP.get(name, name)

    # -------------------------------------------------------------------------
    # Top-level items
    # -------------------------------------------------------------------------

    def parse_program(self) -> List[str]:
        out: List[str] = []
        while self.cur().kind != "EOF":
            attrs = self._parse_attrs()
            is_pub = self.match_kw("pub")
            kw = self.cur()
            if kw.kind == "IDENT" and kw.val == "use":
                # Skip simple `use ...;` lines and record a note.
                while self.cur().kind != "EOF" and self.cur().val != ";":
                    self.pos += 1
                if self.cur().val == ";":
                    self.eat(";")
                continue
            if kw.kind == "IDENT" and kw.val == "const":
                out.append(self._parse_const(is_pub))
                continue
            if kw.kind == "IDENT" and kw.val == "struct":
                out.append(self._parse_struct(attrs, is_pub))
                continue
            if kw.kind == "IDENT" and kw.val == "enum":
                out.append(self._parse_enum(attrs, is_pub))
                continue
            if kw.kind == "IDENT" and kw.val == "fn":
                out.append(self._parse_fn(attrs, is_pub))
                continue
            if kw.kind == "IDENT" and kw.val == "unsafe":
                if not self.allow_raw:
                    raise RustLiftError(
                        f"{self.filename}:{kw.line}:{kw.col}: `unsafe` item rejected in strict mode (pass --allow-raw to wrap)"
                    )
                self.eat("unsafe")
                if self.cur().val == "fn":
                    out.append(self._parse_fn(attrs, is_pub))
                    continue
            raise RustLiftError(
                f"{self.filename}:{kw.line}:{kw.col}: unsupported top-level construct `{kw.val or kw.kind}`"
            )
        return out

    def _parse_const(self, is_pub: bool) -> str:
        self.eat("const")
        name = self.eat(kind="IDENT").val
        ty: Optional[str] = None
        if self.match_op(":"):
            ty = self._parse_type()
        self.eat("=")
        val = self._parse_expr()
        self.eat(";")
        self.consts += 1
        prefix = "pub const" if is_pub else "const"
        return f"{prefix} {name}: {ty} = {val}" if ty else f"{prefix} {name} = {val}"

    def _parse_struct(self, attrs: List[str], is_pub: bool) -> str:
        self.eat("struct")
        name = self.eat(kind="IDENT").val
        self.eat("{")
        fields: List[str] = []
        while not self.match_op("}"):
            _ = self._parse_attrs()
            self.match_kw("pub")
            fname = self.eat(kind="IDENT").val
            self.eat(":")
            fty = self._parse_type()
            fields.append(f"    {fname}: {fty}")
            self.match_op(",")
        self.structs += 1
        is_packed = any("repr(packed" in a for a in attrs)
        is_c = any("repr(C" in a for a in attrs)
        qual = "packed struct" if is_packed else ("extern struct" if is_c else "struct")
        prefix = f"pub {qual}" if is_pub else qual
        body = "\n".join(fields)
        return f"{prefix} {name} {{\n{body}\n}}"

    def _parse_enum(self, attrs: List[str], is_pub: bool) -> str:
        self.eat("enum")
        name = self.eat(kind="IDENT").val
        self.eat("{")
        variants: List[str] = []
        while not self.match_op("}"):
            _ = self._parse_attrs()
            vname = self.eat(kind="IDENT").val
            self.enum_variants[vname] = name
            if self.match_op("("):
                vtypes = [self._parse_type()]
                while self.match_op(","):
                    if self.cur().val == ")":
                        break
                    vtypes.append(self._parse_type())
                self.eat(")")
                variants.append(f"    {vname}({', '.join(vtypes)})")
            else:
                variants.append(f"    {vname}")
            self.match_op(",")
        self.enums += 1
        prefix = "pub enum" if is_pub else "enum"
        body = "\n".join(variants)
        return f"{prefix} {name} {{\n{body}\n}}"

    def _parse_fn(self, attrs: List[str], is_pub: bool) -> str:
        self.eat("fn")
        name = self.eat(kind="IDENT").val
        self.eat("(")
        params: List[str] = []
        while not self.match_op(")"):
            is_mut_p = self.match_kw("mut")
            pname = self.eat(kind="IDENT").val
            self.eat(":")
            pty = self._parse_type()
            if is_mut_p and not pty.endswith("[]") and not pty.startswith("&"):
                self.notes.append(f"{name}: param `{pname}` is pass-by-value mutable in Rust; lowered directly")
            params.append(f"{pname}: {pty}")
            if not self.match_op(","):
                self.eat(")")
                break
        ret_ty = "()"
        if self.match_op("->"):
            ret_ty = self._parse_type()
        body_lines = self._parse_block(indent=1)
        self.functions += 1
        prefix = "pub fn" if is_pub else "fn"
        ret_part = "" if ret_ty == "()" else f" -> {ret_ty}"
        if name == "main" and ret_ty == "()":
            ret_part = ""
        header = f"{prefix} {name}({', '.join(params)}){ret_part} {{"
        return header + "\n" + "\n".join(body_lines) + "\n}"

    # -------------------------------------------------------------------------
    # Blocks & Statements
    # -------------------------------------------------------------------------

    def _parse_block(self, indent: int) -> List[str]:
        self.eat("{")
        pad = "    " * indent
        lines: List[str] = []
        while not self.match_op("}"):
            t = self.cur()
            if t.kind == "EOF":
                raise RustLiftError(f"{self.filename}:{t.line}:{t.col}: unexpected EOF inside block")
            if self.match_kw("let"):
                self.match_kw("mut")
                vname = self.eat(kind="IDENT").val
                vty: Optional[str] = None
                if self.match_op(":"):
                    vty = self._parse_type()
                self.eat("=")
                init = self._parse_expr()
                self.eat(";")
                if vty:
                    lines.append(f"{pad}{vname}: {vty} := {init}")
                else:
                    lines.append(f"{pad}{vname} := {init}")
                continue
            if self.match_kw("return"):
                if self.match_op(";"):
                    lines.append(f"{pad}return")
                else:
                    rv = self._parse_expr()
                    self.match_op(";")
                    lines.append(f"{pad}return {rv}")
                continue
            if self.match_kw("break"):
                self.match_op(";")
                lines.append(f"{pad}break")
                continue
            if self.match_kw("continue"):
                self.match_op(";")
                lines.append(f"{pad}continue")
                continue
            if self.cur().val == "while":
                lines.extend(self._parse_while(indent))
                continue
            if self.cur().val == "for":
                lines.extend(self._parse_for(indent))
                continue
            if self.cur().val == "loop":
                self.eat("loop")
                body = self._parse_block(indent + 1)
                lines.append(f"{pad}while true {{")
                lines.extend(body)
                lines.append(f"{pad}}}")
                continue
            if self.cur().val == "if":
                lines.extend(self._parse_if(indent))
                self.match_op(";")
                continue
            if self.cur().val == "match":
                lines.extend(self._parse_match(indent))
                self.match_op(";")
                continue
            if self.cur().val == "unsafe":
                if not self.allow_raw:
                    raise RustLiftError(
                        f"{self.filename}:{t.line}:{t.col}: `unsafe {{ ... }}` block rejected in strict mode (zero raw{{}})"
                    )
                self.eat("unsafe")
                raw_lines = self._parse_block(indent + 1)
                self.raw_blocks += 1
                lines.append(f"{pad}raw {{")
                lines.extend(raw_lines)
                lines.append(f"{pad}}}")
                continue
            expr = self._parse_expr()
            if self.cur().kind == "OP" and self.cur().val in ("=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="):
                aop = self.eat().val
                rhs = self._parse_expr()
                self.eat(";")
                lines.append(f"{pad}{expr} {aop} {rhs}")
                continue
            had_semi = self.match_op(";")
            lines.append(f"{pad}{expr}" if not had_semi else f"{pad}{expr}")
        return lines

    def _parse_while(self, indent: int) -> List[str]:
        pad = "    " * indent
        self.eat("while")
        cond = self._parse_expr(stop_before_brace=True)
        body = self._parse_block(indent + 1)
        return [f"{pad}while {cond} {{", *body, f"{pad}}}"]

    def _parse_for(self, indent: int) -> List[str]:
        pad = "    " * indent
        self.eat("for")
        var = self.eat(kind="IDENT").val
        self.eat("in")
        lo = self._parse_expr(stop_before_range=True)
        if self.match_op("..="):
            hi = self._parse_expr(stop_before_brace=True)
            rng = f"{lo}..={hi}"
        elif self.match_op(".."):
            hi = self._parse_expr(stop_before_brace=True)
            rng = f"{lo}..{hi}"
        else:
            raise RustLiftError(f"{self.filename}:{self.cur().line}:{self.cur().col}: expected `..` or `..=` in `for` loop")
        body = self._parse_block(indent + 1)
        return [f"{pad}for {var} in {rng} {{", *body, f"{pad}}}"]

    def _parse_if(self, indent: int) -> List[str]:
        pad = "    " * indent
        self.eat("if")
        cond = self._parse_expr(stop_before_brace=True)
        then_body = self._parse_block(indent + 1)
        out = [f"{pad}if {cond} {{", *then_body]
        while self.match_kw("else"):
            if self.cur().val == "if":
                self.eat("if")
                c2 = self._parse_expr(stop_before_brace=True)
                b2 = self._parse_block(indent + 1)
                out.append(f"{pad}}} else if {c2} {{")
                out.extend(b2)
            else:
                b2 = self._parse_block(indent + 1)
                out.append(f"{pad}}} else {{")
                out.extend(b2)
                break
        out.append(f"{pad}}}")
        return out

    def _parse_match(self, indent: int) -> List[str]:
        pad = "    " * indent
        arm_pad = "    " * (indent + 1)
        self.eat("match")
        scrut = self._parse_expr(stop_before_brace=True)
        self.eat("{")
        out = [f"{pad}switch {scrut} {{"]
        while not self.match_op("}"):
            pat = self._parse_pattern()
            self.eat("=>")
            if self.cur().val == "{":
                b = self._parse_block(indent + 2)
                out.append(f"{arm_pad}{pat} => {{")
                out.extend(b)
                out.append(f"{arm_pad}}}")
            else:
                val = self._parse_expr()
                out.append(f"{arm_pad}{pat} => {val}")
            self.match_op(",")
        out.append(f"{pad}}}")
        return out

    def _parse_pattern(self) -> str:
        parts: List[str] = []
        while self.cur().kind != "EOF" and self.cur().val != "=>":
            t = self.cur()
            if t.val == "::":
                self.eat("::")
                if parts:
                    parts[-1] = ""
                parts = [p for p in parts if p]
                nxt = self.eat(kind="IDENT").val
                parts.append(nxt)
                continue
            if t.kind == "INT":
                parts.append(_map_int_literal(t.val))
            else:
                parts.append(t.val)
            self.pos += 1
        return "".join(parts)

    # -------------------------------------------------------------------------
    # Expressions (Pratt / precedence climbing)
    # -------------------------------------------------------------------------

    def _parse_expr(self, min_prec: int = 1, *, stop_before_brace: bool = False, stop_before_range: bool = False) -> str:
        left = self._parse_cast(stop_before_brace=stop_before_brace, stop_before_range=stop_before_range)
        while True:
            t = self.cur()
            if stop_before_range and t.val in ("..", "..="):
                break
            prec = _OP_PREC.get(t.val, 0) if t.kind == "OP" else 0
            if prec < min_prec:
                break
            op = self.eat().val
            right = self._parse_expr(prec + 1, stop_before_brace=stop_before_brace, stop_before_range=stop_before_range)
            left = f"({left} {op} {right})" if prec >= 8 else f"{left} {op} {right}"
        return left

    def _parse_cast(self, *, stop_before_brace: bool = False, stop_before_range: bool = False) -> str:
        expr = self._parse_unary(stop_before_brace=stop_before_brace, stop_before_range=stop_before_range)
        while self.match_kw("as"):
            ty = self._parse_type()
            expr = f"({expr} as {ty})"
        return expr

    def _parse_unary(self, *, stop_before_brace: bool = False, stop_before_range: bool = False) -> str:
        t = self.cur()
        if t.kind == "OP" and t.val == "&":
            self.eat("&")
            is_mut = self.match_kw("mut")
            inner = self._parse_unary(stop_before_brace=stop_before_brace, stop_before_range=stop_before_range)
            if is_mut and "[" in inner:
                return f"mut {inner}"
            if "[" in inner and inner.endswith("]"):
                return inner
            return f"&{inner}"
        if t.kind == "OP" and t.val in ("-", "!", "~"):
            op = self.eat().val
            sub = self._parse_unary(stop_before_brace=stop_before_brace, stop_before_range=stop_before_range)
            return f"{op}{sub}"
        if t.kind == "OP" and t.val == "*":
            if not self.allow_raw:
                raise RustLiftError(
                    f"{self.filename}:{t.line}:{t.col}: pointer dereference rejected in strict mode (pass --allow-raw)"
                )
            self.eat("*")
            return f"*{self._parse_unary(stop_before_brace=stop_before_brace, stop_before_range=stop_before_range)}"
        return self._parse_postfix(stop_before_brace=stop_before_brace, stop_before_range=stop_before_range)

    def _parse_postfix(self, *, stop_before_brace: bool = False, stop_before_range: bool = False) -> str:
        expr = self._parse_primary(stop_before_brace=stop_before_brace)
        while True:
            if stop_before_range and self.cur().val in ("..", "..="):
                break
            if self.match_op("?"):
                expr = f"{expr}?"
                continue
            if self.match_op("."):
                mname = self.eat(kind="IDENT").val
                if self.match_op("("):
                    args = self._parse_arg_list()
                    if mname == "wrapping_add" and len(args) == 1:
                        self.rewritten_wrapping += 1
                        expr = f"({expr} +% {args[0]})"
                    elif mname == "wrapping_sub" and len(args) == 1:
                        self.rewritten_wrapping += 1
                        expr = f"({expr} -% {args[0]})"
                    elif mname == "wrapping_mul" and len(args) == 1:
                        self.rewritten_wrapping += 1
                        expr = f"({expr} *% {args[0]})"
                    elif mname == "saturating_add" and len(args) == 1:
                        self.rewritten_saturating += 1
                        expr = f"({expr} +| {args[0]})"
                    elif mname == "saturating_sub" and len(args) == 1:
                        self.rewritten_saturating += 1
                        expr = f"({expr} -| {args[0]})"
                    elif mname == "len" and len(args) == 0:
                        expr = f"{expr}.len"
                    else:
                        expr = f"{expr}.{mname}({', '.join(args)})"
                else:
                    expr = f"{expr}.{mname}"
                continue
            if self.match_op("["):
                lo = self._parse_expr(stop_before_range=True)
                if self.match_op(".."):
                    hi = self._parse_expr()
                    self.eat("]")
                    expr = f"{expr}[{lo}..{hi}]"
                elif self.match_op("..="):
                    hi = self._parse_expr()
                    self.eat("]")
                    expr = f"{expr}[{lo}..={hi}]"
                else:
                    self.eat("]")
                    expr = f"{expr}[{lo}]"
                continue
            if self.match_op("("):
                args = self._parse_arg_list()
                expr = f"{expr}({', '.join(args)})"
                continue
            break
        return expr

    def _parse_arg_list(self) -> List[str]:
        args: List[str] = []
        while not self.match_op(")"):
            args.append(self._parse_expr())
            if not self.match_op(","):
                self.eat(")")
                break
        return args

    def _parse_primary(self, *, stop_before_brace: bool = False) -> str:
        t = self.cur()
        if t.kind == "INT":
            self.pos += 1
            return _map_int_literal(t.val)
        if t.kind == "STR":
            self.pos += 1
            return t.val
        if t.kind == "IDENT" and t.val in ("true", "false"):
            self.pos += 1
            return t.val
        if self.match_op("("):
            inner = self._parse_expr()
            self.eat(")")
            return f"({inner})"
        if self.match_op("["):
            if self.match_op("]"):
                return "[]"
            first = self._parse_expr()
            if self.match_op(";"):
                cnt = self._parse_expr()
                self.eat("]")
                return f"[{first}; {cnt}]"
            elems = [first]
            while self.match_op(","):
                if self.cur().val == "]":
                    break
                elems.append(self._parse_expr())
            self.eat("]")
            return f"[{', '.join(elems)}]"
        if t.kind == "IDENT" and t.val == "if":
            self.eat("if")
            cond = self._parse_expr(stop_before_brace=True)
            tb = self._parse_block(0)
            self.eat("else")
            eb = self._parse_block(0)
            return f"if {cond} {{ {' '.join(s.strip() for s in tb)} }} else {{ {' '.join(s.strip() for s in eb)} }}"
        if t.kind == "IDENT":
            name = self.eat().val
            # Qualified path e.g. `Enum::Variant`, `Vec::new()`
            if self.match_op("::"):
                sub = self.eat(kind="IDENT").val
                if name in ("Vec", "Box", "String", "Rc", "Arc", "HashMap", "BTreeMap") and not self.allow_raw:
                    raise RustLiftError(
                        f"{self.filename}:{t.line}:{t.col}: heap call `{name}::{sub}` rejected in zero-heap strict mode"
                    )
                return sub
            # Struct literal `Point { x: 1, y: 2 }` when not in `if cond {` position
            if not stop_before_brace and self.cur().val == "{":
                self.eat("{")
                flds: List[str] = []
                while not self.match_op("}"):
                    fn = self.eat(kind="IDENT").val
                    self.eat(":")
                    fv = self._parse_expr()
                    flds.append(f"{fn}: {fv}")
                    self.match_op(",")
                return f"{name} {{ {', '.join(flds)} }}"
            return name
        raise RustLiftError(f"{self.filename}:{t.line}:{t.col}: unexpected token `{t.val or t.kind}` in expression")


def lift_rust_source(src: str, *, filename: str = "<input.rs>", allow_raw: bool = False) -> RustLiftResult:
    """Deterministically lift safe Rust source into idiomatic ZC."""
    if not allow_raw:
        m = _HEAP_APIS.search(src)
        if m:
            line = src[: m.start()].count("\n") + 1
            raise RustLiftError(
                f"{filename}:{line}: heap allocation API `{m.group(0)}...` rejected in zero-heap strict mode"
            )
    tokens = _tokenize(src, filename)
    st = _State(filename=filename, tokens=tokens, allow_raw=allow_raw)
    items = st.parse_program()
    zc_source = "\n\n".join(items) + ("\n" if items else "")
    report = RustLiftReport(
        filename=filename,
        functions=st.functions,
        structs=st.structs,
        enums=st.enums,
        consts=st.consts,
        raw_blocks=st.raw_blocks,
        rewritten_wrapping=st.rewritten_wrapping,
        rewritten_saturating=st.rewritten_saturating,
        notes=tuple(st.notes),
    )
    return RustLiftResult(zc_source=zc_source, report=report)


def lift_rust_file(path: Path, *, allow_raw: bool = False) -> RustLiftResult:
    return lift_rust_source(path.read_text(encoding="utf-8"), filename=str(path), allow_raw=allow_raw)


def format_rust_lift_report(rep: RustLiftReport) -> str:
    lines = [
        f"rust-lift report ({rep.filename}):",
        f"  items: {rep.functions} fn, {rep.structs} struct, {rep.enums} enum, {rep.consts} const",
        f"  rewrites: {rep.rewritten_wrapping} wrapping (+%/-%/*%), {rep.rewritten_saturating} saturating (+|/-|)",
        f"  raw blocks: {rep.raw_blocks}",
    ]
    for n in rep.notes:
        lines.append(f"  note: {n}")
    return "\n".join(lines)


def verify_rust_lifted_equivalence(
    rs_path: Path,
    zc_source: str,
    *,
    allow_raw: bool = False,
) -> RustVerifyResult:
    """Differentially verify lifted ZC matches `rustc --edition=2021 -O` output & exit code."""
    errors: List[str] = []
    if not allow_raw and "raw {" in zc_source:
        errors.append("lifted ZC contains forbidden `raw {` block in strict mode")

    with tempfile.TemporaryDirectory(prefix="zc_rs_verify_") as td:
        tdp = Path(td)
        rs_exe = tdp / "rs_bin"
        zc_file = tdp / "lifted.zc"
        zc_file.write_text(zc_source, encoding="utf-8")

        rc_rs = subprocess.run(
            ["rustc", "--edition=2021", "-O", str(rs_path), "-o", str(rs_exe)],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if rc_rs.returncode != 0:
            errors.append(f"rustc failed (rc={rc_rs.returncode}):\n{rc_rs.stderr}")
            return RustVerifyResult(passed=False, rust_rc=-1, zc_rc=-1, errors=tuple(errors))
        run_rs = subprocess.run([str(rs_exe)], capture_output=True, text=True, timeout=30)

        repo_root = Path(__file__).resolve().parent.parent
        zc_bin = repo_root / "bin" / "zc"
        zc_argv = [str(zc_bin)]
        if sys.platform == "win32":
            zc_argv = [sys.executable, "-B", str(zc_bin)]
        run_zc = subprocess.run(
            [*zc_argv, str(zc_file), "--run", "--opt", "O2"],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            timeout=60,
        )
        if run_zc.returncode != run_rs.returncode:
            errors.append(
                f"exit code mismatch: rustc={run_rs.returncode} vs zc={run_zc.returncode}\n"
                f"zc stderr:\n{run_zc.stderr}"
            )
        if run_zc.stdout != run_rs.stdout:
            errors.append(
                f"stdout mismatch:\nrustc={run_rs.stdout!r}\nzc={run_zc.stdout!r}"
            )
        return RustVerifyResult(
            passed=(len(errors) == 0),
            rust_rc=run_rs.returncode,
            zc_rc=run_zc.returncode,
            errors=tuple(errors),
        )


def lift_rust_to_capsule_v3(
    rust_src: str,
    fn_name: str,
    *,
    mod_prime: int = 0,
    step_budget: int = 1000000000,
) -> object:
    """Bridge Rust lifter straight into the sovereign `tap_rust_mir` -> `ZcCapsule v3` pipeline."""
    from zclang.tap_rust_mir import tap_rust_mir_to_capsule_v3

    return tap_rust_mir_to_capsule_v3(
        rust_src,
        fn_name,
        mod_prime=mod_prime,
        step_budget=step_budget,
    )


__all__ = [
    "RustLiftError",
    "RustLiftReport",
    "RustLiftResult",
    "RustVerifyResult",
    "format_rust_lift_report",
    "lift_rust_file",
    "lift_rust_source",
    "lift_rust_to_capsule_v3",
    "verify_rust_lifted_equivalence",
]
