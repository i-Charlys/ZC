"""Automatic zero-overhead C11/Zig header importer (`cimport "header.h"`)."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import re
import shutil
import subprocess
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple, Union

from zclang.ast import (
    ConstDef,
    ExternBlock,
    ExternFn,
    Field,
    FixedArrayType,
    LitExpr,
    NamedType,
    OpaqueDef,
    Param,
    PrimType,
    PtrType,
    StructDef,
    TopItem,
    TypeExpr,
    UnaryExpr,
)
from zclang.errors import EXIT_CLI_IO, SourceSpan, ZcError


@dataclass(frozen=True)
class CImportResult:
    """Result of importing a C11/Zig `.h` header."""

    include_name: str
    resolved_path: Path
    items: Tuple[TopItem, ...]
    const_values: Dict[str, int]
    inline_fns: FrozenSet[str] = field(default_factory=frozenset)
    param_qualifiers: Dict[str, Tuple[FrozenSet[str], ...]] = field(default_factory=dict)
    field_qualifiers: Dict[Tuple[str, str], FrozenSet[str]] = field(default_factory=dict)


_CIMPORT_META_BY_HEADER: Dict[str, CImportResult] = {}


def lookup_cimport_metadata(include_name: str) -> Optional[CImportResult]:
    """Return the most recent `CImportResult` (inline fns & restrict/volatile qualifiers) for `include_name`."""
    return _CIMPORT_META_BY_HEADER.get(include_name)


def find_cimport_header_with_root(
    rel_path: str,
    cur_dir: Path,
    include_dirs: Sequence[str],
    csrc_dir: Path,
) -> Optional[Tuple[Path, Path]]:
    """Search for `cimport` header and return `(resolved_header_path, include_root_dir)`."""
    cand = (cur_dir / rel_path).resolve()
    if cand.is_file():
        return cand, cur_dir.resolve()
    for inc in include_dirs:
        inc_p = Path(inc).resolve()
        cand_inc = (inc_p / rel_path).resolve()
        if cand_inc.is_file():
            return cand_inc, inc_p
    if csrc_dir.is_dir():
        csrc_p = csrc_dir.resolve()
        cand_csrc = (csrc_p / rel_path).resolve()
        if cand_csrc.is_file():
            return cand_csrc, csrc_p
    return None


def find_cimport_header(
    rel_path: str,
    cur_dir: Path,
    include_dirs: Sequence[str],
    csrc_dir: Path,
) -> Optional[Path]:
    """Search for `cimport` header in current file dir, `-I` dirs, and `<repo_root>/csrc`."""
    found = find_cimport_header_with_root(rel_path, cur_dir, include_dirs, csrc_dir)
    return found[0] if found is not None else None


# ---------------------------------------------------------------------------
# Comment / Preprocessor Cleanup & Constant Expression Evaluation
# ---------------------------------------------------------------------------


def _strip_comments_and_join_continuations(src: str) -> str:
    """Strip C `/* ... */` and `// ...` comments and join `\\` line continuations."""
    # First join backslash-newline continuations (handle both \r\n and \n).
    src = src.replace("\r\n", "\n").replace("\r", "\n")
    src = re.sub(r"\\\n", "", src)

    out: List[str] = []
    i = 0
    n = len(src)
    in_str: Optional[str] = None
    while i < n:
        ch = src[i]
        if in_str is not None:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if ch == in_str:
                in_str = None
            i += 1
            continue
        if ch in ('"', "'"):
            in_str = ch
            out.append(ch)
            i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            i += 2
            while i + 1 < n and not (src[i] == "*" and src[i + 1] == "/"):
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            i = min(n, i + 2)
            out.append(" ")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _strip_inactive_pp_blocks(src: str) -> str:
    """Remove `#ifdef __cplusplus ... #endif` and `#if 0 ... #endif` inactive blocks (preserving `#else`)."""
    lines = src.split("\n")
    out: List[str] = []
    skip_depth = 0
    for line in lines:
        stripped = line.strip()
        if skip_depth > 0:
            if re.match(r"^#\s*(if|ifdef|ifndef)\b", stripped):
                skip_depth += 1
            elif re.match(r"^#\s*endif\b", stripped):
                skip_depth -= 1
            elif skip_depth == 1 and re.match(r"^#\s*else\b", stripped):
                # Keep the #else branch of `#ifdef __cplusplus` / `#if 0`
                skip_depth = 0
            out.append("")
            continue
        if (
            re.match(r"^#\s*ifdef\s+__cplusplus\b", stripped)
            or re.match(r"^#\s*if\s+defined\s*\(\s*__cplusplus\s*\)", stripped)
            or re.match(r"^#\s*if\s*\(?\s*0\s*\)?\s*$", stripped)
        ):
            skip_depth = 1
            out.append("")
            continue
        out.append(line)
    return "\n".join(out)


_C_INT_LIT_RE = re.compile(
    r"^(0[xX][0-9a-fA-F]+|0[bB][01]+|0[0-7]*|[1-9][0-9]*)([uUlL]*)$"
)


def _parse_c_int_literal(tok: str) -> Optional[Tuple[int, str]]:
    m = _C_INT_LIT_RE.match(tok)
    if m is None:
        return None
    digits, suf = m.group(1), m.group(2).upper()
    if digits.startswith(("0x", "0X")):
        val = int(digits, 16)
    elif digits.startswith(("0b", "0B")):
        val = int(digits, 2)
    elif len(digits) > 1 and digits.startswith("0"):
        val = int(digits, 8)
    else:
        val = int(digits, 10)
    return val, suf


def _c_int_type_for_suffix(val: int, suf: str) -> str:
    if "U" in suf:
        if "LL" in suf or "L" in suf or val > 0xFFFFFFFF:
            return "u64"
        return "u32"
    if "LL" in suf or "L" in suf:
        return "i64"
    if -(1 << 31) <= val <= (1 << 31) - 1:
        return "i32"
    return "i64"


_CONST_EXPR_TOK_RE = re.compile(
    r"\s*(<<|>>|0[xX][0-9a-fA-F]+[uUlL]*|0[bB][01]+[uUlL]*|[0-9]+[uUlL]*|[A-Za-z_][A-Za-z0-9_]*|[()+\-*/%&|^~])"
)


_C_CONST_CAST_TYPES: Dict[Tuple[str, ...], Tuple[str, bool, int]] = {
    ("uint8_t",): ("u8", False, 8),
    ("uint16_t",): ("u16", False, 16),
    ("uint32_t",): ("u32", False, 32),
    ("uint64_t",): ("u64", False, 64),
    ("size_t",): ("u64", False, 64),
    ("uintptr_t",): ("u64", False, 64),
    ("int8_t",): ("i8", True, 8),
    ("int16_t",): ("i16", True, 16),
    ("int32_t",): ("i32", True, 32),
    ("int64_t",): ("i64", True, 64),
    ("int",): ("i32", True, 32),
    ("signed",): ("i32", True, 32),
    ("signed", "int"): ("i32", True, 32),
    ("unsigned",): ("u32", False, 32),
    ("unsigned", "int"): ("u32", False, 32),
    ("long",): ("i64", True, 64),
    ("unsigned", "long"): ("u64", False, 64),
    ("long", "long"): ("i64", True, 64),
    ("unsigned", "long", "long"): ("u64", False, 64),
}


def _wrap_c_const(val: int, is_signed: bool, bits: int) -> int:
    mask = (1 << bits) - 1
    u = val & mask
    if is_signed and u >= (1 << (bits - 1)):
        return u - (1 << bits)
    return u


def _eval_c_const_int_expr(
    text: str, env: Dict[str, int]
) -> Optional[Tuple[int, str]]:
    """Evaluate a pure C constant integer expression; return `(value, inferred_zc_type)` or None."""
    s = text.strip()
    if not s:
        return None
    toks: List[str] = []
    pos = 0
    while pos < len(s):
        m = _CONST_EXPR_TOK_RE.match(s, pos)
        if m is None:
            return None
        toks.append(m.group(1))
        pos = m.end()
    if not toks:
        return None

    idx = 0
    seen_suffixes: List[str] = []
    cast_zc_ty: Optional[str] = None
    saw_bitnot = False

    def _peek(offset: int = 0) -> Optional[str]:
        j = idx + offset
        return toks[j] if 0 <= j < len(toks) else None

    def _adv() -> str:
        nonlocal idx
        t = toks[idx]
        idx += 1
        return t

    def _try_parse_c_cast() -> Optional[Tuple[str, bool, int]]:
        nonlocal idx
        if _peek() != "(":
            return None
        save = idx
        idx += 1
        words: List[str] = []
        while _peek() is not None and _peek() != ")":
            w = _adv()
            if not re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", w):
                idx = save
                return None
            words.append(w)
        if _peek() != ")":
            idx = save
            return None
        info = _C_CONST_CAST_TYPES.get(tuple(words))
        if info is None:
            idx = save
            return None
        _adv()  # ')'
        return info

    def _parse_bitor() -> Optional[int]:
        v = _parse_bitxor()
        if v is None:
            return None
        while _peek() == "|":
            _adv()
            r = _parse_bitxor()
            if r is None:
                return None
            v = v | r
        return v

    def _parse_bitxor() -> Optional[int]:
        v = _parse_bitand()
        if v is None:
            return None
        while _peek() == "^":
            _adv()
            r = _parse_bitand()
            if r is None:
                return None
            v = v ^ r
        return v

    def _parse_bitand() -> Optional[int]:
        v = _parse_shift()
        if v is None:
            return None
        while _peek() == "&":
            _adv()
            r = _parse_shift()
            if r is None:
                return None
            v = v & r
        return v

    def _parse_shift() -> Optional[int]:
        v = _parse_add()
        if v is None:
            return None
        while _peek() in ("<<", ">>"):
            op = _adv()
            r = _parse_add()
            if r is None or r < 0 or r >= 64:
                return None
            v = (v << r) if op == "<<" else (v >> r)
        return v

    def _parse_add() -> Optional[int]:
        v = _parse_mul()
        if v is None:
            return None
        while _peek() in ("+", "-"):
            op = _adv()
            r = _parse_mul()
            if r is None:
                return None
            v = (v + r) if op == "+" else (v - r)
        return v

    def _parse_mul() -> Optional[int]:
        v = _parse_unary()
        if v is None:
            return None
        while _peek() in ("*", "/", "%"):
            op = _adv()
            r = _parse_unary()
            if r is None:
                return None
            if op == "*":
                v = v * r
            elif op == "/":
                if r == 0:
                    return None
                q = abs(v) // abs(r)
                v = -q if (v < 0) ^ (r < 0) else q
            else:
                if r == 0:
                    return None
                q = abs(v) // abs(r)
                if (v < 0) ^ (r < 0):
                    q = -q
                v = v - q * r
        return v

    def _parse_unary() -> Optional[int]:
        nonlocal cast_zc_ty, saw_bitnot
        cast_info = _try_parse_c_cast()
        if cast_info is not None:
            sub = _parse_unary()
            if sub is None:
                return None
            zc_t, is_s, bits = cast_info
            cast_zc_ty = zc_t
            return _wrap_c_const(sub, is_s, bits)
        t = _peek()
        if t == "+":
            _adv()
            return _parse_unary()
        if t == "-":
            _adv()
            sub = _parse_unary()
            return None if sub is None else -sub
        if t == "~":
            _adv()
            saw_bitnot = True
            sub = _parse_unary()
            return None if sub is None else ~sub
        return _parse_atom()

    def _parse_atom() -> Optional[int]:
        t = _peek()
        if t is None:
            return None
        if t == "(":
            _adv()
            v = _parse_bitor()
            if v is None or _peek() != ")":
                return None
            _adv()
            return v
        lit = _parse_c_int_literal(t)
        if lit is not None:
            _adv()
            val, suf = lit
            if suf:
                seen_suffixes.append(suf)
            return val
        if t in env:
            _adv()
            return env[t]
        return None

    res = _parse_bitor()
    if res is None or idx != len(toks):
        return None

    if cast_zc_ty is not None:
        return res, cast_zc_ty

    merged_suf = ""
    if any("U" in sf for sf in seen_suffixes):
        merged_suf += "U"
    if any("LL" in sf for sf in seen_suffixes):
        merged_suf += "LL"
    elif any("L" in sf for sf in seen_suffixes):
        merged_suf += "L"
    if res < 0 and saw_bitnot and "U" in merged_suf:
        bits = 64 if ("LL" in merged_suf or "L" in merged_suf) else 32
        res = res & ((1 << bits) - 1)
    elif res < 0:
        merged_suf = merged_suf.replace("U", "")
    return res, _c_int_type_for_suffix(res, merged_suf)


def _make_int_expr(val: int, zc_ty: str, span: SourceSpan) -> Union[LitExpr, UnaryExpr]:
    if val < 0:
        return UnaryExpr(
            op="-",
            operand=LitExpr(kind="int", value=-val, suffix=zc_ty, span=span),
            span=span,
        )
    return LitExpr(kind="int", value=val, suffix=zc_ty, span=span)


# ---------------------------------------------------------------------------
# C Declaration Tokenizer & Parser
# ---------------------------------------------------------------------------


_C_TOK_RE = re.compile(
    r"""
    \s*(?:
        (?P<ELLIPSIS>\.\.\.)
      | (?P<STR>"(?:\\.|[^"\\])*")
      | (?P<CHAR>'(?:\\.|[^'\\])*')
      | (?P<NUM>0[xX][0-9a-fA-F]+[uUlL]*|0[bB][01]+[uUlL]*|[0-9]+[uUlL]*)
      | (?P<IDENT>[A-Za-z_][A-Za-z0-9_]*)
      | (?P<PUNCT><<|>>|[{}()\[\];,*=+\-/%&|^~?:<>!])
    )
    """,
    re.VERBOSE,
)


_C_STORAGE_AND_QUAL = frozenset(
    {
        "extern",
        "static",
        "inline",
        "__inline",
        "__inline__",
        "__forceinline",
        "register",
        "auto",
        "_Noreturn",
        "__restrict",
        "__restrict__",
        "restrict",
        "volatile",
    }
)

_C_SCALAR_MAP: Dict[Tuple[str, ...], str] = {
    ("void",): "void",
    ("bool",): "bool",
    ("_Bool",): "bool",
    ("uint8_t",): "u8",
    ("uint16_t",): "u16",
    ("uint32_t",): "u32",
    ("uint64_t",): "u64",
    ("size_t",): "u64",
    ("uintptr_t",): "u64",
    ("int8_t",): "i8",
    ("int16_t",): "i16",
    ("int32_t",): "i32",
    ("int64_t",): "i64",
    ("ssize_t",): "i64",
    ("ptrdiff_t",): "i64",
    ("intptr_t",): "i64",
    ("float",): "f32",
    ("double",): "f64",
    ("char",): "u8",
    ("signed", "char"): "i8",
    ("unsigned", "char"): "u8",
    ("short",): "i16",
    ("short", "int"): "i16",
    ("signed", "short"): "i16",
    ("signed", "short", "int"): "i16",
    ("unsigned", "short"): "u16",
    ("unsigned", "short", "int"): "u16",
    ("int",): "i32",
    ("signed",): "i32",
    ("signed", "int"): "i32",
    ("unsigned",): "u32",
    ("unsigned", "int"): "u32",
    ("long",): "i64",
    ("long", "int"): "i64",
    ("signed", "long"): "i64",
    ("signed", "long", "int"): "i64",
    ("unsigned", "long"): "u64",
    ("unsigned", "long", "int"): "u64",
    ("long", "long"): "i64",
    ("long", "long", "int"): "i64",
    ("signed", "long", "long"): "i64",
    ("signed", "long", "long", "int"): "i64",
    ("unsigned", "long", "long"): "u64",
    ("unsigned", "long", "long", "int"): "u64",
}

_C_INT_MOD_WORDS = frozenset({"signed", "unsigned", "short", "long", "int", "char"})


class _CHeaderParser:
    def __init__(
        self,
        source: str,
        *,
        include_name: str,
        resolved_path: Path,
        span: SourceSpan,
    ) -> None:
        self.include_name = include_name
        self.resolved_path = resolved_path
        self.span = span
        self.macro_ints: Dict[str, int] = {}
        self.const_defs: List[ConstDef] = []
        self.const_names: Set[str] = set()
        self.struct_defs: Dict[str, StructDef] = {}
        self.struct_order: List[str] = []
        self.struct_tag_to_name: Dict[str, str] = {}
        self.in_progress_struct_tags: Set[str] = set()
        # opaque_structs[name] = (tag_name, is_ptr_typedef)
        self.opaque_structs: Dict[str, Tuple[str, bool]] = {}
        self.typedef_map: Dict[str, TypeExpr] = {}
        self.extern_fns: List[ExternFn] = []
        self.seen_fn_names: Set[str] = set()
        self.inline_fns: Set[str] = set()
        self.param_qualifiers: Dict[str, Tuple[FrozenSet[str], ...]] = {}
        self.field_qualifiers: Dict[Tuple[str, str], FrozenSet[str]] = {}
        self._pending_struct_field_quals: Dict[str, FrozenSet[str]] = {}

        cleaned = _strip_comments_and_join_continuations(source)
        cleaned = _strip_inactive_pp_blocks(cleaned)
        no_pp = self._extract_defines_and_strip_pp(cleaned)
        self.toks: List[Tuple[str, str]] = self._tokenize(no_pp)
        self.pos = 0

    def _extract_defines_and_strip_pp(self, src: str) -> str:
        out_lines: List[str] = []
        define_re = re.compile(r"^#\s*define\s+([A-Za-z_][A-Za-z0-9_]*)(\s+.*)?$")
        undef_re = re.compile(r"^#\s*undef\s+([A-Za-z_][A-Za-z0-9_]*)\b")
        const_idx: Dict[str, int] = {cd.name: idx for idx, cd in enumerate(self.const_defs)}
        for line in src.split("\n"):
            stripped = line.strip()
            if stripped.startswith("#"):
                mu = undef_re.match(stripped)
                if mu is not None:
                    uname = mu.group(1)
                    self.macro_ints.pop(uname, None)
                    if uname in self.const_names:
                        self.const_names.discard(uname)
                        self.const_defs = [cd for cd in self.const_defs if cd.name != uname]
                        const_idx = {cd.name: idx for idx, cd in enumerate(self.const_defs)}
                    out_lines.append("")
                    continue
                m = define_re.match(stripped)
                if m is not None:
                    name = m.group(1)
                    rest = m.group(2)
                    # Skip function-like macros (`#define FOO(x) ...` has no space before `(`)
                    if rest is not None and rest.strip():
                        ev = _eval_c_const_int_expr(rest.strip(), self.macro_ints)
                        if ev is not None:
                            val, zc_ty = ev
                            self.macro_ints[name] = val
                            new_cd = ConstDef(
                                attrs=(),
                                name=name,
                                type_expr=PrimType(name=zc_ty, span=self.span),
                                init=_make_int_expr(val, zc_ty, self.span),
                                span=self.span,
                                is_pub=True,
                            )
                            if name in const_idx:
                                self.const_defs[const_idx[name]] = new_cd
                            else:
                                self.const_names.add(name)
                                const_idx[name] = len(self.const_defs)
                                self.const_defs.append(new_cd)
                out_lines.append("")
            else:
                out_lines.append(line)
        return "\n".join(out_lines)

    def _tokenize(self, src: str) -> List[Tuple[str, str]]:
        toks: List[Tuple[str, str]] = []
        pos = 0
        n = len(src)
        while pos < n:
            if src[pos].isspace():
                pos += 1
                continue
            m = _C_TOK_RE.match(src, pos)
            if m is None:
                # Skip unrecognized single character cleanly
                pos += 1
                continue
            kind = m.lastgroup or "PUNCT"
            val = m.group(kind)
            toks.append((kind, val))
            pos = m.end()
        return toks

    def _at_end(self) -> bool:
        return self.pos >= len(self.toks)

    def _peek(self, offset: int = 0) -> Optional[Tuple[str, str]]:
        idx = self.pos + offset
        return self.toks[idx] if 0 <= idx < len(self.toks) else None

    def _peek_val(self, offset: int = 0) -> Optional[str]:
        t = self._peek(offset)
        return t[1] if t is not None else None

    def _adv(self) -> Tuple[str, str]:
        t = self.toks[self.pos]
        self.pos += 1
        return t

    def _skip_balanced(self, open_ch: str, close_ch: str) -> None:
        if self._peek_val() != open_ch:
            return
        depth = 0
        while not self._at_end():
            _, v = self._adv()
            if v == open_ch:
                depth += 1
            elif v == close_ch:
                depth -= 1
                if depth == 0:
                    return

    def _skip_to_semi_or_block_end(self) -> None:
        while not self._at_end():
            v = self._peek_val()
            if v == ";":
                self._adv()
                return
            if v == "{":
                self._skip_balanced("{", "}")
                return
            if v == "(":
                self._skip_balanced("(", ")")
                continue
            self._adv()

    def _skip_attributes(self) -> None:
        while self._peek_val() in ("__attribute__", "__attribute", "__declspec", "_Alignas"):
            self._adv()
            if self._peek_val() == "(":
                self._skip_balanced("(", ")")

    def parse(self) -> CImportResult:
        while not self._at_end():
            self._skip_attributes()
            if self._at_end():
                break
            v = self._peek_val()
            if v == ";":
                self._adv()
                continue
            if v in ("_Static_assert", "static_assert"):
                self._adv()
                if self._peek_val() == "(":
                    self._skip_balanced("(", ")")
                if self._peek_val() == ";":
                    self._adv()
                continue
            if v == "extern" and self._peek(1) is not None and self._peek(1)[0] == "STR":
                # Stray `extern "C" { ... }`
                self._adv()
                self._adv()
                if self._peek_val() == "{":
                    self._adv()
                continue
            if v == "}":
                self._adv()
                continue
            if v == "typedef":
                self._parse_typedef()
                continue
            if v == "enum":
                self._parse_enum_decl(is_typedef=False)
                continue
            if v == "struct":
                if self._looks_like_standalone_struct_def():
                    self._parse_standalone_struct()
                    continue
            self._parse_decl_or_fn()

        items: List[TopItem] = []
        items.extend(self.const_defs)
        for oname, (_tag, is_ptr_td) in self.opaque_structs.items():
            if oname not in self.struct_defs:
                items.append(
                    OpaqueDef(
                        attrs=(),
                        name=oname,
                        span=self.span,
                        is_pub=True,
                        cimport_header=self.include_name,
                        cimport_is_ptr_typedef=is_ptr_td,
                    )
                )
        for sname in self.struct_order:
            items.append(self.struct_defs[sname])
        if self.extern_fns:
            items.append(
                ExternBlock(
                    attrs=(),
                    abi="C",
                    fns=tuple(self.extern_fns),
                    span=self.span,
                    cimport_header=self.include_name,
                )
            )
        return CImportResult(
            include_name=self.include_name,
            resolved_path=self.resolved_path,
            items=tuple(items),
            const_values=dict(self.macro_ints),
            inline_fns=frozenset(self.inline_fns),
            param_qualifiers=dict(self.param_qualifiers),
            field_qualifiers=dict(self.field_qualifiers),
        )

    def _looks_like_standalone_struct_def(self) -> bool:
        # `struct Tag { ... };` or `struct Tag;`
        t1 = self._peek(1)
        t2 = self._peek(2)
        if t1 is not None and t1[1] == "{":
            return True
        if t1 is not None and t1[0] == "IDENT" and t2 is not None and t2[1] in ("{", ";"):
            return True
        return False

    def _parse_enum_decl(self, *, is_typedef: bool) -> None:
        self._adv()  # 'enum'
        if self._peek() is not None and self._peek()[0] == "IDENT":
            self._adv()  # optional tag
        if self._peek_val() == "{":
            self._adv()
            cur_val = 0
            while not self._at_end() and self._peek_val() != "}":
                t = self._peek()
                if t is None or t[0] != "IDENT":
                    self._adv()
                    continue
                ename = self._adv()[1]
                if self._peek_val() == "=":
                    self._adv()
                    expr_toks: List[str] = []
                    depth = 0
                    while not self._at_end():
                        pv = self._peek_val()
                        if depth == 0 and pv in (",", "}"):
                            break
                        if pv == "(":
                            depth += 1
                        elif pv == ")":
                            depth -= 1
                        expr_toks.append(self._adv()[1])
                    ev = _eval_c_const_int_expr(" ".join(expr_toks), self.macro_ints)
                    if ev is not None:
                        cur_val = ev[0]
                self.macro_ints[ename] = cur_val
                if ename not in self.const_names:
                    self.const_names.add(ename)
                    zc_ty = "i32" if -(1 << 31) <= cur_val <= (1 << 31) - 1 else "i64"
                    self.const_defs.append(
                        ConstDef(
                            attrs=(),
                            name=ename,
                            type_expr=PrimType(name=zc_ty, span=self.span),
                            init=_make_int_expr(cur_val, zc_ty, self.span),
                            span=self.span,
                            is_pub=True,
                        )
                    )
                cur_val += 1
                if self._peek_val() == ",":
                    self._adv()
            if self._peek_val() == "}":
                self._adv()
        if is_typedef:
            if self._peek() is not None and self._peek()[0] == "IDENT":
                td_name = self._adv()[1]
                self.typedef_map[td_name] = PrimType(name="i32", span=self.span)
        if self._peek_val() == ";":
            self._adv()

    def _parse_struct_body(self) -> Optional[Tuple[Field, ...]]:
        if self._peek_val() != "{":
            return None
        self._adv()
        fields: List[Field] = []
        self._pending_struct_field_quals = {}
        ok = True
        while not self._at_end() and self._peek_val() != "}":
            self._skip_attributes()
            if self._peek_val() in (";", "}"):
                if self._peek_val() == ";":
                    self._adv()
                continue
            base_ty = self._parse_c_base_type_ext()
            if base_ty is None:
                ok = False
                self._skip_to_semi_or_block_end()
                continue
            base_t, base_is_const, base_is_char, base_quals = base_ty
            # May have comma-separated declarators `uint32_t a, b;`
            while not self._at_end() and self._peek_val() not in (";", "}"):
                ptr_depth = 0
                f_quals: Set[str] = set(base_quals)
                if base_is_const:
                    f_quals.add("const")
                while self._peek_val() in ("*", "const", "volatile", "restrict", "__restrict", "__restrict__"):
                    qtok = self._adv()[1]
                    if qtok == "*":
                        ptr_depth += 1
                    elif qtok == "volatile":
                        f_quals.add("volatile")
                    elif qtok in ("restrict", "__restrict", "__restrict__"):
                        f_quals.add("restrict")
                    elif qtok == "const":
                        f_quals.add("const")
                nt = self._peek()
                if nt is None or nt[0] != "IDENT":
                    ok = False
                    self._skip_to_semi_or_block_end()
                    break
                fname = self._adv()[1]
                # Skip bitfield width (`: N`) — mark unsupported
                if self._peek_val() == ":":
                    ok = False
                    self._skip_to_semi_or_block_end()
                    break
                fty = self._apply_pointers(base_t, ptr_depth, base_is_const, base_is_char)
                # Array dimensions `[N]`
                dims: List[int] = []
                while self._peek_val() == "[":
                    self._adv()
                    dim_toks: List[str] = []
                    while not self._at_end() and self._peek_val() != "]":
                        dim_toks.append(self._adv()[1])
                    if self._peek_val() == "]":
                        self._adv()
                    ev = _eval_c_const_int_expr(" ".join(dim_toks), self.macro_ints)
                    if ev is None or ev[0] <= 0:
                        ok = False
                        break
                    dims.append(ev[0])
                for d in reversed(dims):
                    fty = FixedArrayType(elem=fty, size=d, span=self.span)
                if fty is None:
                    ok = False
                else:
                    fields.append(Field(name=fname, type_expr=fty, span=self.span, is_pub=True))
                    kept_fq = frozenset(q for q in f_quals if q in ("volatile", "restrict", "const"))
                    if kept_fq:
                        self._pending_struct_field_quals[fname] = kept_fq
                if self._peek_val() == ",":
                    self._adv()
                else:
                    break
            if self._peek_val() == ";":
                self._adv()
        if self._peek_val() == "}":
            self._adv()
        return tuple(fields) if ok else None

    def _register_struct(self, name: str, tag: Optional[str], fields: Tuple[Field, ...]) -> None:
        sdef = StructDef(
            attrs=(),
            name=name,
            fields=fields,
            span=self.span,
            is_pub=True,
            layout="extern",
            cimport_header=self.include_name,
        )
        if name not in self.struct_defs:
            self.struct_order.append(name)
        self.struct_defs[name] = sdef
        for fname, fquals in self._pending_struct_field_quals.items():
            self.field_qualifiers[(name, fname)] = fquals
        self._pending_struct_field_quals = {}
        if tag:
            self.struct_tag_to_name[tag] = name
        # If previously forward-declared as opaque, promote to concrete struct
        self.opaque_structs.pop(name, None)

    def _rewrite_type_name(self, ty: TypeExpr, old_name: str, new_name: str) -> TypeExpr:
        if isinstance(ty, NamedType) and ty.name == old_name:
            return NamedType(name=new_name, span=ty.span)
        if isinstance(ty, PtrType):
            return PtrType(
                elem=self._rewrite_type_name(ty.elem, old_name, new_name),
                span=ty.span,
                is_const=ty.is_const,
            )
        if isinstance(ty, FixedArrayType):
            return FixedArrayType(
                elem=self._rewrite_type_name(ty.elem, old_name, new_name),
                size=ty.size,
                span=ty.span,
            )
        return ty

    def _parse_standalone_struct(self) -> None:
        self._adv()  # 'struct'
        tag: Optional[str] = None
        if self._peek() is not None and self._peek()[0] == "IDENT":
            tag = self._adv()[1]
        if self._peek_val() == "{":
            if tag:
                self.in_progress_struct_tags.add(tag)
            try:
                fields = self._parse_struct_body()
            finally:
                if tag:
                    self.in_progress_struct_tags.discard(tag)
            if self._peek_val() == ";":
                self._adv()
            if tag and fields is not None:
                # Check if an earlier `typedef struct Tag Alias;` bound this tag
                alias = self.struct_tag_to_name.get(tag, tag)
                if alias != tag:
                    fields = tuple(
                        Field(
                            name=f.name,
                            type_expr=self._rewrite_type_name(f.type_expr, tag, alias),
                            span=f.span,
                            is_pub=f.is_pub,
                        )
                        for f in fields
                    )
                self._register_struct(alias, tag, fields)
            return
        if self._peek_val() == ";":
            self._adv()
            if tag and tag not in self.struct_defs and tag not in self.opaque_structs:
                self.opaque_structs[tag] = (tag, False)
            return
        self._skip_to_semi_or_block_end()

    def _parse_typedef(self) -> None:
        self._adv()  # 'typedef'
        self._skip_attributes()
        v = self._peek_val()
        if v == "enum":
            self._parse_enum_decl(is_typedef=True)
            return
        if v == "struct":
            self._adv()  # 'struct'
            self._skip_attributes()
            tag: Optional[str] = None
            if self._peek() is not None and self._peek()[0] == "IDENT":
                tag = self._adv()[1]
            if self._peek_val() == "{":
                if tag:
                    self.in_progress_struct_tags.add(tag)
                try:
                    fields = self._parse_struct_body()
                finally:
                    if tag:
                        self.in_progress_struct_tags.discard(tag)
                ptr_count = 0
                while self._peek_val() == "*":
                    self._adv()
                    ptr_count += 1
                alias_tok = self._peek()
                if alias_tok is not None and alias_tok[0] == "IDENT":
                    alias = self._adv()[1]
                    if self._peek_val() == ";":
                        self._adv()
                    if fields is not None and ptr_count == 0:
                        if tag and alias != tag:
                            fields = tuple(
                                Field(
                                    name=f.name,
                                    type_expr=self._rewrite_type_name(f.type_expr, tag, alias),
                                    span=f.span,
                                    is_pub=f.is_pub,
                                )
                                for f in fields
                            )
                        self._register_struct(alias, tag, fields)
                    elif ptr_count > 0:
                        self.opaque_structs[alias] = (tag or alias, True)
                else:
                    self._skip_to_semi_or_block_end()
                return
            # Forward / opaque typedef: `typedef struct Foo Foo;` or `typedef struct Foo *FooHandle;`
            ptr_count = 0
            while self._peek_val() == "*":
                self._adv()
                ptr_count += 1
            alias_tok = self._peek()
            if alias_tok is not None and alias_tok[0] == "IDENT":
                alias = self._adv()[1]
                if self._peek_val() == ";":
                    self._adv()
                    if ptr_count == 0:
                        if tag:
                            self.struct_tag_to_name[tag] = alias
                        if alias not in self.struct_defs:
                            self.opaque_structs[alias] = (tag or alias, False)
                    else:
                        self.opaque_structs[alias] = (tag or alias, True)
                    return
            self._skip_to_semi_or_block_end()
            return
        if v == "union":
            self._skip_to_semi_or_block_end()
            return

        # Simple scalar/pointer typedef: `typedef uint32_t my_id_t;`
        base = self._parse_c_base_type()
        if base is None:
            self._skip_to_semi_or_block_end()
            return
        base_t, base_is_const, base_is_char = base
        ptr_depth = 0
        while self._peek_val() in ("*", "const", "volatile", "restrict", "__restrict"):
            if self._adv()[1] == "*":
                ptr_depth += 1
        nt = self._peek()
        if nt is not None and nt[0] == "IDENT" and self._peek_val(1) == ";":
            alias = self._adv()[1]
            self._adv()  # ';'
            resolved = self._apply_pointers(base_t, ptr_depth, base_is_const, base_is_char)
            if resolved is not None:
                self.typedef_map[alias] = resolved
            return
        self._skip_to_semi_or_block_end()

    def _parse_c_base_type(self) -> Optional[Tuple[TypeExpr, bool, bool]]:
        """Parse a C base type (excluding trailing `*`). Return `(TypeExpr, is_const, is_char)`."""
        res = self._parse_c_base_type_ext()
        if res is None:
            return None
        return res[0], res[1], res[2]

    def _parse_c_base_type_ext(self) -> Optional[Tuple[TypeExpr, bool, bool, FrozenSet[str]]]:
        """Parse a C base type preserving qualifiers (`volatile`, `restrict`, `static`, `inline`)."""
        is_const = False
        quals: Set[str] = set()
        while True:
            self._skip_attributes()
            v = self._peek_val()
            if v == "const":
                is_const = True
                quals.add("const")
                self._adv()
            elif v in _C_STORAGE_AND_QUAL:
                tok = self._adv()[1]
                if tok == "volatile":
                    quals.add("volatile")
                elif tok in ("restrict", "__restrict", "__restrict__"):
                    quals.add("restrict")
                elif tok == "static":
                    quals.add("static")
                elif tok in ("inline", "__inline", "__inline__", "__forceinline"):
                    quals.add("inline")
            else:
                break

        v = self._peek_val()
        if v is None:
            return None

        if v == "struct":
            self._adv()
            nt = self._peek()
            if nt is None or nt[0] != "IDENT":
                return None
            tag = self._adv()[1]
            # Consume trailing `const`/`volatile` (`struct Box const *b`)
            while self._peek_val() in ("const", "volatile"):
                qt = self._adv()[1]
                if qt == "const":
                    is_const = True
                    quals.add("const")
                elif qt == "volatile":
                    quals.add("volatile")
            name = self.struct_tag_to_name.get(tag, tag)
            if (
                name not in self.struct_defs
                and name not in self.opaque_structs
                and tag not in self.in_progress_struct_tags
            ):
                # Allow implicit forward-declared struct pointers (`struct Foo *`)
                if self._peek_val() == "*":
                    self.opaque_structs[name] = (tag, False)
                else:
                    return None
            return NamedType(name=name, span=self.span), is_const, False, frozenset(quals)

        if v == "enum":
            self._adv()
            if self._peek() is not None and self._peek()[0] == "IDENT":
                self._adv()
            while self._peek_val() in ("const", "volatile"):
                qt = self._adv()[1]
                if qt == "const":
                    is_const = True
                    quals.add("const")
                elif qt == "volatile":
                    quals.add("volatile")
            return PrimType(name="i32", span=self.span), is_const, False, frozenset(quals)

        # Multi-word C integer specifiers (`unsigned long long`, `signed char`, etc.)
        if v in _C_INT_MOD_WORDS:
            words: List[str] = []
            while self._peek_val() in _C_INT_MOD_WORDS or self._peek_val() in ("const", "volatile"):
                w = self._adv()[1]
                if w == "const":
                    is_const = True
                    quals.add("const")
                elif w == "volatile":
                    quals.add("volatile")
                else:
                    words.append(w)
            key = tuple(words)
            if key in _C_SCALAR_MAP:
                is_char = key == ("char",)
                return PrimType(name=_C_SCALAR_MAP[key], span=self.span), is_const, is_char, frozenset(quals)
            return None

        # Single-word primitive or typedef/struct/opaque name
        t = self._peek()
        if t is None or t[0] != "IDENT":
            return None
        ident = self._adv()[1]
        # Trailing `const`/`volatile` (`uint8_t const *`, `uint32_t volatile *`)
        while self._peek_val() in ("const", "volatile"):
            qt = self._adv()[1]
            if qt == "const":
                is_const = True
                quals.add("const")
            elif qt == "volatile":
                quals.add("volatile")

        if (ident,) in _C_SCALAR_MAP:
            return PrimType(name=_C_SCALAR_MAP[(ident,)], span=self.span), is_const, False, frozenset(quals)
        if ident in self.typedef_map:
            return self.typedef_map[ident], is_const, False, frozenset(quals)
        if ident in self.struct_defs or ident in self.opaque_structs:
            return NamedType(name=ident, span=self.span), is_const, False, frozenset(quals)
        return None

    def _apply_pointers(
        self,
        base_ty: TypeExpr,
        ptr_depth: int,
        base_is_const: bool,
        base_is_char: bool,
    ) -> Optional[TypeExpr]:
        if ptr_depth == 0:
            return base_ty
        if ptr_depth == 1:
            if base_is_char and base_is_const:
                return PrimType(name="cstr", span=self.span)
            # `Foo *` where `typedef struct Foo Foo;` -> opaque handle `Foo`
            if isinstance(base_ty, NamedType) and base_ty.name in self.opaque_structs:
                _tag, is_ptr_td = self.opaque_structs[base_ty.name]
                if not is_ptr_td:
                    return NamedType(name=base_ty.name, span=self.span)
            return PtrType(elem=base_ty, span=self.span, is_const=base_is_const)
        # Nested pointers `T **` -> `PtrType(PtrType(...))`
        cur: TypeExpr = PtrType(elem=base_ty, span=self.span, is_const=base_is_const)
        for _ in range(ptr_depth - 1):
            cur = PtrType(elem=cur, span=self.span, is_const=False)
        return cur

    def _parse_decl_or_fn(self) -> None:
        base = self._parse_c_base_type_ext()
        if base is None:
            self._skip_to_semi_or_block_end()
            return
        base_t, base_is_const, base_is_char, base_quals = base
        ptr_depth = 0
        while self._peek_val() in ("*", "const", "volatile", "restrict", "__restrict", "__restrict__"):
            if self._adv()[1] == "*":
                ptr_depth += 1
        nt = self._peek()
        if nt is None or nt[0] != "IDENT":
            self._skip_to_semi_or_block_end()
            return
        fn_name = self._adv()[1]
        if self._peek_val() != "(":
            # Global variable or non-function declaration; skip cleanly
            self._skip_to_semi_or_block_end()
            return

        ret_ty = self._apply_pointers(base_t, ptr_depth, base_is_const, base_is_char)
        params_res = self._parse_fn_params()

        # Trailing attributes before `;` or `{`
        self._skip_attributes()
        has_inline_body = False
        if self._peek_val() == "{":
            has_inline_body = True
            self._skip_balanced("{", "}")
        elif self._peek_val() == ";":
            self._adv()
        else:
            self._skip_to_semi_or_block_end()
            return

        if params_res is None or ret_ty is None:
            return
        params, param_quals = params_res
        if fn_name in self.seen_fn_names:
            return
        # `void` return maps to None (unit) in ZC AST
        final_ret: Optional[TypeExpr]
        if isinstance(ret_ty, PrimType) and ret_ty.name == "void":
            final_ret = None
        else:
            final_ret = ret_ty
        self.seen_fn_names.add(fn_name)
        if has_inline_body and ("inline" in base_quals or "static" in base_quals):
            self.inline_fns.add(fn_name)
        if any(q for q in param_quals):
            self.param_qualifiers[fn_name] = param_quals
        self.extern_fns.append(
            ExternFn(
                name=fn_name,
                params=params,
                return_type=final_ret,
                span=self.span,
            )
        )

    def _parse_fn_params(self) -> Optional[Tuple[Tuple[Param, ...], Tuple[FrozenSet[str], ...]]]:
        if self._peek_val() != "(":
            return None
        self._adv()  # '('
        if self._peek_val() == ")":
            self._adv()
            return (), ()
        if self._peek_val() == "void" and self._peek_val(1) == ")":
            self._adv()
            self._adv()
            return (), ()

        params: List[Param] = []
        param_quals: List[FrozenSet[str]] = []
        valid = True
        pidx = 0
        while not self._at_end() and self._peek_val() != ")":
            if self._peek_val() == "...":
                valid = False
                self._adv()
                break
            p_base = self._parse_c_base_type_ext()
            if p_base is None:
                valid = False
                break
            pb_ty, pb_const, pb_char, pb_quals = p_base
            p_quals: Set[str] = {q for q in pb_quals if q in ("const", "volatile", "restrict")}
            ptr_depth = 0
            while self._peek_val() in ("*", "const", "volatile", "restrict", "__restrict", "__restrict__"):
                qt = self._adv()[1]
                if qt == "*":
                    ptr_depth += 1
                elif qt == "volatile":
                    p_quals.add("volatile")
                elif qt in ("restrict", "__restrict", "__restrict__"):
                    p_quals.add("restrict")
                elif qt == "const":
                    p_quals.add("const")
            # Function-pointer parameter `ret (*cb)(args...)` or `ret (*)(args...)` -> opaque `*u8`
            if self._peek_val() == "(":
                self._adv()  # '('
                while self._peek_val() in ("*", "const", "volatile", "restrict", "__restrict", "__restrict__", "__cdecl", "__stdcall"):
                    self._adv()
                pname = f"_arg{pidx}"
                if self._peek() is not None and self._peek()[0] == "IDENT":
                    pname = self._adv()[1]
                # Skip closing `)` of `(*cb)`
                fp_depth = 1
                while not self._at_end() and fp_depth > 0:
                    fv = self._adv()[1]
                    if fv == "(":
                        fp_depth += 1
                    elif fv == ")":
                        fp_depth -= 1
                # Skip parameter list `(args...)` of the function pointer
                if self._peek_val() == "(":
                    self._adv()
                    fp_depth = 1
                    while not self._at_end() and fp_depth > 0:
                        fv = self._adv()[1]
                        if fv == "(":
                            fp_depth += 1
                        elif fv == ")":
                            fp_depth -= 1
                params.append(
                    Param(
                        mult=None,
                        is_mut=False,
                        name=pname,
                        type_expr=PtrType(elem=PrimType(name="u8", span=self.span), span=self.span, is_const=False),
                        span=self.span,
                    )
                )
                param_quals.append(frozenset())
                pidx += 1
                if self._peek_val() == ",":
                    self._adv()
                    continue
                break
            pname = f"_arg{pidx}"
            if self._peek() is not None and self._peek()[0] == "IDENT":
                pname = self._adv()[1]
            # C array parameter decay: `const uint8_t buf[8]` or `float a[restrict 8]` -> `const *u8`
            is_array_param = False
            while self._peek_val() == "[":
                is_array_param = True
                self._adv()  # '['
                arr_depth = 1
                while not self._at_end() and arr_depth > 0:
                    av = self._adv()[1]
                    if av == "[":
                        arr_depth += 1
                    elif av == "]":
                        arr_depth -= 1
                    elif av in ("restrict", "__restrict", "__restrict__"):
                        p_quals.add("restrict")
                    elif av == "volatile":
                        p_quals.add("volatile")
                    elif av == "const":
                        p_quals.add("const")
            if is_array_param:
                ptr_depth += 1
            pty = self._apply_pointers(pb_ty, ptr_depth, pb_const, pb_char)
            if pty is None or (isinstance(pty, PrimType) and pty.name == "void"):
                valid = False
                break
            params.append(
                Param(
                    mult=None,
                    is_mut=False,
                    name=pname,
                    type_expr=pty,
                    span=self.span,
                )
            )
            param_quals.append(frozenset(p_quals))
            pidx += 1
            if self._peek_val() == ",":
                self._adv()
            else:
                break

        # Ensure we advance past the closing `)` cleanly even when skipping an unsupported fn
        depth = 1
        while not self._at_end() and depth > 0:
            v = self._adv()[1]
            if v == "(":
                depth += 1
            elif v == ")":
                depth -= 1

        return (tuple(params), tuple(param_quals)) if valid else None


def _preprocess_c_header(
    header_path: Path,
    *,
    cc: Optional[str],
    include_dirs: Sequence[str],
    defines: Sequence[str],
    span: SourceSpan,
) -> str:
    """Run C preprocessor (`cc -E -dD`) on `header_path`, preserving only non-system lines."""
    compiler = cc
    if not compiler:
        for cand in ("gcc", "clang", "cc"):
            found = shutil.which(cand)
            if found:
                compiler = found
                break
    if not compiler:
        raise ZcError.single(
            code="E0002",
            message="`--cimport-preprocess` requires a C compiler (`gcc`, `clang`, or `cc`) on PATH",
            span=span,
            exit_code=EXIT_CLI_IO,
        )

    base_flags: List[str] = [f"-I{header_path.parent}"]
    for inc in include_dirs:
        base_flags.extend(["-I", str(inc)])
    for d in defines:
        base_flags.append(f"-D{d}")

    cmd = [compiler, "-E", "-dD", *base_flags, str(header_path)]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if proc.returncode != 0:
        err_msg = (proc.stderr or proc.stdout or "").strip()
        raise ZcError.single(
            code="E0002",
            message=f"C preprocessor failed for `cimport` header `{header_path}` (rc={proc.returncode}):\n{err_msg}",
            span=span,
            exit_code=EXIT_CLI_IO,
        )

    linemarker_re = re.compile(r'^#\s+\d+\s+"((?:\\.|[^"\\])*)"(.*)$')
    saw_marker = False
    in_user_file = False
    kept: List[str] = []
    for line in proc.stdout.splitlines():
        if line.startswith("# "):
            lm = linemarker_re.match(line)
            if lm is not None:
                saw_marker = True
                fname = lm.group(1)
                flags = lm.group(2).split()
                in_user_file = (not fname.startswith("<")) and ("3" not in flags)
                continue
        if in_user_file:
            kept.append(line)

    if not saw_marker:
        cmd_p = [compiler, "-E", "-P", *base_flags, str(header_path)]
        proc_p = subprocess.run(cmd_p, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if proc_p.returncode == 0:
            return proc_p.stdout
    return "\n".join(kept) + "\n"


def parse_c_header(
    header_path: Path,
    *,
    include_name: str,
    span: SourceSpan,
    preprocess: bool = False,
    cc: Optional[str] = None,
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
) -> CImportResult:
    """Parse a C11/Zig `.h` header file into ZC AST declarations (`ConstDef`, `StructDef`, `OpaqueDef`, `ExternBlock`)."""
    if preprocess:
        src = _preprocess_c_header(
            header_path,
            cc=cc,
            include_dirs=include_dirs,
            defines=defines,
            span=span,
        )
    else:
        try:
            src = header_path.read_text(encoding="utf-8")
        except OSError as exc:
            raise ZcError.single(
                code="E0002",
                message=f"cannot read C header `{header_path}`: {exc}",
                span=span,
                exit_code=EXIT_CLI_IO,
            ) from exc
    parser = _CHeaderParser(
        src,
        include_name=include_name,
        resolved_path=header_path.resolve(),
        span=span,
    )
    res = parser.parse()
    _CIMPORT_META_BY_HEADER[include_name] = res
    return res


__all__ = [
    "CImportResult",
    "find_cimport_header",
    "find_cimport_header_with_root",
    "lookup_cimport_metadata",
    "parse_c_header",
]
