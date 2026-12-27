"""Kernel-native 64-bit C ABI lifter (`--abi=native64`) for ZC.

Produces clean, tree-shaken GNU C11 (for drop-in Kbuild / `REAL_CC` compilation)
or native64 ZC source directly from the typed `CLiftUnit` AST:

- Preserves 64-bit native C pointers (`T*`, `const T*`, function pointers).
- Preserves exact unprefixed C symbol names for exported/public functions.
- Preserves exact `struct`/`union`/bitfields/`va_list` C ABI layout.
- Preserves `EXPORT_SYMBOL*`, `NOKPROBE_SYMBOL`, and `#[link_section(...)]`.
- Preserves `__asm__ volatile` and `asm goto` verbatim from source spans.
- Zero private `ZcMmuArena _m` parameter.
- Zero Python floats and zero true-division operators (`/`).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
from typing import Dict, List, Optional, Sequence, Set, Tuple

from zclang.c_lift_ast import (
    CAddrOfLabel,
    CAlignof,
    CArrayNode,
    CAsmStmt,
    CAssign,
    CBaseTypeNode,
    CBinOp,
    CBlock,
    CBreak,
    CBuiltinChooseExpr,
    CBuiltinTypesCompatible,
    CCall,
    CCase,
    CCast,
    CCharLit,
    CComma,
    CContinue,
    CDoWhile,
    CEmptyStmt,
    CEnumDecl,
    CExpr,
    CExprStmt,
    CField,
    CFloatLit,
    CFor,
    CFuncDecl,
    CFuncNode,
    CGlobalVar,
    CGoto,
    CGotoExpr,
    CIdent,
    CIf,
    CIndex,
    CInitList,
    CIntLit,
    CLabel,
    CLiftUnit,
    CMember,
    COffsetof,
    CParam,
    CPtrNode,
    CReturn,
    CSpan,
    CSizeof,
    CStmt,
    CStmtExpr,
    CStrLit,
    CStructDecl,
    CSwitch,
    CTernary,
    CType,
    CTypedefDecl,
    CUnaryOp,
    CUnionDecl,
    CVarDecl,
    CWhile,
)
from zclang.c_lift_flat import (
    CLiftError,
    _LINK_SECTION_RE,
    prune_dead_static_inlines,
    prune_dead_static_inlines_with_stats,
)
from zclang.c_lift_parser import parse_c_file, parse_c_source

_DIRECTIVE_RE = re.compile(
    r"\b(EXPORT_SYMBOL_NS_GPL|EXPORT_SYMBOL_NS|EXPORT_SYMBOL_GPL|EXPORT_SYMBOL|NOKPROBE_SYMBOL)\s*\(\s*([^)]*?)\s*\)\s*;"
)
_DEFINE_DIRECTIVE_RE = re.compile(
    r"^\s*#\s*define\s+(EXPORT_SYMBOL_NS_GPL|EXPORT_SYMBOL_NS|EXPORT_SYMBOL_GPL|EXPORT_SYMBOL|NOKPROBE_SYMBOL)\b.*$",
    re.MULTILINE,
)

_PRIM_C_TYPE: Dict[str, str] = {
    "void": "void",
    "bool": "_Bool",
    "i8": "signed char",
    "u8": "unsigned char",
    "i16": "short",
    "u16": "unsigned short",
    "i32": "int",
    "u32": "unsigned int",
    "i64": "long",
    "u64": "unsigned long",
    "i128": "__int128",
    "u128": "unsigned __int128",
    "usize": "unsigned long",
    "isize": "long",
    "f32": "float",
    "f64": "double",
}

_PRIM_ZC_TYPE: Dict[str, str] = {
    "void": "void",
    "bool": "bool",
    "i8": "i8",
    "u8": "u8",
    "i16": "i16",
    "u16": "u16",
    "i32": "i32",
    "u32": "u32",
    "i64": "i64",
    "u64": "u64",
    "i128": "i128",
    "u128": "u128",
    "usize": "u64",
    "isize": "i64",
    "f32": "f32",
    "f64": "f64",
}

_BINOP_PREC: Dict[str, int] = {
    "||": 1,
    "&&": 2,
    "|": 3,
    "^": 4,
    "&": 5,
    "==": 6,
    "!=": 6,
    "<": 7,
    "<=": 7,
    ">": 7,
    ">=": 7,
    "<<": 8,
    ">>": 8,
    "+": 9,
    "-": 9,
    "*": 10,
    "/": 10,
    "%": 10,
}


def _strip_comments_and_strings(src: str) -> str:
    """Replace comments and string/char literals with spaces while preserving line layout."""
    out: List[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "/":
            out.append("  ")
            i += 2
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == "/" and nxt == "*":
            out.append("  ")
            i += 2
            while i < n:
                if src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    out.append("  ")
                    i += 2
                    break
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
        elif ch in ('"', "'"):
            quote = ch
            out.append(" ")
            i += 1
            while i < n:
                c = src[i]
                if c == "\\":
                    out.append(" ")
                    i += 1
                    if i < n:
                        out.append("\n" if src[i] == "\n" else " ")
                        i += 1
                    continue
                out.append("\n" if c == "\n" else " ")
                i += 1
                if c == quote:
                    break
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _extract_kernel_directives(source: str) -> Tuple[List[str], List[Tuple[str, str]]]:
    """Extract top-level `#define EXPORT_SYMBOL*`/`NOKPROBE_SYMBOL` and call directives."""
    if not source:
        return [], []
    defines = [m.group(0).rstrip() for m in _DEFINE_DIRECTIVE_RE.finditer(source)]
    cleaned = _strip_comments_and_strings(source)
    directives: List[Tuple[str, str]] = []
    for m in _DIRECTIVE_RE.finditer(cleaned):
        # Skip matches that sit inside a `#define` line itself.
        line_start = cleaned.rfind("\n", 0, m.start()) + 1
        line_prefix = cleaned[line_start : m.start()].lstrip()
        if line_prefix.startswith("#"):
            continue
        directives.append((m.group(1), m.group(2).strip()))
    return defines, directives


_PRESERVED_ATTR_NAMES: frozenset[str] = frozenset({
    "packed",
    "aligned",
    "noreturn",
    "always_inline",
    "noinline",
    "cleanup",
    "section",
    "unused",
    "may_alias",
})

_ATTR_KW_RE = re.compile(r"\b(?:__attribute__|__attribute)\s*\(\s*\(")


def _canon_attr_name(raw_name: str) -> str:
    s = raw_name.strip()
    if len(s) >= 4 and s.startswith("__") and s.endswith("__"):
        s = s[2:-2]
    return s


def _split_top_level_commas(text: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    in_str: Optional[str] = None
    start = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if in_str is not None:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == in_str:
                in_str = None
        elif ch in ('"', "'"):
            in_str = ch
        elif ch == "(":
            depth += 1
        elif ch == ")" and depth > 0:
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append(text[start:i].strip())
            start = i + 1
        i += 1
    tail = text[start:].strip()
    if tail:
        parts.append(tail)
    return parts


def _extract_gcc_attrs_from_text(text: str) -> List[str]:
    """Extract preserved GCC/kernel attributes from `__attribute__((...))` groups in `text`."""
    if not text or "__attribute" not in text:
        return []
    found: List[str] = []
    seen: Set[str] = set()
    cleaned = text
    n = len(cleaned)
    pos = 0
    while pos < n:
        m = _ATTR_KW_RE.search(cleaned, pos)
        if m is None:
            break
        i = m.end()
        depth = 2
        in_str: Optional[str] = None
        while i < n and depth > 0:
            ch = cleaned[i]
            if in_str is not None:
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == in_str:
                    in_str = None
            elif ch in ('"', "'"):
                in_str = ch
            elif ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            i += 1
        if depth == 0:
            inner = cleaned[m.end() : i - 2].strip()
            for item in _split_top_level_commas(inner):
                if not item:
                    continue
                paren = item.find("(")
                raw_name = item[:paren] if paren != -1 else item
                cname = _canon_attr_name(raw_name)
                if cname in _PRESERVED_ATTR_NAMES:
                    norm = f"{cname}{item[paren:]}" if paren != -1 else cname
                    if norm not in seen:
                        seen.add(norm)
                        found.append(norm)
        pos = i
    return found


def _format_attr_list(attrs: Sequence[str]) -> str:
    if not attrs:
        return ""
    return f"__attribute__(({', '.join(attrs)}))"


def _extract_span_text(lines: Sequence[str], span: CSpan) -> Optional[str]:
    if not lines or span.line < 1 or span.end_line < span.line or span.end_line > len(lines):
        return None
    if span.line == span.end_line:
        ln = lines[span.line - 1]
        c0 = max(0, span.col - 1)
        c1 = min(len(ln), span.end_col - 1)
        if c1 <= c0:
            return None
        return ln[c0:c1]
    parts: List[str] = []
    first = lines[span.line - 1]
    parts.append(first[max(0, span.col - 1) :])
    for idx in range(span.line, span.end_line - 1):
        parts.append(lines[idx])
    last = lines[span.end_line - 1]
    parts.append(last[: max(0, span.end_col - 1)])
    return "\n".join(parts)


def _text_is_ptr_to_array(text: Optional[str], name: str = "") -> bool:
    """Return True if raw C declarator text represents a pointer-to-array `(*name)[N]` or `(*)[N]`."""
    if not text:
        return False
    if name:
        pat = re.compile(r"\(\s*\*[^)]*\b" + re.escape(name) + r"\s*\)\s*\[")
        return pat.search(text) is not None
    pat = re.compile(r"\(\s*\*[^)]*\)\s*\[")
    return pat.search(text) is not None


def _escape_c_string(val: str) -> str:
    out: List[str] = []
    for ch in val:
        code = ord(ch)
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif code == 0:
            out.append("\\0")
        elif 32 <= code <= 126:
            out.append(ch)
        else:
            out.append(f"\\x{code:02x}")
    return "".join(out)


def _validate_link_section(sec: str, filename: str) -> str:
    if not sec:
        return ""
    if not _LINK_SECTION_RE.match(sec):
        raise CLiftError(f"invalid link_section `{sec}`", filename=filename)
    return sec


def _format_c_base_type(ty: CType, *, expr_fn=None, inline_attrs: Sequence[str] = ()) -> str:
    """Format the non-pointer, non-array base specifier of a CType."""
    quals: List[str] = []
    if ty.is_const:
        quals.append("const")
    if ty.is_volatile:
        quals.append("volatile")

    c_name = (ty.c_name or "").strip()
    if ty.kind == "typeof" and ty.typeof_expr is not None:
        inner = expr_fn(ty.typeof_expr) if expr_fn is not None else (
            ty.typeof_expr.name if isinstance(ty.typeof_expr, CIdent) else "0"
        )
        return " ".join(quals + [f"__typeof__({inner})"])

    if c_name in ("va_list", "__builtin_va_list"):
        return (" ".join(quals + ["__builtin_va_list"])).strip()

    attr_s = f" {_format_attr_list(inline_attrs)}" if inline_attrs else ""
    if ty.kind == "struct":
        if (ty.name or "") == "__auto_type" or c_name == "__auto_type":
            return " ".join(quals + ["__auto_type"])
        if ty.inline_fields:
            inner = " ".join(_format_c_field(f, expr_fn=expr_fn) for f in ty.inline_fields)
            base = f"struct{attr_s} {{ {inner} }}"
        elif ty.name:
            base = f"struct {ty.name}"
        else:
            base = f"struct{attr_s} {{ }}"
    elif ty.kind == "union":
        if ty.inline_fields:
            inner = " ".join(_format_c_field(f, expr_fn=expr_fn) for f in ty.inline_fields)
            base = f"union{attr_s} {{ {inner} }}"
        elif ty.name:
            base = f"union {ty.name}"
        else:
            base = f"union{attr_s} {{ }}"
    elif ty.kind == "enum":
        base = f"enum {ty.name}" if ty.name else "int"
    elif ty.kind == "fn_ptr":
        ret_t = ty.ret if ty.ret is not None else CType.prim("void")
        base = _format_c_base_type(ret_t, expr_fn=expr_fn)
    elif ty.kind in _PRIM_C_TYPE:
        # Preserve exact `char` vs `signed char` / `unsigned char` when available
        if ty.kind in ("i8", "u8") and c_name == "char":
            base = "char"
        elif ty.kind in ("i64", "u64") and "long long" in c_name:
            base = "unsigned long long" if ty.kind == "u64" else "long long"
        else:
            base = _PRIM_C_TYPE[ty.kind]
    elif c_name:
        base = c_name
    else:
        base = "long"

    return " ".join(quals + [base])


def _format_c_ptr_stars(ty: CType) -> str:
    """Format pointer indirection stars with per-level `const`/`volatile`/`restrict` qualifiers."""
    parts: List[str] = []
    # Outer pointers first (closest to declarator on the right).
    depth = ty.ptr_depth
    for idx in range(depth - 1, -1, -1):
        p = "*"
        if idx < len(ty.ptr_const) and ty.ptr_const[idx]:
            p += " const"
        if idx < len(ty.ptr_volatile) and ty.ptr_volatile[idx]:
            p += " volatile"
        if idx < len(ty.ptr_restrict) and ty.ptr_restrict[idx]:
            p += " __restrict"
        parts.append(p)
    return " ".join(parts)


def _format_c_base_node(
    node: CBaseTypeNode,
    *,
    inline_fields: Tuple[CField, ...] = (),
    expr_fn=None,
    inline_attrs: Sequence[str] = (),
) -> str:
    quals: List[str] = []
    if node.is_const:
        quals.append("const")
    if node.is_volatile:
        quals.append("volatile")
    c_name = (node.c_name or "").strip()
    if node.kind == "typeof" and node.typeof_expr is not None:
        inner = expr_fn(node.typeof_expr) if expr_fn is not None else (
            node.typeof_expr.name if isinstance(node.typeof_expr, CIdent) else "0"
        )
        return " ".join(quals + [f"__typeof__({inner})"])
    if c_name in ("va_list", "__builtin_va_list"):
        return (" ".join(quals + ["__builtin_va_list"])).strip()
    attr_s = f" {_format_attr_list(inline_attrs)}" if inline_attrs else ""
    if node.kind == "struct":
        if (node.name or "") == "__auto_type" or c_name == "__auto_type":
            return " ".join(quals + ["__auto_type"])
        if inline_fields:
            inner = " ".join(_format_c_field(f, expr_fn=expr_fn) for f in inline_fields)
            base = f"struct{attr_s} {{ {inner} }}"
        elif node.name:
            base = f"struct {node.name}"
        else:
            base = f"struct{attr_s} {{ }}"
    elif node.kind == "union":
        if inline_fields:
            inner = " ".join(_format_c_field(f, expr_fn=expr_fn) for f in inline_fields)
            base = f"union{attr_s} {{ {inner} }}"
        elif node.name:
            base = f"union {node.name}"
        else:
            base = f"union{attr_s} {{ }}"
    elif node.kind == "enum":
        base = f"enum {node.name}" if node.name else "int"
    elif node.kind in _PRIM_C_TYPE:
        if node.kind in ("i8", "u8") and c_name == "char":
            base = "char"
        elif node.kind in ("i64", "u64") and "long long" in c_name:
            base = "unsigned long long" if node.kind == "u64" else "long long"
        else:
            base = _PRIM_C_TYPE[node.kind]
    elif c_name:
        base = c_name
    else:
        base = "long"
    return " ".join(quals + [base])


def _format_c_decl_node(
    node,
    decl: str,
    *,
    parent_is_ptr: bool = False,
    typedef_names: Optional[Set[str]] = None,
    inline_fields: Tuple[CField, ...] = (),
    expr_fn=None,
    inline_attrs: Sequence[str] = (),
) -> str:
    if isinstance(node, CBaseTypeNode):
        base = _format_c_base_node(
            node, inline_fields=inline_fields, expr_fn=expr_fn, inline_attrs=inline_attrs
        )
        return f"{base} {decl}".strip() if decl else base
    if isinstance(node, CPtrNode):
        p = "*"
        if node.is_const:
            p += " const"
        if node.is_volatile:
            p += " volatile"
        if node.is_restrict:
            p += " __restrict"
        sep = " " if (decl and (p[-1].isalnum() or p[-1] == "_") and not decl.startswith("(")) else ""
        new_decl = f"{p}{sep}{decl}"
        return _format_c_decl_node(
            node.inner,
            new_decl,
            parent_is_ptr=True,
            typedef_names=typedef_names,
            inline_fields=inline_fields,
            expr_fn=expr_fn,
            inline_attrs=inline_attrs,
        )
    if isinstance(node, CArrayNode):
        dim_s = "[]" if node.length is None else f"[{node.length}]"
        if parent_is_ptr and decl:
            new_decl = f"({decl}){dim_s}"
        else:
            new_decl = f"{decl}{dim_s}"
        return _format_c_decl_node(
            node.inner,
            new_decl,
            parent_is_ptr=False,
            typedef_names=typedef_names,
            inline_fields=inline_fields,
            expr_fn=expr_fn,
            inline_attrs=inline_attrs,
        )
    if isinstance(node, CFuncNode):
        param_strs = [
            _format_c_decl(p, "", typedef_names=typedef_names, expr_fn=expr_fn)
            for p in node.params
        ]
        if node.is_variadic:
            param_strs.append("...")
        elif not param_strs:
            param_strs.append("void")
        if parent_is_ptr and decl:
            new_decl = f"({decl})({', '.join(param_strs)})"
        else:
            new_decl = f"{decl}({', '.join(param_strs)})"
        return _format_c_decl_node(
            node.ret,
            new_decl,
            parent_is_ptr=False,
            typedef_names=typedef_names,
            inline_fields=inline_fields,
            expr_fn=expr_fn,
            inline_attrs=inline_attrs,
        )
    return decl


def _format_c_array_suffix(dims: Tuple[Optional[int], ...]) -> str:
    # In C only the outermost (leftmost) dimension may be incomplete.
    if len(dims) > 1 and dims[-1] is None and dims[0] is not None:
        dims = tuple(reversed(dims))
    parts: List[str] = []
    for d in dims:
        parts.append("[]" if d is None else f"[{d}]")
    return "".join(parts)


def _format_c_decl(
    ty: CType,
    name: str = "",
    *,
    typedef_names: Optional[Set[str]] = None,
    expr_fn=None,
    is_ptr_to_array: bool = False,
    inline_attrs: Sequence[str] = (),
) -> str:
    """Format a full C11 declarator (`T name`, `T (*fp)(...)`, `T (*tab)[N]`, `T arr[N]`, etc.)."""
    # Preserve typedef'd `va_list` / `__builtin_va_list` cleanly.
    if (ty.c_name or "").strip() in ("va_list", "__builtin_va_list") and ty.ptr_depth <= 1 and not ty.array_dims:
        base = "__builtin_va_list"
        if ty.is_const:
            base = f"const {base}"
        return f"{base} {name}".strip()

    if ty.declarator is not None:
        return _format_c_decl_node(
            ty.declarator,
            name,
            parent_is_ptr=False,
            typedef_names=typedef_names,
            inline_fields=ty.inline_fields,
            expr_fn=expr_fn,
            inline_attrs=inline_attrs,
        )

    if ty.kind == "fn_ptr":
        ret_t = ty.ret if ty.ret is not None else CType.prim("void")
        param_strs = [
            _format_c_decl(p, "", typedef_names=typedef_names, expr_fn=expr_fn)
            for p in ty.params
        ]
        if ty.is_variadic:
            param_strs.append("...")
        elif not param_strs:
            param_strs.append("void")
        arr_suf = _format_c_array_suffix(ty.array_dims)
        stars = "*" * max(1, ty.ptr_depth)
        inner = f"({stars}{name}{arr_suf})" if name or arr_suf else f"({stars})"
        return _format_c_decl(
            ret_t,
            f"{inner}({', '.join(param_strs)})",
            typedef_names=typedef_names,
            expr_fn=expr_fn,
        )

    base = _format_c_base_type(ty, expr_fn=expr_fn, inline_attrs=inline_attrs)
    stars = _format_c_ptr_stars(ty)
    arr_suf = _format_c_array_suffix(ty.array_dims)
    if stars:
        sep = " " if (name and (stars[-1].isalnum() or stars[-1] == "_")) else ""
        if arr_suf and is_ptr_to_array:
            decl = f"({stars}{sep}{name}){arr_suf}"
        else:
            decl = f"{stars}{sep}{name}{arr_suf}" if name or arr_suf else stars
        return f"{base} {decl}".strip()
    if name:
        return f"{base} {name}{arr_suf}"
    return f"{base}{arr_suf}".strip()


def _split_inline_struct_attrs(ty: CType, attrs: Sequence[str]) -> Tuple[List[str], List[str]]:
    """Split `packed` onto inline anonymous struct/union specifiers instead of pointer variables."""
    if ty.kind in ("struct", "union") and ty.inline_fields and ty.ptr_depth > 0:
        inline_a: List[str] = []
        var_a: List[str] = []
        for a in attrs:
            paren = a.find("(")
            aname = a[:paren] if paren != -1 else a
            if aname == "packed":
                inline_a.append(a)
            else:
                var_a.append(a)
        return inline_a, var_a
    return [], list(attrs)


def _format_c_field(f: CField, *, expr_fn=None, is_ptr_to_array: bool = False, attrs: Sequence[str] = ()) -> str:
    inline_a, var_a = _split_inline_struct_attrs(f.type, attrs)
    attr_s = f" {_format_attr_list(var_a)}" if var_a else ""
    if f.bitfield_width is not None:
        base = _format_c_decl(f.type, f.name, expr_fn=expr_fn, is_ptr_to_array=is_ptr_to_array, inline_attrs=inline_a)
        if not f.name:
            return f"{base} : {f.bitfield_width}{attr_s};"
        return f"{base} : {f.bitfield_width}{attr_s};"
    if f.is_anonymous and not f.name:
        return f"{_format_c_decl(f.type, '', expr_fn=expr_fn, is_ptr_to_array=is_ptr_to_array, inline_attrs=inline_a)}{attr_s};"
    return f"{_format_c_decl(f.type, f.name, expr_fn=expr_fn, is_ptr_to_array=is_ptr_to_array, inline_attrs=inline_a)}{attr_s};"


def _collect_by_value_deps(
    ty: CType,
    struct_names: Set[str],
    union_names: Set[str],
    typedef_names: Set[str],
    out: List[Tuple[str, str]],
) -> None:
    """Collect (kind, name) type definitions required as complete types for `ty`."""
    if ty.kind == "fn_ptr" or ty.ptr_depth > 0:
        return
    if ty.inline_fields:
        for f in ty.inline_fields:
            _collect_by_value_deps(f.type, struct_names, union_names, typedef_names, out)
        return
    if ty.kind == "struct" and ty.name and ty.name in struct_names:
        out.append(("struct", ty.name))
    elif ty.kind == "union" and ty.name and ty.name in union_names:
        out.append(("union", ty.name))
    c_name = (ty.c_name or "").strip()
    if c_name and c_name in typedef_names:
        out.append(("typedef", c_name))


def _toposort_type_decls(
    structs: Sequence[CStructDecl],
    unions: Sequence[CUnionDecl],
    typedefs: Sequence[CTypedefDecl],
) -> List[Tuple[str, object]]:
    """Topologically order struct/union definitions and typedefs for by-value C completeness."""
    nodes: Dict[Tuple[str, str], object] = {}
    order: List[Tuple[str, str]] = []
    struct_names: Set[str] = set()
    union_names: Set[str] = set()
    typedef_names: Set[str] = set()

    for sd in structs:
        if sd.is_forward or not sd.name:
            continue
        key = ("struct", sd.name)
        if key not in nodes:
            nodes[key] = sd
            order.append(key)
            struct_names.add(sd.name)
    for ud in unions:
        if ud.is_forward or not ud.name:
            continue
        key = ("union", ud.name)
        if key not in nodes:
            nodes[key] = ud
            order.append(key)
            union_names.add(ud.name)
    for td in typedefs:
        if td.name in ("va_list", "__builtin_va_list"):
            continue
        key = ("typedef", td.name)
        if key not in nodes:
            nodes[key] = td
            order.append(key)
            typedef_names.add(td.name)

    deps: Dict[Tuple[str, str], List[Tuple[str, str]]] = {}
    for key in order:
        kind, _nm = key
        decl = nodes[key]
        dlist: List[Tuple[str, str]] = []
        if kind in ("struct", "union"):
            for f in decl.fields:  # type: ignore[attr-defined]
                _collect_by_value_deps(f.type, struct_names, union_names, typedef_names, dlist)
        elif kind == "typedef":
            _collect_by_value_deps(decl.target, struct_names, union_names, typedef_names, dlist)  # type: ignore[attr-defined]
        deps[key] = [d for d in dlist if d in nodes and d != key]

    visited: Set[Tuple[str, str]] = set()
    visiting: Set[Tuple[str, str]] = set()
    result: List[Tuple[str, object]] = []

    def _visit(k: Tuple[str, str]) -> None:
        if k in visited or k in visiting:
            return
        visiting.add(k)
        for dep in deps.get(k, ()):
            _visit(dep)
        visiting.discard(k)
        visited.add(k)
        result.append((k[0], nodes[k]))

    for key in order:
        _visit(key)
    return result


class Native64CEmitter:
    """Emit GNU C11 (`-std=gnu11 -O2 -Wall -Wextra -Werror` clean) with native 64-bit ABI."""

    def __init__(self, unit: CLiftUnit, *, source: str = "") -> None:
        self.unit = unit
        self.source = source
        self.source_lines = source.splitlines() if source else []
        self.typedef_names: Set[str] = {td.name for td in unit.typedefs}
        self.defines, self.directives = _extract_kernel_directives(source)

    def _span_text(self, span: CSpan) -> Optional[str]:
        return _extract_span_text(self.source_lines, span)

    def _span_is_ptr_to_array(self, span: CSpan, name: str = "") -> bool:
        return _text_is_ptr_to_array(self._span_text(span), name)

    def _span_attrs(self, span: CSpan) -> List[str]:
        txt = self._span_text(span)
        if not txt:
            return []
        return _extract_gcc_attrs_from_text(txt)

    def _dedup_attrs(self, attrs: Sequence[str], *, skip_names: Set[str] = frozenset()) -> List[str]:
        out: List[str] = []
        seen: Set[str] = set()
        for a in attrs:
            paren = a.find("(")
            aname = a[:paren] if paren != -1 else a
            if aname in skip_names:
                continue
            if a not in seen:
                seen.add(a)
                out.append(a)
        return out

    def _leading_attrs_before(self, span: CSpan) -> List[str]:
        """Scan text immediately preceding `span` on the same line (and up to 2 prior lines) for leading attrs."""
        if not self.source_lines or span.line < 1 or span.line > len(self.source_lines):
            return []
        chunks: List[str] = []
        start_ln = max(1, span.line - 2)
        for ln_no in range(start_ln, span.line):
            ln_txt = self.source_lines[ln_no - 1]
            if ";" in ln_txt or "}" in ln_txt:
                cut = max(ln_txt.rfind(";"), ln_txt.rfind("}"))
                chunks = [ln_txt[cut + 1 :]]
            else:
                chunks.append(ln_txt)
        cur_ln = self.source_lines[span.line - 1]
        prefix = cur_ln[: max(0, span.col - 1)]
        if ";" in prefix or "}" in prefix:
            cut = max(prefix.rfind(";"), prefix.rfind("}"))
            chunks = [prefix[cut + 1 :]]
        else:
            chunks.append(prefix)
        return _extract_gcc_attrs_from_text(" ".join(chunks))

    def _struct_or_union_attrs(self, decl_span: CSpan, kw: str) -> List[str]:
        """Extract preserved attributes from a struct/union header (before `{`) or trailing after `}`."""
        attrs: List[str] = []
        txt = self._span_text(decl_span)
        if txt:
            brace = txt.find("{")
            if brace != -1:
                attrs.extend(_extract_gcc_attrs_from_text(txt[:brace]))
            rbrace = txt.rfind("}")
            if rbrace != -1 and rbrace + 1 < len(txt):
                attrs.extend(_extract_gcc_attrs_from_text(txt[rbrace + 1 :]))
        if self.source_lines and 1 <= decl_span.end_line <= len(self.source_lines):
            end_ln = self.source_lines[decl_span.end_line - 1]
            after = end_ln[max(0, decl_span.end_col - 1) :]
            semi = after.find(";")
            if semi != -1:
                attrs.extend(_extract_gcc_attrs_from_text(after[:semi]))
        _ = kw
        return self._dedup_attrs(attrs)

    def _func_attrs(self, fn: CFuncDecl) -> List[str]:
        """Extract preserved GCC/kernel attributes on a function declaration/definition."""
        attrs: List[str] = []
        attrs.extend(self._leading_attrs_before(fn.span))
        txt = self._span_text(fn.span)
        if txt:
            sig_end = txt.find("{")
            header = txt[:sig_end] if sig_end != -1 else txt
            # Locate the parameter list `(` immediately after `fn.name` so attributes
            # before the name (e.g. `__attribute__((always_inline))`) are preserved
            # while attributes inside the parameter list don't leak onto the function.
            name_m = re.search(r"\b" + re.escape(fn.name) + r"\s*\(", header)
            p_open = name_m.end() - 1 if name_m is not None else -1
            if p_open != -1:
                depth = 0
                p_close = -1
                for idx in range(p_open, len(header)):
                    ch = header[idx]
                    if ch == "(":
                        depth += 1
                    elif ch == ")":
                        depth -= 1
                        if depth == 0:
                            p_close = idx
                            break
                if p_close != -1:
                    header_no_params = header[:p_open] + " " + header[p_close + 1 :]
                else:
                    header_no_params = header[:p_open]
            else:
                header_no_params = header
            attrs.extend(_extract_gcc_attrs_from_text(header_no_params))
        return self._dedup_attrs(attrs)

    def _emit_struct_field(self, f: CField) -> str:
        is_pta = self._span_is_ptr_to_array(f.span, f.name)
        f_attrs = self._dedup_attrs(self._span_attrs(f.span))
        return _format_c_field(f, expr_fn=self._emit_expr, is_ptr_to_array=is_pta, attrs=f_attrs)

    def emit(self) -> str:
        lines: List[str] = []
        lines.append("/* Generated by zclang.c_lift_native64 (--abi=native64) */")
        for inc in self.unit.includes:
            inc_s = inc.strip()
            if inc_s.startswith("<") or inc_s.startswith('"'):
                lines.append(f"#include {inc_s}")
            else:
                lines.append(f"#include <{inc_s}>")
        if self.unit.includes:
            lines.append("")

        for dline in self.defines:
            lines.append(dline)
        if self.defines:
            lines.append("")

        # Forward declarations for all structs and unions
        fwd_seen: Set[Tuple[str, str]] = set()
        for sd in self.unit.structs:
            if sd.name and ("struct", sd.name) not in fwd_seen:
                fwd_seen.add(("struct", sd.name))
                lines.append(f"struct {sd.name};")
        for ud in self.unit.unions:
            if ud.name and ("union", ud.name) not in fwd_seen:
                fwd_seen.add(("union", ud.name))
                lines.append(f"union {ud.name};")
        if fwd_seen:
            lines.append("")

        # Enums
        for ed in self.unit.enums:
            if not ed.items:
                continue
            head = f"enum {ed.name} {{" if ed.name else "enum {"
            body_parts: List[str] = []
            for item in ed.items:
                if item.value is not None:
                    body_parts.append(f"    {item.name} = {self._emit_expr(item.value)}")
                elif item.resolved_value is not None:
                    body_parts.append(f"    {item.name} = {item.resolved_value}")
                else:
                    body_parts.append(f"    {item.name}")
            lines.append(head)
            lines.append(",\n".join(body_parts))
            lines.append("};")
            lines.append("")

        # Topologically ordered typedefs, structs, and unions so every by-value
        # member or array-typedef target is a complete type before its consumer.
        ordered_types = _toposort_type_decls(self.unit.structs, self.unit.unions, self.unit.typedefs)
        for kind, decl in ordered_types:
            if kind == "typedef":
                td = decl  # type: ignore[assignment]
                td_pta = self._span_is_ptr_to_array(td.span, td.name)
                td_attrs = self._dedup_attrs(self._span_attrs(td.span))
                attr_s = f" {_format_attr_list(td_attrs)}" if td_attrs else ""
                lines.append(
                    f"typedef {_format_c_decl(td.target, td.name, typedef_names=self.typedef_names, expr_fn=self._emit_expr, is_ptr_to_array=td_pta)}{attr_s};"
                )
                lines.append("")
            elif kind == "struct":
                sd = decl  # type: ignore[assignment]
                s_attrs = self._struct_or_union_attrs(sd.span, "struct")
                attr_s = f" {_format_attr_list(s_attrs)}" if s_attrs else ""
                lines.append(f"struct{attr_s} {sd.name} {{")
                for f in sd.fields:
                    lines.append(f"    {self._emit_struct_field(f)}")
                lines.append("};")
                lines.append("")
            elif kind == "union":
                ud = decl  # type: ignore[assignment]
                u_attrs = self._struct_or_union_attrs(ud.span, "union")
                attr_s = f" {_format_attr_list(u_attrs)}" if u_attrs else ""
                lines.append(f"union{attr_s} {ud.name} {{")
                for f in ud.fields:
                    lines.append(f"    {self._emit_struct_field(f)}")
                lines.append("};")
                lines.append("")

        # Function prototypes BEFORE globals so `extern __typeof__(fn) fn;` sees `fn`.
        emitted_protos: Set[str] = set()
        for fn in self.unit.functions:
            if fn.name in emitted_protos:
                continue
            emitted_protos.add(fn.name)
            lines.append(self._emit_func_sig(fn) + ";")
        if emitted_protos:
            lines.append("")

        # Globals
        for gv in self.unit.globals:
            lines.append(self._emit_global(gv))
        if self.unit.globals:
            lines.append("")

        # Function definitions
        for fn in self.unit.functions:
            if fn.body is None:
                continue
            lines.append(self._emit_func_sig(fn))
            lines.extend(self._emit_block(fn.body, indent=0))
            lines.append("")

        # Preserved kernel export / kprobe directives (only when defined or included in source)
        if self.directives and (self.defines or any("linux/export.h" in inc or "linux/kprobes.h" in inc for inc in self.unit.includes)):
            defined_macros = {
                m.group(1) for m in _DEFINE_DIRECTIVE_RE.finditer(self.source)
            }
            for macro_name, arg in self.directives:
                if (
                    macro_name in defined_macros
                    or any("linux/export.h" in inc for inc in self.unit.includes)
                    or any("linux/kprobes.h" in inc for inc in self.unit.includes)
                ):
                    lines.append(f"{macro_name}({arg});")

        return "\n".join(lines).rstrip() + "\n"

    def _emit_global(self, gv: CGlobalVar) -> str:
        parts: List[str] = []
        asm_reg = getattr(gv, "asm_reg", None) or ""
        if asm_reg:
            parts.append("register")
        elif gv.is_extern:
            parts.append("extern")
        elif gv.is_static:
            parts.append("static")
        sec = _validate_link_section(getattr(gv, "link_section", "") or "", self.unit.filename)
        skip_names: Set[str] = set()
        if sec:
            parts.append(f'__attribute__((section("{sec}")))')
            skip_names.add("section")
        if gv.is_static and (
            sec
            or gv.name.startswith("__UNIQUE_ID_")
            or gv.name.startswith("__kstrtab_")
            or gv.name.startswith("__ksymtab_")
            or gv.name.startswith("___ksymtab")
        ):
            parts.append("__attribute__((unused))")
            skip_names.add("unused")
        gv_attrs = self._dedup_attrs(self._span_attrs(gv.span), skip_names=skip_names)
        gv_inline_attrs, gv_var_attrs = _split_inline_struct_attrs(gv.type, gv_attrs)
        if gv_var_attrs:
            parts.append(_format_attr_list(gv_var_attrs))
        is_pta = self._span_is_ptr_to_array(gv.span, gv.name)
        decl = _format_c_decl(
            gv.type,
            gv.name,
            typedef_names=self.typedef_names,
            expr_fn=self._emit_expr,
            is_ptr_to_array=is_pta,
            inline_attrs=gv_inline_attrs,
        )
        prefix = " ".join(parts)
        stmt = f"{prefix} {decl}".strip()
        if asm_reg:
            reg_clean = _escape_c_string(str(asm_reg))
            stmt += f' __asm__("{reg_clean}")'
        elif gv.init is not None:
            stmt += f" = {self._emit_expr(gv.init)}"
        return stmt + ";"

    def _emit_func_sig(self, fn: CFuncDecl) -> str:
        quals: List[str] = []
        if fn.is_inline and fn.is_extern and not fn.is_static:
            # Header `extern inline` (e.g. Linux <asm/irqflags.h> native_save_fl)
            # uses GNU inline semantics and must NOT emit an external strong symbol
            # under -std=gnu11.
            quals.append("static")
            quals.append("inline")
        else:
            if fn.is_extern:
                quals.append("extern")
            elif fn.is_static:
                quals.append("static")
            if fn.is_inline:
                quals.append("inline")
        sec = _validate_link_section(getattr(fn, "link_section", "") or "", self.unit.filename)
        skip_names: Set[str] = set()
        if sec:
            quals.append(f'__attribute__((section("{sec}")))')
            skip_names.add("section")
        fn_attrs = self._dedup_attrs(self._func_attrs(fn), skip_names=skip_names)
        if fn_attrs:
            quals.append(_format_attr_list(fn_attrs))
        param_strs: List[str] = []
        for p in fn.params:
            p_pta = self._span_is_ptr_to_array(p.span, p.name)
            p_attrs = self._dedup_attrs(self._span_attrs(p.span))
            p_decl = _format_c_decl(
                p.type,
                p.name,
                typedef_names=self.typedef_names,
                expr_fn=self._emit_expr,
                is_ptr_to_array=p_pta,
            )
            if p_attrs:
                p_decl = f"{p_decl} {_format_attr_list(p_attrs)}"
            param_strs.append(p_decl)
        if fn.is_variadic:
            param_strs.append("...")
        elif not param_strs:
            param_strs.append("void")
        ret_ty = fn.ret_type
        if ret_ty.declarator is not None:
            sig = _format_c_decl(
                ret_ty,
                f"{fn.name}({', '.join(param_strs)})",
                typedef_names=self.typedef_names,
                expr_fn=self._emit_expr,
            )
        elif ret_ty.array_dims:
            arr_suf = _format_c_array_suffix(ret_ty.array_dims)
            if ret_ty.ptr_depth > 0:
                from dataclasses import replace as _dc_replace
                elem_ty = _dc_replace(
                    ret_ty,
                    ptr_depth=ret_ty.ptr_depth - 1,
                    ptr_const=ret_ty.ptr_const[1:] if ret_ty.ptr_const else (),
                    ptr_restrict=ret_ty.ptr_restrict[1:] if ret_ty.ptr_restrict else (),
                    array_dims=(),
                )
                sig = _format_c_decl(
                    elem_ty,
                    f"(*{fn.name}({', '.join(param_strs)})){arr_suf}",
                    typedef_names=self.typedef_names,
                    expr_fn=self._emit_expr,
                )
            else:
                from dataclasses import replace as _dc_replace
                elem_ty = _dc_replace(ret_ty, array_dims=())
                sig = _format_c_decl(
                    elem_ty,
                    f"(*{fn.name}({', '.join(param_strs)})){arr_suf}",
                    typedef_names=self.typedef_names,
                    expr_fn=self._emit_expr,
                )
        else:
            sig = _format_c_decl(
                ret_ty,
                f"{fn.name}({', '.join(param_strs)})",
                typedef_names=self.typedef_names,
                expr_fn=self._emit_expr,
            )
        if quals:
            return f"{' '.join(quals)} {sig}"
        return sig

    def _emit_block(self, block: CBlock, indent: int) -> List[str]:
        pad = "    " * indent
        lines = [f"{pad}{{"]
        for st in block.stmts:
            lines.extend(self._emit_stmt(st, indent + 1))
        lines.append(f"{pad}}}")
        return lines

    def _emit_stmt(self, st: CStmt, indent: int) -> List[str]:
        pad = "    " * indent
        if isinstance(st, CEmptyStmt):
            return [f"{pad};"]
        if isinstance(st, CBlock):
            return self._emit_block(st, indent)
        if isinstance(st, CVarDecl):
            # In C, block-scope function prototypes (`extern void g(void);`, `int h(int);`)
            # are represented as `CVarDecl` with `fn_ptr` of `ptr_depth == 0` (or legacy zero-init `void`).
            if (
                st.type.kind == "fn_ptr"
                and st.type.ptr_depth == 0
                and not st.type.array_dims
                and st.init is None
            ):
                ret_t = st.type.ret if st.type.ret is not None else CType.prim("void")
                p_strs = [
                    _format_c_decl(p, "", typedef_names=self.typedef_names, expr_fn=self._emit_expr)
                    for p in st.type.params
                ]
                if st.type.is_variadic:
                    p_strs.append("...")
                elif not p_strs:
                    p_strs.append("void")
                proto = _format_c_decl(
                    ret_t,
                    f"{st.name}({', '.join(p_strs)})",
                    typedef_names=self.typedef_names,
                    expr_fn=self._emit_expr,
                )
                return [f"{pad}extern {proto};"]
            if (
                st.type.kind == "void"
                and st.type.ptr_depth == 0
                and not st.type.array_dims
                and st.init is None
            ):
                return [f"{pad}extern void {st.name}(void);"]
            prefix = ""
            asm_reg = getattr(st, "asm_reg", None) or ""
            if asm_reg:
                prefix = "register "
            elif st.is_static:
                prefix = "static "
            decl_pta = self._span_is_ptr_to_array(st.span, st.name)
            decl_attrs = self._dedup_attrs(self._span_attrs(st.span))
            inline_attrs, var_attrs = _split_inline_struct_attrs(st.type, decl_attrs)
            attr_s = f" {_format_attr_list(var_attrs)}" if var_attrs else ""
            decl = _format_c_decl(
                st.type,
                st.name,
                typedef_names=self.typedef_names,
                expr_fn=self._emit_expr,
                is_ptr_to_array=decl_pta,
                inline_attrs=inline_attrs,
            )
            if asm_reg:
                reg_clean = _escape_c_string(str(asm_reg))
                if st.init is not None:
                    return [f'{pad}{prefix}{decl}{attr_s} __asm__("{reg_clean}") = {self._emit_expr(st.init)};']
                return [f'{pad}{prefix}{decl}{attr_s} __asm__("{reg_clean}");']
            if st.init is not None:
                return [f"{pad}{prefix}{decl}{attr_s} = {self._emit_expr(st.init)};"]
            return [f"{pad}{prefix}{decl}{attr_s};"]
        if isinstance(st, CExprStmt):
            return [f"{pad}{self._emit_expr(st.expr)};"]
        if isinstance(st, CReturn):
            if st.value is None:
                return [f"{pad}return;"]
            return [f"{pad}return {self._emit_expr(st.value)};"]
        if isinstance(st, CBreak):
            return [f"{pad}break;"]
        if isinstance(st, CContinue):
            return [f"{pad}continue;"]
        if isinstance(st, CGoto):
            return [f"{pad}goto {st.label};"]
        if isinstance(st, CGotoExpr):
            return [f"{pad}goto *{self._emit_expr(st.target)};"]
        if isinstance(st, CLabel):
            if st.stmt is None:
                return [f"{pad}{st.name}: ;"]
            sub = self._emit_stmt(st.stmt, indent)
            return [f"{pad}{st.name}:"] + sub
        if isinstance(st, CIf):
            out = [f"{pad}if ({self._emit_expr(st.cond)})"]
            if isinstance(st.then_branch, CBlock):
                out.extend(self._emit_block(st.then_branch, indent))
            else:
                out.extend(self._emit_stmt(st.then_branch, indent + 1))
            if st.else_branch is not None:
                if isinstance(st.else_branch, CIf):
                    sub = self._emit_stmt(st.else_branch, indent)
                    sub[0] = f"{pad}else " + sub[0].lstrip()
                    out.extend(sub)
                elif isinstance(st.else_branch, CBlock):
                    out.append(f"{pad}else")
                    out.extend(self._emit_block(st.else_branch, indent))
                else:
                    out.append(f"{pad}else")
                    out.extend(self._emit_stmt(st.else_branch, indent + 1))
            return out
        if isinstance(st, CWhile):
            out = [f"{pad}while ({self._emit_expr(st.cond)})"]
            if isinstance(st.body, CBlock):
                out.extend(self._emit_block(st.body, indent))
            else:
                out.extend(self._emit_stmt(st.body, indent + 1))
            return out
        if isinstance(st, CDoWhile):
            out = [f"{pad}do"]
            if isinstance(st.body, CBlock):
                out.extend(self._emit_block(st.body, indent))
            else:
                out.extend(self._emit_stmt(st.body, indent + 1))
            out.append(f"{pad}while ({self._emit_expr(st.cond)});")
            return out
        if isinstance(st, CFor):
            init_s = ""
            if isinstance(st.init, CVarDecl):
                init_pta = self._span_is_ptr_to_array(st.init.span, st.init.name)
                decl = _format_c_decl(
                    st.init.type,
                    st.init.name,
                    typedef_names=self.typedef_names,
                    expr_fn=self._emit_expr,
                    is_ptr_to_array=init_pta,
                )
                init_s = f"{decl} = {self._emit_expr(st.init.init)}" if st.init.init is not None else decl
            elif isinstance(st.init, CExpr):
                init_s = self._emit_expr(st.init)
            cond_s = self._emit_expr(st.cond) if st.cond is not None else ""
            step_s = self._emit_expr(st.step) if st.step is not None else ""
            out = [f"{pad}for ({init_s}; {cond_s}; {step_s})"]
            if isinstance(st.body, CBlock):
                out.extend(self._emit_block(st.body, indent))
            else:
                out.extend(self._emit_stmt(st.body, indent + 1))
            return out
        if isinstance(st, CCase):
            if st.is_default:
                out = [f"{pad}default:"]
            elif isinstance(st.value, CBinOp) and st.value.op == "...":
                out = [f"{pad}case {self._emit_expr(st.value.left)} ... {self._emit_expr(st.value.right)}:"]
            else:
                val_s = self._emit_expr(st.value) if st.value is not None else "0"
                out = [f"{pad}case {val_s}:"]
            if not st.stmts:
                out.append(f"{pad}    ;")
            else:
                if isinstance(st.stmts[0], CVarDecl):
                    out.append(f"{pad}    ;")
                for sub in st.stmts:
                    out.extend(self._emit_stmt(sub, indent + 1))
            return out
        if isinstance(st, CSwitch):
            out = [f"{pad}switch ({self._emit_expr(st.expr)}) {{"]
            if st.body is not None:
                for sub in st.body.stmts:
                    out.extend(self._emit_stmt(sub, indent + 1))
            for c in st.cases:
                if c.is_default:
                    out.append(f"{pad}default:")
                else:
                    val_s = self._emit_expr(c.value) if c.value is not None else "0"
                    out.append(f"{pad}case {val_s}:")
                for sub in c.stmts:
                    out.extend(self._emit_stmt(sub, indent + 1))
            out.append(f"{pad}}}")
            return out
        if isinstance(st, CAsmStmt):
            return [f"{pad}{self._emit_asm(st)}"]
        raise NotImplementedError(
            f"native64 C emitter: unsupported statement AST node {type(st).__name__} in {self.unit.filename}"
        )

    def _emit_asm(self, st: CAsmStmt) -> str:
        # Prefer exact verbatim source text from span so every quote/clobber/label is preserved byte-for-byte.
        raw_span = _extract_span_text(self.source_lines, st.span)
        if raw_span and ("asm" in raw_span):
            txt = raw_span.strip()
            if not txt.endswith(";"):
                txt += ";"
            return txt
        mods: List[str] = ["__asm__"]
        if st.is_volatile:
            mods.append("volatile")
        if st.is_goto:
            mods.append("goto")
        tpl = _escape_c_string(st.template)
        return f'{" ".join(mods)}("{tpl}");'

    def _emit_expr(self, expr: CExpr, parent_prec: int = 0) -> str:
        if isinstance(expr, CIntLit):
            if expr.raw:
                return expr.raw
            suf = expr.suffix or ("UL" if expr.is_unsigned else "")
            return f"{expr.value}{suf}"
        if isinstance(expr, CFloatLit):
            return expr.raw
        if isinstance(expr, CStrLit):
            if expr.raw:
                if len(expr.raw) >= 2 and expr.raw[0] == '"' and expr.raw[-1] == '"':
                    return expr.raw
                return f'"{expr.raw}"'
            return f'"{_escape_c_string(expr.value)}"'
        if isinstance(expr, CCharLit):
            if expr.raw:
                if len(expr.raw) >= 2 and expr.raw[0] == "'" and expr.raw[-1] == "'":
                    return expr.raw
                return f"'{expr.raw}'"
            return f"((int){expr.value})"
        if isinstance(expr, CIdent):
            return expr.name
        if isinstance(expr, CUnaryOp):
            op = expr.op
            inner = self._emit_expr(expr.operand, 11)
            if expr.is_postfix:
                return f"({inner}{op})"
            if op in ("++", "--", "*", "&", "~", "!", "+", "-"):
                return f"({op}{inner})"
            return f"({op} {inner})"
        if isinstance(expr, CBinOp):
            prec = _BINOP_PREC.get(expr.op, 0)
            lhs = self._emit_expr(expr.left, prec)
            rhs = self._emit_expr(expr.right, prec + 1)
            res = f"{lhs} {expr.op} {rhs}"
            # Avoid GCC -Wparentheses on mixed bitwise/shift/arithmetic trees.
            if prec < parent_prec or (
                parent_prec > 0
                and expr.op in ("+", "-", "<<", ">>", "&", "|", "^", "&&", "||")
            ):
                return f"({res})"
            return res
        if isinstance(expr, CAssign):
            return f"({self._emit_expr(expr.target)} {expr.op} {self._emit_expr(expr.value)})"
        if isinstance(expr, CCall):
            if (
                isinstance(expr.callee, CIdent)
                and expr.callee.name in ("va_arg", "__builtin_va_arg")
                and len(expr.args) == 2
                and isinstance(expr.args[1], CCast)
            ):
                arg0 = self._emit_expr(expr.args[0])
                ty_s = _format_c_decl(expr.args[1].target_type, "", typedef_names=self.typedef_names, expr_fn=self._emit_expr)
                return f"{expr.callee.name}({arg0}, {ty_s})"
            callee = self._emit_expr(expr.callee, 12)
            args = ", ".join(self._emit_expr(a) for a in expr.args)
            return f"{callee}({args})"
        if isinstance(expr, CIndex):
            return f"{self._emit_expr(expr.base, 12)}[{self._emit_expr(expr.index)}]"
        if isinstance(expr, CMember):
            op = "->" if expr.is_arrow else "."
            return f"{self._emit_expr(expr.base, 12)}{op}{expr.field}"
        if isinstance(expr, CCast):
            cast_pta = self._span_is_ptr_to_array(expr.span)
            ty_s = _format_c_decl(
                expr.target_type,
                "",
                typedef_names=self.typedef_names,
                expr_fn=self._emit_expr,
                is_ptr_to_array=cast_pta,
            )
            return f"(({ty_s}){self._emit_expr(expr.expr, 11)})"
        if isinstance(expr, CSizeof):
            if expr.target_type is not None:
                sz_pta = self._span_is_ptr_to_array(expr.span)
                ty_s = _format_c_decl(
                    expr.target_type,
                    "",
                    typedef_names=self.typedef_names,
                    expr_fn=self._emit_expr,
                    is_ptr_to_array=sz_pta,
                )
                return f"sizeof({ty_s})"
            if expr.expr is not None:
                return f"sizeof({self._emit_expr(expr.expr)})"
            return "sizeof(int)"
        if isinstance(expr, CAlignof):
            if expr.target_type is not None:
                al_pta = self._span_is_ptr_to_array(expr.span)
                ty_s = _format_c_decl(
                    expr.target_type,
                    "",
                    typedef_names=self.typedef_names,
                    expr_fn=self._emit_expr,
                    is_ptr_to_array=al_pta,
                )
                return f"_Alignof({ty_s})"
            if expr.expr is not None:
                return f"_Alignof({self._emit_expr(expr.expr)})"
            return "_Alignof(int)"
        if isinstance(expr, COffsetof):
            ty_s = _format_c_decl(expr.target_type, "", typedef_names=self.typedef_names, expr_fn=self._emit_expr)
            return f"__builtin_offsetof({ty_s}, {expr.field})"
        if isinstance(expr, CTernary):
            return f"({self._emit_expr(expr.cond)} ? {self._emit_expr(expr.then_expr)} : {self._emit_expr(expr.else_expr)})"
        if isinstance(expr, CComma):
            return f"({', '.join(self._emit_expr(e) for e in expr.exprs)})"
        if isinstance(expr, CInitList):
            items: List[str] = []
            for idx, it in enumerate(expr.items):
                val_s = self._emit_expr(it)
                if idx < len(expr.designators) and expr.designators[idx]:
                    items.append(f"{expr.designators[idx]} = {val_s}")
                else:
                    items.append(val_s)
            body = "{ " + ", ".join(items) + " }"
            if expr.target_type is not None:
                ty_s = _format_c_decl(expr.target_type, "", typedef_names=self.typedef_names, expr_fn=self._emit_expr)
                return f"(({ty_s}){body})"
            return body
        if isinstance(expr, CBuiltinTypesCompatible):
            t1 = _format_c_decl(expr.type_a, "", typedef_names=self.typedef_names, expr_fn=self._emit_expr)
            t2 = _format_c_decl(expr.type_b, "", typedef_names=self.typedef_names, expr_fn=self._emit_expr)
            return f"__builtin_types_compatible_p({t1}, {t2})"
        if isinstance(expr, CBuiltinChooseExpr):
            return f"__builtin_choose_expr({self._emit_expr(expr.cond)}, {self._emit_expr(expr.then_expr)}, {self._emit_expr(expr.else_expr)})"
        if isinstance(expr, CAddrOfLabel):
            return f"&&{expr.label}"
        if isinstance(expr, CStmtExpr):
            inner = "\n".join(self._emit_block(expr.block, 0))
            return f"({inner})"
        raise NotImplementedError(
            f"native64 C emitter: unsupported expression AST node {type(expr).__name__} in {self.unit.filename}"
        )


def _format_zc_native64_type(ty: CType) -> str:
    """Format a CType in ZC native64 representation (64-bit native pointers `*T` / `const *T`)."""
    if ty.kind == "fn_ptr":
        ret_t = _format_zc_native64_type(ty.ret) if ty.ret is not None else "void"
        params = ", ".join(_format_zc_native64_type(p) for p in ty.params)
        return f"fn({params}) -> {ret_t}"
    if ty.ptr_depth > 0:
        base = _PRIM_ZC_TYPE.get(ty.kind, ty.name or "u8")
        if ty.kind == "void":
            base = "u8"
        if ty.is_const:
            return f"const {'*' * ty.ptr_depth}{base}"
        return f"{'*' * ty.ptr_depth}{base}"
    if ty.array_dims:
        base = _PRIM_ZC_TYPE.get(ty.kind, ty.name or "u8")
        dims = "".join(f"[{d if d is not None else 0}]" for d in ty.array_dims)
        return f"{base}{dims}"
    return _PRIM_ZC_TYPE.get(ty.kind, ty.name or "i64")


class Native64ZCEmitter:
    """Emit real native64 ZC module source (fail-closed: raises NotImplementedError on unsupported AST)."""

    def __init__(self, unit: CLiftUnit, *, source: str = "") -> None:
        self.unit = unit
        self.source = source
        self.source_lines = source.splitlines() if source else []
        self._defines, self.directives = _extract_kernel_directives(source)

    def _emit_zc_block(self, block: CBlock, indent: int) -> List[str]:
        pad = "    " * indent
        lines = [f"{pad}{{"]
        for st in block.stmts:
            lines.extend(self._emit_zc_stmt(st, indent + 1))
        lines.append(f"{pad}}}")
        return lines

    def _emit_zc_stmt(self, st: CStmt, indent: int) -> List[str]:
        pad = "    " * indent
        if isinstance(st, CEmptyStmt):
            return []
        if isinstance(st, CBlock):
            return self._emit_zc_block(st, indent)
        if isinstance(st, CVarDecl):
            ty_s = _format_zc_native64_type(st.type)
            if st.init is not None:
                return [f"{pad}{st.name}: {ty_s} := {self._emit_zc_expr(st.init)}"]
            raise NotImplementedError(
                f"native64 ZC emitter: uninitialized local variable `{st.name}` in {self.unit.filename}"
            )
        if isinstance(st, CExprStmt):
            return [f"{pad}{self._emit_zc_expr(st.expr)}"]
        if isinstance(st, CReturn):
            if st.value is None:
                return [f"{pad}return"]
            return [f"{pad}return {self._emit_zc_expr(st.value)}"]
        if isinstance(st, CBreak):
            return [f"{pad}stop"]
        if isinstance(st, CContinue):
            return [f"{pad}next"]
        if isinstance(st, CIf):
            out = [f"{pad}if {self._emit_zc_expr(st.cond)} {{"]
            if isinstance(st.then_branch, CBlock):
                for sub in st.then_branch.stmts:
                    out.extend(self._emit_zc_stmt(sub, indent + 1))
            else:
                out.extend(self._emit_zc_stmt(st.then_branch, indent + 1))
            if st.else_branch is None:
                out.append(f"{pad}}}")
            elif isinstance(st.else_branch, CIf):
                sub_lines = self._emit_zc_stmt(st.else_branch, indent)
                sub_lines[0] = f"{pad}}} else " + sub_lines[0].lstrip()
                out.extend(sub_lines)
            elif isinstance(st.else_branch, CBlock):
                out.append(f"{pad}}} else {{")
                for sub in st.else_branch.stmts:
                    out.extend(self._emit_zc_stmt(sub, indent + 1))
                out.append(f"{pad}}}")
            else:
                out.append(f"{pad}}} else {{")
                out.extend(self._emit_zc_stmt(st.else_branch, indent + 1))
                out.append(f"{pad}}}")
            return out
        if isinstance(st, CWhile):
            out = [f"{pad}while {self._emit_zc_expr(st.cond)} {{"]
            if isinstance(st.body, CBlock):
                for sub in st.body.stmts:
                    out.extend(self._emit_zc_stmt(sub, indent + 1))
            else:
                out.extend(self._emit_zc_stmt(st.body, indent + 1))
            out.append(f"{pad}}}")
            return out
        raise NotImplementedError(
            f"native64 ZC emitter: unsupported statement AST node {type(st).__name__} in {self.unit.filename}"
        )

    def _emit_zc_expr(self, expr: CExpr) -> str:
        if isinstance(expr, CIntLit):
            return expr.raw if expr.raw else str(expr.value)
        if isinstance(expr, CStrLit):
            if expr.raw:
                if len(expr.raw) >= 2 and expr.raw[0] == '"' and expr.raw[-1] == '"':
                    return expr.raw
                return f'"{expr.raw}"'
            return f'"{_escape_c_string(expr.value)}"'
        if isinstance(expr, CCharLit):
            return expr.raw if expr.raw else str(expr.value)
        if isinstance(expr, CIdent):
            return expr.name
        if isinstance(expr, CUnaryOp):
            inner = self._emit_zc_expr(expr.operand)
            if expr.is_postfix:
                return f"({inner}{expr.op})"
            return f"({expr.op}{inner})"
        if isinstance(expr, CBinOp):
            return f"({self._emit_zc_expr(expr.left)} {expr.op} {self._emit_zc_expr(expr.right)})"
        if isinstance(expr, CAssign):
            return f"{self._emit_zc_expr(expr.target)} {expr.op} {self._emit_zc_expr(expr.value)}"
        if isinstance(expr, CCall):
            callee = self._emit_zc_expr(expr.callee)
            args = ", ".join(self._emit_zc_expr(a) for a in expr.args)
            return f"{callee}({args})"
        if isinstance(expr, CIndex):
            return f"{self._emit_zc_expr(expr.base)}[{self._emit_zc_expr(expr.index)}]"
        if isinstance(expr, CMember):
            op = "->" if expr.is_arrow else "."
            return f"{self._emit_zc_expr(expr.base)}{op}{expr.field}"
        if isinstance(expr, CCast):
            ty_s = _format_zc_native64_type(expr.target_type)
            return f"({self._emit_zc_expr(expr.expr)} as {ty_s})"
        if isinstance(expr, CTernary):
            return f"if {self._emit_zc_expr(expr.cond)} {{ {self._emit_zc_expr(expr.then_expr)} }} else {{ {self._emit_zc_expr(expr.else_expr)} }}"
        raise NotImplementedError(
            f"native64 ZC emitter: unsupported expression AST node {type(expr).__name__} in {self.unit.filename}"
        )

    def emit(self) -> str:
        lines: List[str] = []
        lines.append("// Generated by zclang.c_lift_native64 (--abi=native64)")
        lines.append("// ABI: native 64-bit pointers (*T), unprefixed C symbols, no private arena param")
        lines.append("")

        dir_by_sym: Dict[str, List[str]] = {}
        for macro_name, arg in self.directives:
            sym = arg.split(",", 1)[0].strip()
            dir_by_sym.setdefault(sym, []).append(f"{macro_name}({arg})")

        for sd in self.unit.structs:
            if sd.is_forward or not sd.name:
                continue
            lines.append(f"struct {sd.name} {{")
            for f in sd.fields:
                if f.bitfield_width is not None:
                    raise NotImplementedError(
                        f"native64 ZC emitter: bitfield `{sd.name}.{f.name}` is not supported in ZC emission"
                    )
                fname = f.name or "_pad"
                lines.append(f"    {fname}: {_format_zc_native64_type(f.type)},")
            lines.append("}")
            lines.append("")

        for fn in self.unit.functions:
            if fn.body is None:
                continue
            sec = _validate_link_section(getattr(fn, "link_section", "") or "", self.unit.filename)
            if sec:
                lines.append(f'#[link_section("{sec}")]')
            for d in dir_by_sym.get(fn.name, ()):
                lines.append(f"// {d}")
            params = ", ".join(f"{p.name}: {_format_zc_native64_type(p.type)}" for p in fn.params)
            if fn.is_variadic:
                params = f"{params}, ..." if params else "..."
            ret = _format_zc_native64_type(fn.ret_type)
            vis = "" if fn.is_static else "pub "
            lines.append(f"{vis}fn {fn.name}({params}) -> {ret} {{")
            for st in fn.body.stmts:
                lines.extend(self._emit_zc_stmt(st, 1))
            lines.append("}")
            lines.append("")

        return "\n".join(lines).rstrip() + "\n"


def emit_native64_c(unit: CLiftUnit, *, source: str = "") -> str:
    """Emit GNU C11 with native 64-bit ABI from a `CLiftUnit`."""
    return Native64CEmitter(unit, source=source).emit()


def emit_native64_zc(unit: CLiftUnit, *, source: str = "") -> str:
    """Emit native64 ZC module source from a `CLiftUnit`."""
    return Native64ZCEmitter(unit, source=source).emit()


def lift_c_native64_unit(
    unit: CLiftUnit,
    *,
    emit: str = "c",
    prune: bool = True,
    source: str = "",
    posix_zero_syscall: bool = False,
) -> str:
    """Lift a parsed `CLiftUnit` using `--abi=native64`."""
    if prune:
        unit = prune_dead_static_inlines(unit)
    if posix_zero_syscall:
        from zclang.posix_escape_lowering import lower_posix_all_unit

        unit = lower_posix_all_unit(unit).unit
    if emit == "zc":
        return emit_native64_zc(unit, source=source)
    if emit == "c":
        return emit_native64_c(unit, source=source)
    raise CLiftError(f"unsupported native64 emit format `{emit}` (expected 'c' or 'zc')", filename=unit.filename)


def lift_c_native64_source(
    source: str,
    *,
    filename: str = "<input>",
    emit: str = "c",
    prune: bool = True,
    posix_zero_syscall: bool = False,
) -> str:
    """Parse and lift C source text using `--abi=native64`."""
    unit = parse_c_source(source, filename=filename)
    return lift_c_native64_unit(
        unit,
        emit=emit,
        prune=prune,
        source=source,
        posix_zero_syscall=posix_zero_syscall,
    )


def lift_c_native64_file(
    path: str,
    *,
    preprocess: bool = False,
    defines: Sequence[str] = (),
    include_dirs: Sequence[str] = (),
    emit: str = "c",
    prune: bool = True,
    posix_zero_syscall: bool = False,
) -> str:
    """Parse and lift a C file using `--abi=native64`."""
    raw_source = Path(path).read_text(encoding="utf-8", errors="replace")
    unit = parse_c_file(path, preprocess=preprocess, defines=defines, include_dirs=include_dirs)
    return lift_c_native64_unit(
        unit,
        emit=emit,
        prune=prune,
        source=raw_source if not preprocess else "",
        posix_zero_syscall=posix_zero_syscall,
    )


def _main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python3 -m zclang.c_lift_native64",
        description="Tree-shake and lift C11 translation units using --abi=native64.",
    )
    parser.add_argument("input", help="Input C source file")
    parser.add_argument("-o", "--output", required=True, help="Output file path")
    parser.add_argument("--format", choices=("c", "zc"), default="c", help="Output format (default: c)")
    parser.add_argument("--abi", default="native64", help="ABI mode (native64)")
    parser.add_argument("--preprocess", action="store_true", help="Run preprocessor before parsing")
    parser.add_argument("-I", "--include-dir", action="append", default=[], dest="include_dirs", help="Include directory")
    parser.add_argument("-D", "--define", action="append", default=[], dest="defines", help="Preprocessor define")
    parser.add_argument("--no-prune", action="store_true", help="Disable prune_dead_static_inlines()")
    parser.add_argument(
        "--posix-zero-syscall",
        action="store_true",
        default=False,
        help="Lower proved non-escaping local pipe() calls to ZcPosixFastPipe",
    )
    parser.add_argument("--stats-json", default=None, help="Optional JSON telemetry output path")
    args = parser.parse_args(argv)

    if args.abi != "native64":
        sys.stderr.write(f"error: unsupported --abi={args.abi} (expected native64)\n")
        return 2

    in_path = Path(args.input)
    if not in_path.is_file():
        sys.stderr.write(f"error: input file not found: {args.input}\n")
        return 1

    try:
        raw_source = in_path.read_text(encoding="utf-8", errors="replace")
        unit = parse_c_file(
            str(in_path),
            preprocess=args.preprocess,
            defines=args.defines,
            include_dirs=args.include_dirs,
        )
        if args.no_prune:
            pruned_unit = unit
            stats: Dict[str, object] = {
                "funcs_before": len(unit.functions),
                "funcs_after": len(unit.functions),
                "funcs_pruned": 0,
                "globals_before": len(unit.globals),
                "globals_after": len(unit.globals),
                "globals_pruned": 0,
                "structs_before": len(unit.structs),
                "structs_after": len(unit.structs),
                "unions_before": len(unit.unions),
                "unions_after": len(unit.unions),
                "enums_before": len(unit.enums),
                "enums_after": len(unit.enums),
                "typedefs_before": len(unit.typedefs),
                "typedefs_after": len(unit.typedefs),
            }
        else:
            pruned_unit, stats = prune_dead_static_inlines_with_stats(unit)

        posix_all_stats: Optional[Dict[str, object]] = None
        if args.posix_zero_syscall:
            from zclang.posix_escape_lowering import lower_posix_all_unit

            all_lowering = lower_posix_all_unit(pruned_unit)
            pruned_unit = all_lowering.unit
            posix_all_stats = all_lowering.to_stats_dict()

        src_for_spans = "" if args.preprocess else raw_source
        if args.format == "zc":
            out_text = emit_native64_zc(pruned_unit, source=src_for_spans)
        else:
            out_text = emit_native64_c(pruned_unit, source=src_for_spans)

        out_path = Path(args.output)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(out_text, encoding="utf-8")

        if args.stats_json:
            _defs, dirs = _extract_kernel_directives(raw_source)
            stats_payload = dict(stats)
            stats_payload.update({
                "input": str(in_path),
                "output": str(out_path),
                "format": args.format,
                "abi": "native64",
                "prune": not args.no_prune,
                "posix_zero_syscall": bool(args.posix_zero_syscall),
                "input_bytes": len(raw_source.encode("utf-8")),
                "output_bytes": len(out_text.encode("utf-8")),
                "directives": [f"{m}({a})" for m, a in dirs],
            })
            if posix_all_stats is not None:
                stats_payload.update(posix_all_stats)
            sp = Path(args.stats_json)
            sp.parent.mkdir(parents=True, exist_ok=True)
            sp.write_text(json.dumps(stats_payload, indent=2) + "\n", encoding="utf-8")
    except Exception as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
