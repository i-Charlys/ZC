"""100% library-agnostic C-to-Flat-Linear-Memory ZC lifter (`c_lift_flat.py`).

Think of this as `C -> linear byte-addressable IR -> pure ZC`:
- Zero library-specific or function-specific heuristics.
- Zero `raw {}`, zero `extern "C"`, zero dynamic heap (`malloc`/`free` are
  first-fit/coalescing inside the 4 GiB `PROT_NONE` MMU guard-page arena, storing a 16-byte `{size, free}`
  header so `realloc(ptr, new_size)` works for ANY C pointer without size witnesses).
- Every C pointer (`void*`, `char*`, `T**`, `struct*`, `&local`, heap block,
  string literal) is uniformly a `u32` MMU offset (`0u32 == NULL`).
- Every `struct`, `union`, and multidimensional array has an exact byte layout
  (`sizeof`, `alignof`, `offsetof`) computed purely from the C AST.
- Scalar locals whose address is not taken stay in fast ZC register variables.
"""

from __future__ import annotations

from contextlib import contextmanager
from dataclasses import dataclass, replace
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from zclang.c_lift_ast import (
    CAddrOfLabel,
    CAsmStmt,
    CAlignof,
    CArrayNode,
    CAssign,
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
    CPtrNode,
    CReturn,
    CSizeof,
    CStmt,
    CStmtExpr,
    CStrLit,
    CStructDecl,
    CSwitch,
    CTernary,
    CType,
    CUnaryOp,
    CUnionDecl,
    CVarDecl,
    CWhile,
)
from zclang.c_lift_parser import parse_c_file, parse_c_source
from zclang.formatter import format_source


class CLiftError(Exception):
    def __init__(self, message: str, filename: str = "<input>") -> None:
        super().__init__(f"{filename}: {message}")

from zclang.lexer import KEYWORDS as _ZC_LEX_KEYWORDS

_RESERVED_ZC = frozenset({
    "fn", "let", "mut", "const", "struct", "enum", "if", "else", "for", "in",
    "while", "switch", "match", "break", "continue", "stop", "next", "return",
    "import", "true", "false", "uninit", "raw", "extern", "requires", "ensures",
    "invariant", "as", "ptr", "pub", "type", "impl", "trait", "self", "Self",
}) | frozenset(_ZC_LEX_KEYWORDS.keys())


_VALID_EXTERN_MODES = frozenset({"strict", "abi"})
_LINK_SECTION_RE = re.compile(r"^[A-Za-z0-9_.$@-]+$")
_ZC_EXTERN_COLLIDE = frozenset({
    "Some", "None", "Ok", "Err", "len", "cap", "push", "pop", "get", "set",
    "send", "recv", "try_send", "try_recv", "as_ptr", "zeroed",
    "as_bytes_ptr", "as_mut_bytes_ptr", "slice", "mut_slice", "parallel",
    "region", "select", "min", "max", "clamp", "abs", "raw_read", "raw_write", "volatile_read", "volatile_write", "addr_of",
    "asm", "asm_volatile", "asm_out", "asm_mem", "asm_in", "asm_clobber",
    "ptr_add", "sizeof", "f64_to_bits", "f64_from_bits", "popcount_u64",
    "ctz_u64", "clz_u64", "mulhi_u64",
    "has_hw_crc32_ieee", "crc32_ieee_u64", "crc32_ieee_u8",
    "print", "println", "eprint", "eprintln", "main",
})


def _global_def_rank(gv: CGlobalVar) -> Tuple[int, int, int]:
    sized = 1 if (not gv.type.array_dims or gv.type.array_dims[0] not in (None, 0)) else 0
    return (1 if gv.init is not None else 0, 0 if gv.is_extern else 1, sized)


def _dedup_globals(globals_seq: Sequence[CGlobalVar], filename: str = "<input>", *, check_conflicts: bool = False) -> Tuple[CGlobalVar, ...]:
    best_idx: Dict[str, int] = {}
    out: List[CGlobalVar] = []
    for gv in globals_seq:
        sec = getattr(gv, "link_section", "") or ""
        if gv.name not in best_idx:
            best_idx[gv.name] = len(out)
            out.append(gv)
            continue
        idx = best_idx[gv.name]
        cur = out[idx]
        cur_sec = getattr(cur, "link_section", "") or ""
        cur_rank = _global_def_rank(cur)
        new_rank = _global_def_rank(gv)
        if check_conflicts and not cur.is_static and not gv.is_static and cur.init is not None and gv.init is not None and cur.init != gv.init:
            raise CLiftError(f"duplicate conflicting global definition `{gv.name}` across units", filename=filename)
        if new_rank > cur_rank:
            winner = gv
            if not sec and cur_sec and hasattr(winner, "link_section"):
                winner = replace(winner, link_section=cur_sec)
            out[idx] = winner
        elif not cur_sec and sec and hasattr(cur, "link_section"):
            out[idx] = replace(cur, link_section=sec)
    return tuple(out)


def _merge_c_units(units: Sequence[CLiftUnit]) -> CLiftUnit:
    if not units:
        return CLiftUnit(filename="<empty>")
    if len(units) == 1:
        return units[0]
    filename = "+".join(u.filename for u in units)
    includes: List[str] = []
    seen_inc: Set[str] = set()
    macro_consts = []
    seen_mc: Set[str] = set()
    fn_macros = []
    seen_fm: Set[str] = set()
    typedefs = []
    seen_td: Set[str] = set()
    enums = []
    enum_idx: Dict[str, int] = {}
    structs = []
    struct_idx: Dict[str, int] = {}
    unions = []
    union_idx: Dict[str, int] = {}
    raw_globals: List[CGlobalVar] = []
    funcs = []
    func_idx: Dict[str, int] = {}

    for u in units:
        for inc in u.includes:
            if inc not in seen_inc:
                seen_inc.add(inc)
                includes.append(inc)
        for mc in u.macro_consts:
            if mc.name not in seen_mc:
                seen_mc.add(mc.name)
                macro_consts.append(mc)
        for fm in u.fn_macros:
            if fm.name not in seen_fm:
                seen_fm.add(fm.name)
                fn_macros.append(fm)
        for td in u.typedefs:
            if td.name not in seen_td:
                seen_td.add(td.name)
                typedefs.append(td)
        for ed in u.enums:
            if ed.name not in enum_idx:
                enum_idx[ed.name] = len(enums)
                enums.append(ed)
            elif ed.items and not enums[enum_idx[ed.name]].items:
                enums[enum_idx[ed.name]] = ed
        for sd in u.structs:
            if sd.name not in struct_idx:
                struct_idx[sd.name] = len(structs)
                structs.append(sd)
            elif not sd.is_forward and structs[struct_idx[sd.name]].is_forward:
                structs[struct_idx[sd.name]] = sd
        for ud in u.unions:
            if ud.name not in union_idx:
                union_idx[ud.name] = len(unions)
                unions.append(ud)
            elif not ud.is_forward and unions[union_idx[ud.name]].is_forward:
                unions[union_idx[ud.name]] = ud
        raw_globals.extend(u.globals)
        for fn in u.functions:
            fn_sec = getattr(fn, "link_section", "") or ""
            if fn.name not in func_idx:
                func_idx[fn.name] = len(funcs)
                funcs.append(fn)
                continue
            idx = func_idx[fn.name]
            cur = funcs[idx]
            cur_sec = getattr(cur, "link_section", "") or ""
            if cur.body is None and fn.body is not None:
                winner = fn
                if not fn_sec and cur_sec and hasattr(winner, "link_section"):
                    winner = replace(winner, link_section=cur_sec)
                funcs[idx] = winner
            elif cur.body is not None and fn.body is None:
                if not cur_sec and fn_sec and hasattr(cur, "link_section"):
                    funcs[idx] = replace(cur, link_section=fn_sec)
            elif cur.body is not None and fn.body is not None:
                if not (cur.is_static or cur.is_inline or fn.is_static or fn.is_inline) and cur.body != fn.body:
                    raise CLiftError(f"duplicate conflicting function definition `{fn.name}` across units", filename=filename)
                if not cur_sec and fn_sec and hasattr(cur, "link_section"):
                    funcs[idx] = replace(cur, link_section=fn_sec)
            elif not cur_sec and fn_sec and hasattr(cur, "link_section"):
                funcs[idx] = replace(cur, link_section=fn_sec)

    dedup_g = _dedup_globals(raw_globals, filename=filename, check_conflicts=True)
    return CLiftUnit(
        filename=filename,
        includes=tuple(includes),
        macro_consts=tuple(macro_consts),
        fn_macros=tuple(fn_macros),
        typedefs=tuple(typedefs),
        enums=tuple(enums),
        structs=tuple(structs),
        unions=tuple(unions),
        globals=dedup_g,
        functions=tuple(funcs),
    )


def _safe_id(name: str) -> str:
    if name in _RESERVED_ZC or name.startswith("_zc_"):
        return f"c_{name}"
    return name


def _align_up(val: int, align: int) -> int:
    if align <= 1:
        return val
    rem = val % align
    return val if rem == 0 else val + (align - rem)


_ZC_INT_INFO: Dict[str, Tuple[int, bool]] = {
    "i8": (8, True),
    "i16": (16, True),
    "i32": (32, True),
    "i64": (64, True),
    "u8": (8, False),
    "u16": (16, False),
    "u32": (32, False),
    "u64": (64, False),
}

_ZC_INT_LIT_RE = re.compile(r"^\(?(-?\d+)(i8|i16|i32|i64|u8|u16|u32|u64)\)?$")


def _parse_zc_int_lit(val: str, ty: str) -> Optional[int]:
    if ty not in _ZC_INT_INFO:
        return None
    m = _ZC_INT_LIT_RE.match(val.strip())
    if not m or m.group(2) != ty:
        return None
    return int(m.group(1), 10)


def _wrap_zc_int(v: int, ty: str) -> int:
    bits, is_signed = _ZC_INT_INFO[ty]
    mask = (1 << bits) - 1
    w = v & mask
    if is_signed and (w & (1 << (bits - 1))):
        w -= 1 << bits
    return w


def _fmt_zc_int(v: int, ty: str) -> str:
    w = _wrap_zc_int(v, ty)
    if w < 0:
        return f"({w}{ty})"
    return f"{w}{ty}"


def _fits_zc_int(v: int, ty: str) -> bool:
    bits, is_signed = _ZC_INT_INFO[ty]
    if is_signed:
        lo = -(1 << (bits - 1))
        hi = (1 << (bits - 1)) - 1
        return lo <= v <= hi
    return 0 <= v <= ((1 << bits) - 1)


def _fold_zc_unary(op: str, val: str, ty: str) -> Optional[str]:
    v = _parse_zc_int_lit(val, ty)
    if v is None:
        return None
    bits, is_signed = _ZC_INT_INFO[ty]
    if op == "~":
        return _fmt_zc_int(~v, ty)
    if op == "-":
        if is_signed and v == -(1 << (bits - 1)):
            return None
        return _fmt_zc_int(-v, ty)
    return None


def _fold_zc_binop(op: str, lv: str, rv: str, ty: str) -> Optional[str]:
    if ty not in _ZC_INT_INFO:
        return None
    bits, is_signed = _ZC_INT_INFO[ty]
    mask = (1 << bits) - 1
    l_lit = _parse_zc_int_lit(lv, ty)
    r_lit = _parse_zc_int_lit(rv, ty)
    if l_lit is not None and r_lit is not None:
        if op in ("+%", "-%", "*%"):
            if op == "+%":
                return _fmt_zc_int(l_lit + r_lit, ty)
            if op == "-%":
                return _fmt_zc_int(l_lit - r_lit, ty)
            return _fmt_zc_int(l_lit * r_lit, ty)
        if op in ("+", "-", "*"):
            res = (l_lit + r_lit) if op == "+" else ((l_lit - r_lit) if op == "-" else (l_lit * r_lit))
            return _fmt_zc_int(res, ty) if _fits_zc_int(res, ty) else None
        if op == "&":
            return _fmt_zc_int((l_lit & r_lit) & mask, ty)
        if op == "|":
            return _fmt_zc_int((l_lit | r_lit) & mask, ty)
        if op == "^":
            return _fmt_zc_int((l_lit ^ r_lit) & mask, ty)
        if op == "<<":
            if 0 <= r_lit < bits:
                if not is_signed:
                    return _fmt_zc_int((l_lit << r_lit) & mask, ty)
                if l_lit >= 0 and r_lit < bits - 1 and _fits_zc_int(l_lit << r_lit, ty):
                    return _fmt_zc_int(l_lit << r_lit, ty)
            return None
        if op == ">>":
            if 0 <= r_lit < bits:
                if not is_signed:
                    return _fmt_zc_int((l_lit & mask) >> r_lit, ty)
                if l_lit >= 0:
                    return _fmt_zc_int(l_lit >> r_lit, ty)
            return None
        if op in ("/", "%") and r_lit != 0:
            if is_signed and l_lit == -(1 << (bits - 1)) and r_lit == -1:
                return None
            q = abs(l_lit) // abs(r_lit)
            if (l_lit < 0) != (r_lit < 0):
                q = -q
            res = q if op == "/" else (l_lit - q * r_lit)
            return _fmt_zc_int(res, ty) if _fits_zc_int(res, ty) else None
        return None
    # Single-side algebraic identities (exact, trap-preserving)
    if op in ("<<", ">>") and r_lit == 0:
        return lv
    if op in ("+", "+%", "-", "-%", "|", "^") and r_lit == 0:
        return lv
    if op in ("+", "+%", "|", "^") and l_lit == 0:
        return rv
    if op in ("*", "*%") and r_lit == 1:
        return lv
    if op in ("*", "*%") and l_lit == 1:
        return rv
    if op == "&" and r_lit is not None and (r_lit & mask) == mask:
        return lv
    if op == "&" and l_lit is not None and (l_lit & mask) == mask:
        return rv
    if op == "/" and r_lit == 1:
        return lv
    return None


def _strip_bool_ternary(val: str, src_ty: str) -> Optional[str]:
    suffix = f") ? 1{src_ty} : 0{src_ty})"
    if not (val.startswith("((") and val.endswith(suffix)):
        return None
    inner = val[2 : -len(suffix)]
    depth = 0
    for ch in inner:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                return None
    if depth != 0:
        return None
    return inner



def _walk_stmts(stmt: Optional[CStmt]) -> List[CStmt]:
    out: List[CStmt] = []
    if stmt is None:
        return out
    stack: List[CStmt] = [stmt]
    while stack:
        s = stack.pop()
        out.append(s)
        if isinstance(s, CBlock):
            stack.extend(reversed(s.stmts))
        elif isinstance(s, CIf):
            if s.else_branch is not None:
                stack.append(s.else_branch)
            stack.append(s.then_branch)
        elif isinstance(s, (CWhile, CDoWhile)):
            stack.append(s.body)
        elif isinstance(s, CFor):
            stack.append(s.body)
            if isinstance(s.init, CStmt):
                stack.append(s.init)
        elif isinstance(s, CSwitch):
            for c in reversed(s.cases):
                stack.extend(reversed(c.stmts))
            if s.body is not None:
                stack.append(s.body)
        elif isinstance(s, CLabel) and s.stmt is not None:
            stack.append(s.stmt)
        elif isinstance(s, CCase):
            stack.extend(reversed(s.stmts))
    return out


def _walk_exprs(stmt: Optional[CStmt]) -> List[CExpr]:
    out: List[CExpr] = []

    def _visit(e: Optional[CExpr]) -> None:
        if e is None:
            return
        out.append(e)
        if isinstance(e, CUnaryOp):
            _visit(e.operand)
        elif isinstance(e, CBinOp):
            _visit(e.left)
            _visit(e.right)
        elif isinstance(e, CAssign):
            _visit(e.target)
            _visit(e.value)
        elif isinstance(e, CCast):
            _visit(e.expr)
        elif isinstance(e, CCall):
            _visit(e.callee)
            for a in e.args:
                _visit(a)
        elif isinstance(e, CMember):
            _visit(e.base)
        elif isinstance(e, CIndex):
            _visit(e.base)
            _visit(e.index)
        elif isinstance(e, CTernary):
            _visit(e.cond)
            _visit(e.then_expr)
            _visit(e.else_expr)
        elif isinstance(e, CComma):
            for sub in e.exprs:
                _visit(sub)
        elif isinstance(e, CInitList):
            for it in e.items:
                _visit(it)
        elif isinstance(e, (CSizeof, CAlignof)) and e.expr is not None:
            _visit(e.expr)
        elif isinstance(e, CBuiltinTypesCompatible):
            pass
        elif isinstance(e, CBuiltinChooseExpr):
            _visit(e.cond)
            _visit(e.then_expr)
            _visit(e.else_expr)
        elif isinstance(e, CStmtExpr):
            for st in _walk_stmts(e.block):
                _visit_stmt(st)

    def _visit_stmt(st: CStmt) -> None:
        if isinstance(st, CVarDecl):
            _visit(st.init)
        elif isinstance(st, CExprStmt):
            _visit(st.expr)
        elif isinstance(st, CReturn):
            _visit(st.value)
        elif isinstance(st, CIf):
            _visit(st.cond)
        elif isinstance(st, (CWhile, CDoWhile)):
            _visit(st.cond)
        elif isinstance(st, CFor):
            if isinstance(st.init, CExpr):
                _visit(st.init)
            _visit(st.cond)
            _visit(st.step)
        elif isinstance(st, CSwitch):
            _visit(st.expr)

    for st in _walk_stmts(stmt):
        _visit_stmt(st)
    return out


class FlatLayout:
    """Exact C ABI byte layout engine (`sizeof`, `alignof`, `offsetof`)."""

    def __init__(self, unit: CLiftUnit) -> None:
        self.structs: Dict[str, CStructDecl] = {}
        for s in unit.structs:
            if not s.is_forward or s.name not in self.structs:
                self.structs[s.name] = s
        self.unions: Dict[str, CUnionDecl] = {}
        for u in unit.unions:
            if not u.is_forward or u.name not in self.unions:
                self.unions[u.name] = u
        self._align_cache: Dict[CType, int] = {}
        self._sizeof_cache: Dict[CType, int] = {}
        self._layout_cache: Dict[CType, Tuple[int, int, Dict[str, Tuple[int, CType, Optional[int], Optional[int]]]]] = {}
        self.enum_consts: Dict[str, int] = {}
        for mc in unit.macro_consts:
            if isinstance(mc.value, int):
                self.enum_consts[mc.name] = mc.value
        for ed in unit.enums:
            val = 0
            for item in ed.items:
                nm, ev = item.name, item.value
                if ev is not None:
                    c = self.eval_const(ev)
                    if c is not None:
                        val = c
                self.enum_consts[nm] = val
                val += 1

    def eval_const(self, expr: Optional[CExpr]) -> Optional[int]:
        if expr is None:
            return None
        if isinstance(expr, CIntLit):
            return expr.value
        if isinstance(expr, CCharLit):
            return expr.value
        if isinstance(expr, CIdent):
            return self.enum_consts.get(expr.name)
        if isinstance(expr, CUnaryOp):
            v = self.eval_const(expr.operand)
            if v is None:
                return None
            if expr.op == "-":
                return -v
            if expr.op == "+":
                return v
            if expr.op == "~":
                return ~v
            if expr.op == "!":
                return 0 if v else 1
        if isinstance(expr, CBinOp):
            l = self.eval_const(expr.left)
            r = self.eval_const(expr.right)
            if l is None or r is None:
                return None
            if expr.op == "+":
                return l + r
            if expr.op == "-":
                return l - r
            if expr.op == "*":
                return l * r
            if expr.op == "<<":
                return l << r
            if expr.op == ">>":
                return l >> r
            if expr.op == "&":
                return l & r
            if expr.op == "|":
                return l | r
            if expr.op == "^":
                return l ^ r
            if expr.op == "<":
                return 1 if l < r else 0
            if expr.op == "<=":
                return 1 if l <= r else 0
            if expr.op == ">":
                return 1 if l > r else 0
            if expr.op == ">=":
                return 1 if l >= r else 0
            if expr.op == "==":
                return 1 if l == r else 0
            if expr.op == "!=":
                return 1 if l != r else 0
            if expr.op == "&&":
                return 1 if (l and r) else 0
            if expr.op == "||":
                return 1 if (l or r) else 0
            if expr.op in ("/", "%") and r != 0:
                q = abs(l) // abs(r)
                if (l < 0) != (r < 0):
                    q = -q
                return q if expr.op == "/" else (l - q * r)
        if isinstance(expr, CBuiltinTypesCompatible):
            return CType.prim("i32")
        if isinstance(expr, CBuiltinChooseExpr):
            c_val = self._eval_const_in_fn(expr.cond)
            if c_val is not None:
                return self._infer_ctype(expr.then_expr if c_val else expr.else_expr)
            tt = self._infer_ctype(expr.then_expr)
            et = self._infer_ctype(expr.else_expr)
            if tt is not None and (tt.ptr_depth > 0 or bool(tt.array_dims)):
                return tt
            if et is not None and (et.ptr_depth > 0 or bool(et.array_dims)):
                return et
            return _usual_arith(tt, et)
        if isinstance(expr, CTernary):
            c = self.eval_const(expr.cond)
            if c is not None:
                return self.eval_const(expr.then_expr if c else expr.else_expr)
            return None
        if isinstance(expr, CSizeof):
            if expr.target_type is not None:
                return self.sizeof_type(expr.target_type)
        if isinstance(expr, CAlignof):
            if expr.target_type is not None:
                return self.align_of(expr.target_type)
        if isinstance(expr, COffsetof):
            return self.offsetof_field(expr.target_type, expr.field)
        if isinstance(expr, CBuiltinTypesCompatible):
            return 1 if self.types_compatible(expr.type_a, expr.type_b) else 0
        if isinstance(expr, CBuiltinChooseExpr):
            c = self.eval_const(expr.cond)
            if c is not None:
                return self.eval_const(expr.then_expr if c else expr.else_expr)
            return None
        if isinstance(expr, CCast):
            return self.eval_const(expr.expr)
        return None

    def types_compatible(self, t1: CType, t2: CType, *, _top: bool = True) -> bool:
        """GCC `__builtin_types_compatible_p` static equivalence (ignores top-level qualifiers)."""
        if t1.kind == "typeof" or t2.kind == "typeof":
            return False
        if not _top and (t1.is_const != t2.is_const or t1.is_volatile != t2.is_volatile):
            return False
        if t1.ptr_depth != t2.ptr_depth:
            return False
        if t1.ptr_depth > 0:
            if t1.ptr_const != t2.ptr_const or t1.ptr_restrict != t2.ptr_restrict:
                return False
            base1 = replace(t1, ptr_depth=0, ptr_const=(), ptr_restrict=())
            base2 = replace(t2, ptr_depth=0, ptr_const=(), ptr_restrict=())
            return self.types_compatible(base1, base2, _top=False)
        if len(t1.array_dims) != len(t2.array_dims):
            return False
        for d1, d2 in zip(t1.array_dims, t2.array_dims):
            if d1 is not None and d2 is not None and d1 != d2:
                return False
        if t1.kind != t2.kind:
            return False
        if t1.kind in ("struct", "union", "enum"):
            if t1.name and t2.name:
                return t1.name == t2.name
            return t1.inline_fields == t2.inline_fields
        if t1.kind == "fn_ptr":
            if t1.is_variadic != t2.is_variadic or len(t1.params) != len(t2.params):
                return False
            if (t1.ret is None) != (t2.ret is None):
                return False
            if t1.ret is not None and t2.ret is not None and not self.types_compatible(t1.ret, t2.ret, _top=True):
                return False
            return all(self.types_compatible(p1, p2, _top=True) for p1, p2 in zip(t1.params, t2.params))
        c1 = (t1.c_name or "").replace("const", "").replace("volatile", "").strip()
        c2 = (t2.c_name or "").replace("const", "").replace("volatile", "").strip()
        if c1 and c2 and ((c1 == "char") != (c2 == "char")) and t1.bit_width == 8:
            return False
        return t1.bit_width == t2.bit_width and t1.is_signed == t2.is_signed

    def scalar_zc_type(self, ty: CType) -> str:
        if ty.is_pointer or ty.is_array or ty.kind == "fn_ptr":
            return "u32"
        if ty.kind == "void":
            return "void"
        if ty.kind == "enum":
            return "i32"
        if ty.kind == "bool":
            return "bool"
        if ty.kind == "usize":
            return "u64"
        if ty.kind in ("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64"):
            return ty.kind
        if ty.kind in ("struct", "union"):
            return "u32"
        return "i64"

    def align_of(self, ty: CType) -> int:
        cached = self._align_cache.get(ty)
        if cached is not None:
            return cached
        res = self._align_of_uncached(ty)
        self._align_cache[ty] = res
        return res

    def _align_of_uncached(self, ty: CType) -> int:
        if ty.declarator is not None:
            if isinstance(ty.declarator, (CPtrNode, CFuncNode)):
                return 4
            if isinstance(ty.declarator, CArrayNode):
                return self.align_of(ty.pointee())
        if ty.array_dims:
            return self.align_of(replace(ty, array_dims=ty.array_dims[1:]))
        if ty.ptr_depth > 0 or ty.kind == "fn_ptr":
            return 4
        if ty.kind in ("i8", "u8", "bool"):
            return 1
        if ty.kind in ("i16", "u16"):
            return 2
        if ty.kind in ("i32", "u32", "f32", "enum"):
            return 4
        if ty.kind in ("i64", "u64", "f64", "i128", "u128"):
            return 8
        if ty.kind in ("struct", "union"):
            fields = self._fields_of(ty)
            if not fields:
                return 8
            return max((self.align_of(f.type) for f in fields), default=1)
        return 8

    def _fields_of(self, ty: CType) -> Tuple[CField, ...]:
        if ty.inline_fields:
            return ty.inline_fields
        if ty.kind == "struct" and ty.name and ty.name in self.structs:
            return self.structs[ty.name].fields
        if ty.kind == "union" and ty.name and ty.name in self.unions:
            return self.unions[ty.name].fields
        return ()

    def sizeof_type(self, ty: CType) -> int:
        cached = self._sizeof_cache.get(ty)
        if cached is not None:
            return cached
        res = self._sizeof_type_uncached(ty)
        self._sizeof_cache[ty] = res
        return res

    def _sizeof_type_uncached(self, ty: CType) -> int:
        if ty.declarator is not None:
            if isinstance(ty.declarator, (CPtrNode, CFuncNode)):
                return 4
            if isinstance(ty.declarator, CArrayNode):
                if ty.declarator.length is None:
                    return 0
                return ty.declarator.length * self.sizeof_type(ty.pointee())
        if ty.array_dims:
            total = 1
            for d in ty.array_dims:
                if d is None:
                    return 0
                total *= d
            return total * self.sizeof_type(replace(ty, array_dims=()))
        if ty.ptr_depth > 0 or ty.kind == "fn_ptr":
            return 4
        if ty.kind in ("i8", "u8", "bool", "void"):
            return 1
        if ty.kind in ("i16", "u16"):
            return 2
        if ty.kind in ("i32", "u32", "f32", "enum"):
            return 4
        if ty.kind in ("i64", "u64", "f64"):
            return 8
        if ty.kind in ("i128", "u128"):
            return 16
        if ty.kind == "union":
            fields = self._fields_of(ty)
            if not fields:
                return 8
            sz = max((self.sizeof_type(f.type) for f in fields), default=1)
            al = max((self.align_of(f.type) for f in fields), default=1)
            return _align_up(sz, al)
        if ty.kind == "struct":
            sz, _al, _entries = self._compute_struct_layout(ty)
            return sz
        return 8

    def _compute_struct_layout(self, ty: CType) -> Tuple[int, int, Dict[str, Tuple[int, CType, Optional[int], Optional[int]]]]:
        cached = self._layout_cache.get(ty)
        if cached is not None:
            return cached
        res = self._compute_struct_layout_uncached(ty)
        self._layout_cache[ty] = res
        return res

    def _compute_struct_layout_uncached(self, ty: CType) -> Tuple[int, int, Dict[str, Tuple[int, CType, Optional[int], Optional[int]]]]:
        """Compute System V ABI struct layout including packed bitfields."""
        fields = self._fields_of(ty)
        if not fields:
            return 8, 8, {}
        entries: Dict[str, Tuple[int, CType, Optional[int], Optional[int]]] = {}
        bit_cursor = 0
        max_al = 1
        for f in fields:
            fa = self.align_of(f.type)
            fs = self.sizeof_type(f.type)
            if fa > max_al:
                max_al = fa
            if f.bitfield_width is not None:
                w = f.bitfield_width
                unit_bits = max(1, fs) * 8
                if w == 0:
                    bit_cursor = _align_up(bit_cursor, unit_bits)
                    continue
                unit_start = (bit_cursor // unit_bits) * unit_bits
                if bit_cursor + w > unit_start + unit_bits:
                    bit_cursor = unit_start + unit_bits
                    unit_start = bit_cursor
                byte_off = unit_start // 8
                bit_off = bit_cursor - unit_start
                if f.name:
                    entries[f.name] = (byte_off, f.type, bit_off, w)
                bit_cursor += w
            else:
                byte_off = _align_up((bit_cursor + 7) // 8, fa)
                if f.name:
                    entries[f.name] = (byte_off, f.type, None, None)
                if f.is_anonymous and f.type.kind in ("struct", "union"):
                    self._collect_anon_entries(f.type, byte_off, entries)
                bit_cursor = (byte_off + fs) * 8
        total_sz = _align_up((bit_cursor + 7) // 8, max_al)
        return total_sz, max_al, entries

    def _collect_anon_entries(
        self,
        ty: CType,
        base_off: int,
        out: Dict[str, Tuple[int, CType, Optional[int], Optional[int]]],
    ) -> None:
        """Recursively flatten arbitrarily nested anonymous struct/union members."""
        if ty.kind == "struct":
            _sz, _al, sub_entries = self._compute_struct_layout(ty)
            for name, (off, fty, bo, bw) in sub_entries.items():
                out[name] = (base_off + off, fty, bo, bw)
            return
        if ty.kind == "union":
            for sf in self._fields_of(ty):
                if sf.name:
                    bw = sf.bitfield_width
                    bo = 0 if bw is not None else None
                    out[sf.name] = (base_off, sf.type, bo, bw)
                if sf.is_anonymous and sf.type.kind in ("struct", "union"):
                    self._collect_anon_entries(sf.type, base_off, out)

    def bitfield_info(self, ty: CType, field_name: str) -> Optional[Tuple[int, CType, Optional[int], Optional[int]]]:
        """Return `(byte_offset, field_ctype, bit_offset, bit_width)` for `field_name`."""
        fields = self._fields_of(ty)
        if not fields:
            return None
        if ty.kind == "union":
            for f in fields:
                if f.name == field_name:
                    bw = f.bitfield_width
                    bo = 0 if bw is not None else None
                    return 0, f.type, bo, bw
                if f.is_anonymous and f.type.kind in ("struct", "union"):
                    sub = self.bitfield_info(f.type, field_name)
                    if sub is not None:
                        return sub
            return None
        _sz, _al, entries = self._compute_struct_layout(ty)
        return entries.get(field_name)

    def field_info(self, ty: CType, field_name: str) -> Optional[Tuple[int, CType]]:
        """Return `(byte_offset, field_ctype)` for `field_name` in struct/union `ty`."""
        info = self.bitfield_info(ty, field_name)
        if info is None:
            return None
        return info[0], info[1]

    def offsetof_field(self, ty: CType, field: str) -> Optional[int]:
        """Resolve `offsetof(ty, field)` including nested anon structs/unions and designator chains."""
        if "." in field or "[" in field:
            desig = field if field.startswith((".", "[")) else ("." + field)
            rd = self.resolve_designator_chain(ty, desig)
            return rd[0] if rd is not None else None
        fi = self.field_info(ty, field)
        return fi[0] if fi is not None else None

    def resolve_struct_init_items(self, ty: CType, init: CInitList) -> List[Tuple[str, CExpr]]:
        fields = [f for f in self._fields_of(ty) if f.name or f.bitfield_width is None]
        name_to_idx = {f.name: i for i, f in enumerate(fields) if f.name}
        pos_idx = 0
        out: List[Tuple[str, CExpr]] = []
        for idx, item in enumerate(init.items):
            desig = init.designators[idx] if idx < len(init.designators) else ""
            if desig and desig.startswith("."):
                fname = desig[1:].split(".", 1)[0].split("[", 1)[0]
                if fname in name_to_idx:
                    pos_idx = name_to_idx[fname]
                    out.append((fname, item))
                    pos_idx += 1
                    continue
            if pos_idx < len(fields):
                fname = fields[pos_idx].name
                if fname:
                    out.append((fname, item))
                pos_idx += 1
        return out

    def resolve_designator_chain(
        self, base_ty: CType, desig: str
    ) -> Optional[Tuple[int, CType, Optional[int], Optional[int]]]:
        """Parse a C99 designator chain like `.arr[2]`, `.in.x`, `[1]`, or `.a[1].b`."""
        cur_off = 0
        cur_ty = base_ty
        bit_off: Optional[int] = None
        bit_w: Optional[int] = None
        i = 0
        n = len(desig)
        while i < n:
            if desig[i] == ".":
                j = i + 1
                while j < n and desig[j] not in ".[":
                    j += 1
                fname = desig[i + 1 : j]
                if not fname:
                    return None
                bi = self.bitfield_info(cur_ty, fname)
                if bi is None:
                    return None
                foff, fty, fbo, fbw = bi
                cur_off += foff
                cur_ty = fty
                bit_off = fbo
                bit_w = fbw
                i = j
            elif desig[i] == "[":
                rb = desig.find("]", i + 1)
                if rb < 0 or not cur_ty.array_dims:
                    return None
                idx_s = desig[i + 1 : rb].strip()
                try:
                    idx_v = int(idx_s, 0)
                except ValueError:
                    return None
                if idx_v < 0:
                    return None
                elem_ty = replace(cur_ty, array_dims=cur_ty.array_dims[1:])
                esz = max(1, self.sizeof_type(elem_ty))
                cur_off += idx_v * esz
                cur_ty = elem_ty
                bit_off = None
                bit_w = None
                i = rb + 1
            else:
                return None
        return (cur_off, cur_ty, bit_off, bit_w)

    @staticmethod
    def pack_bytes_init(base_addr: int, raw: bytes, out: List[str], indent: str = "") -> None:
        off = 0
        n_raw = len(raw)
        while off + 8 <= n_raw:
            w = int.from_bytes(raw[off:off + 8], "little")
            if w != 0:
                out.append(f"{indent}mmu_st_u64({base_addr + off}u32, {w}u64)")
            off += 8
        while off < n_raw:
            b = raw[off]
            if b != 0:
                out.append(f"{indent}mmu_st_u8({base_addr + off}u32, {b}u8)")
            off += 1


_FLAT_MEM_RUNTIME = """
struct _ZcFlatMem {
    sp: u32,
    stack_limit: u32,
    heap_base: u32,
    heap_ptr: u32,
    heap_end: u32,
    heap_max: u32,
}

fn _zc_flat_alloca(m: &_ZcFlatMem, size: u32, align: u32) -> u32 {
    a: u32 := (align > 1u32) ? align : 1u32
    aligned: u32 := m.sp
    if (a & (a -% 1u32)) == 0u32 {
        mask: u32 := a -% 1u32
        aligned = (m.sp +% mask) & (~mask)
    } else {
        rem: u32 := m.sp % a
        aligned = (rem == 0u32) ? m.sp : (m.sp +% (a -% rem))
    }
    sz: u32 := (size > 0u32) ? size : 1u32
    if aligned < m.sp || sz > m.stack_limit || aligned > (m.stack_limit -% sz) {
        mmu_trap()
    }
    m.sp = aligned +% sz
    return aligned
}

#[always_inline]
fn _zc_flat_bin_for(asz: u64) -> u32 {
    if asz <= 16u64 { return 0u32 }
    if asz <= 32u64 { return 1u32 }
    if asz <= 48u64 { return 2u32 }
    if asz <= 64u64 { return 3u32 }
    if asz <= 96u64 { return 4u32 }
    if asz <= 128u64 { return 5u32 }
    if asz <= 192u64 { return 6u32 }
    if asz <= 256u64 { return 7u32 }
    if asz <= 512u64 { return 8u32 }
    if asz <= 1024u64 { return 9u32 }
    if asz <= 2048u64 { return 10u32 }
    if asz <= 4096u64 { return 11u32 }
    if asz <= 8192u64 { return 12u32 }
    if asz <= 16384u64 { return 13u32 }
    if asz <= 32768u64 { return 14u32 }
    return 15u32
}

#[always_inline]
fn _zc_flat_class_size(asz: u64) -> u64 {
    if asz <= 16u64 { return 16u64 }
    if asz <= 32u64 { return 32u64 }
    if asz <= 48u64 { return 48u64 }
    if asz <= 64u64 { return 64u64 }
    if asz <= 96u64 { return 96u64 }
    if asz <= 128u64 { return 128u64 }
    if asz <= 192u64 { return 192u64 }
    if asz <= 256u64 { return 256u64 }
    if asz <= 512u64 { return 512u64 }
    if asz <= 1024u64 { return 1024u64 }
    if asz <= 2048u64 { return 2048u64 }
    if asz <= 4096u64 { return 4096u64 }
    if asz <= 8192u64 { return 8192u64 }
    if asz <= 16384u64 { return 16384u64 }
    if asz <= 32768u64 { return 32768u64 }
    return asz
}

#[always_inline]
fn _zc_flat_canary(paddr: u32) -> u64 {
    return ((u64(paddr) *% 0x9E3779B97F4A7C15u64) ^ 0x5A4343414E415259u64) & 0xFFFFFFFFFFFFFF00u64
}

#[always_inline]
fn _zc_flat_push_free(m: &_ZcFlatMem, paddr: u32, bsz: u32) {
    moff: u32 := paddr -% m.heap_base
    bin: u32 := _zc_flat_bin_for(u64(bsz))
    hoff: u32 := bin << 2u32
    old_h: u32 := mmu_meta_ld_u32(hoff)
    mmu_meta_st_u64(moff +% 8u32, 0x46524545u64 | (u64(old_h) << 32u64))
    mmu_meta_st_u32(hoff, paddr)
}

#[noinline]
fn _zc_flat_q_evict(m: &_ZcFlatMem) {
    q_head: u32 := mmu_meta_ld_u32(320u32)
    q_cnt: u32 := mmu_meta_ld_u32(324u32)
    q_bytes: u32 := mmu_meta_ld_u32(328u32)
    if q_cnt == 0u32 {
        return
    }
    vp: u32 := mmu_meta_ld_u32(64u32 +% (q_head << 2u32))
    mmu_meta_st_u32(320u32, (q_head +% 1u32) & 63u32)
    mmu_meta_st_u32(324u32, q_cnt -% 1u32)
    voff: u32 := vp -% m.heap_base
    vbsz: u32 := u32(mmu_meta_ld_u64(voff))
    if u32(mmu_meta_ld_u64(voff +% 8u32)) != 0x51554152u32 || mmu_check_zero(vp, u64(vbsz)) == 0u32 {
        mmu_trap()
        return
    }
    mmu_meta_st_u32(328u32, q_bytes -% vbsz)
    _zc_flat_push_free(m, vp, vbsz)
}

#[noinline]
fn _zc_flat_malloc_slow(m: &_ZcFlatMem, size: u64, asz: u64, bin: u32) -> u32 {
    if bin >= 15u32 {
        prev_p: u32 := 0u32
        cur: u32 := mmu_meta_ld_u32(60u32)
        for _lf in 0..64 {
            if cur == 0u32 {
                stop
            }
            moff: u32 := cur -% m.heap_base
            w0: u64 := mmu_meta_ld_u64(moff)
            bsz: u32 := u32(w0)
            w1: u64 := mmu_meta_ld_u64(moff +% 8u32)
            nxt: u32 := u32(w1 >> 32u64)
            if u64(bsz) >= asz {
                if u32(w1) != 0x46524545u32 || mmu_check_zero(cur, u64(bsz)) == 0u32 {
                    mmu_trap()
                    return 0u32
                }
                if prev_p == 0u32 {
                    mmu_meta_st_u32(60u32, nxt)
                } else {
                    poff: u32 := (prev_p -% m.heap_base) +% 8u32
                    pw1: u64 := mmu_meta_ld_u64(poff)
                    mmu_meta_st_u64(poff, (pw1 & 0xFFFFFFFFu64) | (u64(nxt) << 32u64))
                }
                mmu_meta_st_u64(moff, (w0 & 0xFFFFFFFFu64) | (u64(u32(size)) << 32u64))
                mmu_meta_st_u64(moff +% 8u32, 0x4C495645u64)
                mmu_st_u64(cur +% u32(size), _zc_flat_canary(cur))
                return cur
            }
            prev_p = cur
            cur = nxt
        }
    }
    next_end: u64 := u64(m.heap_ptr) +% asz
    if next_end < u64(m.heap_ptr) || next_end > u64(m.heap_max) {
        return 0u32
    }
    if next_end > u64(m.heap_end) {
        grow_to: u64 := (next_end +% 65535u64) & (~65535u64)
        if grow_to < next_end {
            return 0u32
        }
        if grow_to > u64(m.heap_max) {
            grow_to = u64(m.heap_max)
        }
        if grow_to < next_end || mmu_arena_grow_heap(m.heap_end, u32(grow_to)) == 0u32 {
            return 0u32
        }
        m.heap_end = u32(grow_to)
    }
    paddr: u32 := m.heap_ptr
    moff: u32 := paddr -% m.heap_base
    m.heap_ptr = u32(next_end)
    mmu_meta_st_u64(moff, u64(u32(asz)) | (u64(u32(size)) << 32u64))
    mmu_meta_st_u64(moff +% 8u32, 0x4C495645u64)
    mmu_st_u64(paddr +% u32(size), _zc_flat_canary(paddr))
    return paddr
}

fn _zc_flat_malloc(m: &_ZcFlatMem, size: u64) -> u32 {
    max_span: u64 := u64(m.heap_max -% m.heap_base)
    if size > max_span {
        return 0u32
    }
    need: u64 := size +% 8u64
    if need < size || need > max_span {
        return 0u32
    }
    asz: u64 := (need +% 15u64) & (~15u64)
    if asz < need || asz > max_span {
        return 0u32
    }
    bin: u32 := _zc_flat_bin_for(asz)
    if bin < 15u32 {
        asz = _zc_flat_class_size(asz)
        hoff: u32 := bin << 2u32
        head: u32 := mmu_meta_ld_u32(hoff)
        if head != 0u32 {
            moff: u32 := head -% m.heap_base
            w0: u64 := mmu_meta_ld_u64(moff)
            w1: u64 := mmu_meta_ld_u64(moff +% 8u32)
            bsz: u32 := u32(w0)
            if bsz != u32(asz) || u32(w1) != 0x46524545u32 || mmu_check_zero(head, asz) == 0u32 {
                mmu_trap()
                return 0u32
            }
            nxt: u32 := u32(w1 >> 32u64)
            mmu_meta_st_u32(hoff, nxt)
            mmu_meta_st_u64(moff, (w0 & 0xFFFFFFFFu64) | (u64(u32(size)) << 32u64))
            mmu_meta_st_u64(moff +% 8u32, 0x4C495645u64)
            mmu_st_u64(head +% u32(size), _zc_flat_canary(head))
            return head
        }
        next_end: u64 := u64(m.heap_ptr) +% asz
        if next_end >= u64(m.heap_ptr) && next_end <= u64(m.heap_end) {
            paddr: u32 := m.heap_ptr
            moff: u32 := paddr -% m.heap_base
            m.heap_ptr = u32(next_end)
            mmu_meta_st_u64(moff, u64(u32(asz)) | (u64(u32(size)) << 32u64))
            mmu_meta_st_u64(moff +% 8u32, 0x4C495645u64)
            mmu_st_u64(paddr +% u32(size), _zc_flat_canary(paddr))
            return paddr
        }
    }
    return _zc_flat_malloc_slow(m, size, asz, bin)
}

#[noinline]
fn _zc_flat_calloc(m: &_ZcFlatMem, nmemb: u64, size: u64) -> u32 {
    max_span: u64 := u64(m.heap_max -% m.heap_base)
    if nmemb != 0u64 && size > (max_span / nmemb) {
        return 0u32
    }
    tot: u64 := nmemb *% size
    p: u32 := _zc_flat_malloc(m, tot)
    if p == 0u32 {
        return 0u32
    }
    mmu_memset(p, 0u8, tot)
    return p
}

#[noinline]
fn _zc_flat_free_slow(m: &_ZcFlatMem, paddr: u32, moff: u32, bsz: u32) {
    if bsz > 4194304u32 {
        _zc_flat_push_free(m, paddr, bsz)
        return
    }
    q_cnt: u32 := mmu_meta_ld_u32(324u32)
    q_bytes: u32 := mmu_meta_ld_u32(328u32)
    if q_cnt >= 64u32 || (u64(q_bytes) +% u64(bsz)) > 4194304u64 {
        for _ev in 0..64 {
            _zc_flat_q_evict(m)
            q_cnt = mmu_meta_ld_u32(324u32)
            q_bytes = mmu_meta_ld_u32(328u32)
            if q_cnt < 64u32 && (u64(q_bytes) +% u64(bsz)) <= 4194304u64 {
                stop
            }
        }
    }
    q_head: u32 := mmu_meta_ld_u32(320u32)
    tail: u32 := (q_head +% q_cnt) & 63u32
    mmu_meta_st_u64(moff +% 8u32, 0x51554152u64)
    mmu_meta_st_u32(64u32 +% (tail << 2u32), paddr)
    mmu_meta_st_u32(324u32, q_cnt +% 1u32)
    mmu_meta_st_u32(328u32, q_bytes +% bsz)
}

#[noinline]
fn _zc_flat_free(m: &_ZcFlatMem, paddr: u32) {
    if paddr == 0u32 {
        return
    }
    min_p: u32 := m.heap_base +% 512u32
    if paddr < min_p || paddr >= m.heap_ptr || (paddr & 15u32) != 0u32 {
        mmu_trap()
        return
    }
    moff: u32 := paddr -% m.heap_base
    w0: u64 := mmu_meta_ld_u64(moff)
    bsz: u32 := u32(w0)
    req: u32 := u32(w0 >> 32u64)
    st: u32 := u32(mmu_meta_ld_u64(moff +% 8u32))
    if st != 0x4C495645u32 || bsz < 16u32 || (bsz & 15u32) != 0u32 || req > (bsz -% 8u32) || (u64(paddr) +% u64(bsz)) > u64(m.heap_ptr) {
        mmu_trap()
        return
    }
    if mmu_ld_u64(paddr +% req) != _zc_flat_canary(paddr) {
        mmu_trap()
        return
    }
    mmu_memset(paddr, 0u8, u64(bsz))
    if bsz > 4194304u32 {
        _zc_flat_free_slow(m, paddr, moff, bsz)
        return
    }
    q_cnt: u32 := mmu_meta_ld_u32(324u32)
    q_bytes: u32 := mmu_meta_ld_u32(328u32)
    if q_cnt == 64u32 {
        q_head: u32 := mmu_meta_ld_u32(320u32)
        vp: u32 := mmu_meta_ld_u32(64u32 +% (q_head << 2u32))
        voff: u32 := vp -% m.heap_base
        vbsz: u32 := u32(mmu_meta_ld_u64(voff))
        if u32(mmu_meta_ld_u64(voff +% 8u32)) != 0x51554152u32 || mmu_check_zero(vp, u64(vbsz)) == 0u32 {
            mmu_trap()
            return
        }
        nq_bytes: u32 := q_bytes -% vbsz
        _zc_flat_push_free(m, vp, vbsz)
        if (u64(nq_bytes) +% u64(bsz)) <= 4194304u64 {
            mmu_meta_st_u64(moff +% 8u32, 0x51554152u64)
            mmu_meta_st_u32(64u32 +% (q_head << 2u32), paddr)
            mmu_meta_st_u32(320u32, (q_head +% 1u32) & 63u32)
            mmu_meta_st_u32(328u32, nq_bytes +% bsz)
            return
        }
        mmu_meta_st_u32(320u32, (q_head +% 1u32) & 63u32)
        mmu_meta_st_u32(324u32, 63u32)
        mmu_meta_st_u32(328u32, nq_bytes)
    }
    _zc_flat_free_slow(m, paddr, moff, bsz)
}

#[noinline]
fn _zc_flat_realloc(m: &_ZcFlatMem, paddr: u32, new_size: u64) -> u32 {
    if paddr == 0u32 {
        return _zc_flat_malloc(m, new_size)
    }
    if new_size == 0u64 {
        _zc_flat_free(m, paddr)
        return 0u32
    }
    max_span: u64 := u64(m.heap_max -% m.heap_base)
    if new_size > max_span {
        return 0u32
    }
    min_p: u32 := m.heap_base +% 512u32
    if paddr < min_p || paddr >= m.heap_ptr || (paddr & 15u32) != 0u32 {
        mmu_trap()
        return 0u32
    }
    moff: u32 := paddr -% m.heap_base
    w0: u64 := mmu_meta_ld_u64(moff)
    bsz: u32 := u32(w0)
    old_req: u32 := u32(w0 >> 32u64)
    st: u32 := u32(mmu_meta_ld_u64(moff +% 8u32))
    if st != 0x4C495645u32 || bsz < 16u32 || (bsz & 15u32) != 0u32 || old_req > (bsz -% 8u32) || (u64(paddr) +% u64(bsz)) > u64(m.heap_ptr) {
        mmu_trap()
        return 0u32
    }
    if mmu_ld_u64(paddr +% old_req) != _zc_flat_canary(paddr) {
        mmu_trap()
        return 0u32
    }
    need: u64 := new_size +% 8u64
    if need >= new_size && need <= u64(bsz) {
        mmu_meta_st_u64(moff, (w0 & 0xFFFFFFFFu64) | (u64(u32(new_size)) << 32u64))
        mmu_st_u64(paddr +% u32(new_size), _zc_flat_canary(paddr))
        return paddr
    }
    if need >= new_size && need <= max_span && (u64(paddr) +% u64(bsz)) == u64(m.heap_ptr) {
        asz: u64 := (need +% 15u64) & (~15u64)
        bin: u32 := _zc_flat_bin_for(asz)
        if bin < 15u32 {
            asz = _zc_flat_class_size(asz)
        }
        next_end: u64 := u64(paddr) +% asz
        if asz >= need && next_end >= u64(paddr) && next_end <= u64(m.heap_max) {
            if next_end > u64(m.heap_end) {
                grow_to: u64 := (next_end +% 65535u64) & (~65535u64)
                if grow_to < next_end {
                    return 0u32
                }
                if grow_to > u64(m.heap_max) {
                    grow_to = u64(m.heap_max)
                }
                if grow_to < next_end || mmu_arena_grow_heap(m.heap_end, u32(grow_to)) == 0u32 {
                    return 0u32
                }
                m.heap_end = u32(grow_to)
            }
            mmu_meta_st_u64(moff, u64(u32(asz)) | (u64(u32(new_size)) << 32u64))
            m.heap_ptr = u32(next_end)
            mmu_st_u64(paddr +% u32(new_size), _zc_flat_canary(paddr))
            return paddr
        }
    }
    dst: u32 := _zc_flat_malloc(m, new_size)
    if dst == 0u32 {
        return 0u32
    }
    n: u64 := (u64(old_req) < new_size) ? u64(old_req) : new_size
    mmu_memcpy(dst, paddr, n)
    _zc_flat_free(m, paddr)
    return dst
}

fn _zc_flat_memcpy(m: &_ZcFlatMem, dst: u32, src: u32, n: u64) -> u32 {
    mmu_memcpy(dst, src, n)
    return dst
}

fn _zc_flat_memmove(m: &_ZcFlatMem, dst: u32, src: u32, n: u64) -> u32 {
    mmu_memmove(dst, src, n)
    return dst
}

fn _zc_flat_memset(m: &_ZcFlatMem, dst: u32, val: u8, n: u64) -> u32 {
    mmu_memset(dst, val, n)
    return dst
}

fn _zc_flat_memcmp(m: &_ZcFlatMem, a: u32, b: u32, n: u64) -> i32 {
    return mmu_memcmp(a, b, n)
}

fn _zc_flat_strlen(m: &_ZcFlatMem, s: u32) -> u64 {
    for _se in 0u32..4096u32 {
        for _si in 0u32..4096u32 {
            idx: u32 := (_se << 12u32) | _si
            if mmu_ld_u8(s +% idx) == 0u8 {
                return u64(idx)
            }
        }
    }
    mmu_trap()
    return 0u64
}

fn _zc_flat_strcmp(m: &_ZcFlatMem, a: u32, b: u32) -> i32 {
    for _se in 0u32..4096u32 {
        for _si in 0u32..4096u32 {
            idx: u32 := (_se << 12u32) | _si
            ca: u8 := mmu_ld_u8(a +% idx)
            cb: u8 := mmu_ld_u8(b +% idx)
            if ca != cb || ca == 0u8 {
                return i32(ca) - i32(cb)
            }
        }
    }
    mmu_trap()
    return 0i32
}

fn _zc_flat_strncmp(m: &_ZcFlatMem, a: u32, b: u32, n: u64) -> i32 {
    for i in 0u64..n {
        ca: u8 := mmu_ld_u8(a +% u32(i))
        cb: u8 := mmu_ld_u8(b +% u32(i))
        if ca != cb || ca == 0u8 {
            return i32(ca) - i32(cb)
        }
    }
    return 0i32
}

fn _zc_flat_strcpy(m: &_ZcFlatMem, dst: u32, src: u32) -> u32 {
    for _se in 0u32..4096u32 {
        for _si in 0u32..4096u32 {
            idx: u32 := (_se << 12u32) | _si
            ch: u8 := mmu_ld_u8(src +% idx)
            mmu_st_u8(dst +% idx, ch)
            if ch == 0u8 {
                return dst
            }
        }
    }
    mmu_trap()
    return dst
}

fn _zc_flat_strncpy(m: &_ZcFlatMem, dst: u32, src: u32, n: u64) -> u32 {
    ended: bool := false
    for i in 0u64..n {
        if !ended {
            ch: u8 := mmu_ld_u8(src +% u32(i))
            mmu_st_u8(dst +% u32(i), ch)
            if ch == 0u8 {
                ended = true
            }
        } else {
            mmu_st_u8(dst +% u32(i), 0u8)
        }
    }
    return dst
}

fn _zc_flat_strchr(m: &_ZcFlatMem, s: u32, c: i32) -> u32 {
    target: u8 := u8(c)
    for _se in 0u32..4096u32 {
        for _si in 0u32..4096u32 {
            idx: u32 := (_se << 12u32) | _si
            ch: u8 := mmu_ld_u8(s +% idx)
            if ch == target {
                return s +% idx
            }
            if ch == 0u8 {
                return 0u32
            }
        }
    }
    mmu_trap()
    return 0u32
}

fn _zc_flat_floor(x: f64) -> f64 {
    if x != x { return x }
    if x >= 4503599627370496.0 || x <= -4503599627370496.0 { return x }
    t: i64 := i64(x)
    d: f64 := f64(t)
    if d > x { return d - 1.0 }
    return d
}

fn _zc_bu_zero(a: &u32[129]) {
    a[128] = 0u32
}

fn _zc_bu_set_u64(a: &u32[129], v: u64) {
    if v == 0u64 {
        a[128] = 0u32
        return
    }
    a[0] = u32(v & 0xFFFFFFFFu64)
    hi: u32 := u32(v >> 32u64)
    if hi != 0u32 {
        a[1] = hi
        a[128] = 2u32
    } else {
        a[128] = 1u32
    }
}

fn _zc_bu_is_zero(a: &u32[129]) -> bool {
    return a[128] == 0u32
}

fn _zc_bu_copy(dst: &u32[129], src: &u32[129]) {
    n: i64 := i64(src[128])
    for i in 0..n {
        dst[i] = src[i]
    }
    dst[128] = src[128]
}

fn _zc_bu_bitlen(a: &u32[129]) -> i64 {
    n: i64 := i64(a[128])
    if n == 0i64 { return 0i64 }
    idx: i64 := n - 1i64
    tmp: u32 := a[idx]
    bl: i64 := 0i64
    for _b in 0..32 {
        if tmp == 0u32 { stop }
        tmp = tmp >> 1u32
        bl = bl + 1i64
    }
    return idx * 32i64 + bl
}

fn _zc_bu_cmp(a: &u32[129], b: &u32[129]) -> i32 {
    na: u32 := a[128]
    nb: u32 := b[128]
    if na > nb { return 1i32 }
    if na < nb { return -1i32 }
    n: i64 := i64(na)
    for k in 0..n {
        idx: i64 := n - 1i64 - k
        if a[idx] > b[idx] { return 1i32 }
        if a[idx] < b[idx] { return -1i32 }
    }
    return 0i32
}

fn _zc_bu_sub(a: &u32[129], b: &u32[129]) {
    na: i64 := i64(a[128])
    nb: i64 := i64(b[128])
    borrow: u64 := 0u64
    for i in 0..na {
        av: u64 := u64(a[i])
        bv: u64 := ((i < nb) ? u64(b[i]) : 0u64) +% borrow
        if av < bv {
            a[i] = u32((av +% 4294967296u64) -% bv)
            borrow = 1u64
        } else {
            a[i] = u32(av -% bv)
            borrow = 0u64
        }
    }
    for _t in 0..128 {
        if na <= 0i64 || a[na - 1i64] != 0u32 { stop }
        na = na - 1i64
    }
    a[128] = u32(na)
}

fn _zc_bu_mul_add_u32(a: &u32[129], mul: u32, add_v: u32) {
    n: i64 := i64(a[128])
    carry: u64 := u64(add_v)
    m64: u64 := u64(mul)
    for i in 0..n {
        prod: u64 := u64(a[i]) *% m64 +% carry
        a[i] = u32(prod & 0xFFFFFFFFu64)
        carry = prod >> 32u64
    }
    if carry != 0u64 && n < 128i64 {
        a[n] = u32(carry)
        n = n + 1i64
    }
    for _t in 0..128 {
        if n <= 0i64 || a[n - 1i64] != 0u32 { stop }
        n = n - 1i64
    }
    a[128] = u32(n)
}

fn _zc_bu_mul_pow10(a: &u32[129], exp10: i64) {
    if a[128] == 0u32 { return }
    rem: i64 := exp10
    for _c in 0..160 {
        if rem < 9i64 { stop }
        _zc_bu_mul_add_u32(a, 1000000000u32, 0u32)
        rem = rem - 9i64
    }
    p: u32 := 1u32
    for _r in 0..9 {
        if rem <= 0i64 { stop }
        p = p *% 10u32
        rem = rem - 1i64
    }
    if p > 1u32 {
        _zc_bu_mul_add_u32(a, p, 0u32)
    }
}

fn _zc_bu_div_u32(a: &u32[129], d: u32) -> u32 {
    n: i64 := i64(a[128])
    rem: u64 := 0u64
    d64: u64 := u64(d)
    for k in 0..n {
        idx: i64 := n - 1i64 - k
        cur: u64 := (rem << 32u64) | u64(a[idx])
        q: u64 := cur / d64
        rem = cur -% (q *% d64)
        a[idx] = u32(q)
    }
    for _t in 0..128 {
        if n <= 0i64 || a[n - 1i64] != 0u32 { stop }
        n = n - 1i64
    }
    a[128] = u32(n)
    return u32(rem)
}

fn _zc_bu_shl(a: &u32[129], shift: i64) {
    n: i64 := i64(a[128])
    if n == 0i64 || shift <= 0i64 { return }
    wshift: i64 := shift / 32i64
    bshift: u32 := u32(shift % 32i64)
    if wshift >= 128i64 {
        a[128] = 0u32
        return
    }
    new_n: i64 := n + wshift
    if new_n > 128i64 { new_n = 128i64 }
    if wshift > 0i64 {
        for k in 0..new_n {
            dst: i64 := new_n - 1i64 - k
            src: i64 := dst - wshift
            if src >= 0i64 { a[dst] = a[src] } else { a[dst] = 0u32 }
        }
    }
    if bshift > 0u32 {
        rshift: u32 := 32u32 -% bshift
        carry: u32 := 0u32
        for i in 0..new_n {
            cur: u32 := a[i]
            a[i] = (cur << bshift) | carry
            carry = cur >> rshift
        }
        if carry != 0u32 && new_n < 128i64 {
            a[new_n] = carry
            new_n = new_n + 1i64
        }
    }
    for _t in 0..128 {
        if new_n <= 0i64 || a[new_n - 1i64] != 0u32 { stop }
        new_n = new_n - 1i64
    }
    a[128] = u32(new_n)
}

fn _zc_bu_shr1(a: &u32[129]) {
    n: i64 := i64(a[128])
    carry: u32 := 0u32
    for k in 0..n {
        idx: i64 := n - 1i64 - k
        cur: u32 := a[idx]
        a[idx] = (cur >> 1u32) | carry
        carry = cur << 31u32
    }
    if n > 0i64 && a[n - 1i64] == 0u32 {
        n = n - 1i64
    }
    a[128] = u32(n)
}

fn _zc_bu_div_digit(rem: &u32[129], den: &u32[129]) -> u8 {
    _zc_bu_mul_add_u32(rem, 10u32, 0u32)
    d: u8 := 0u8
    for _t in 0..9 {
        if _zc_bu_cmp(rem, den) < 0i32 { stop }
        _zc_bu_sub(rem, den)
        d = d + 1u8
    }
    return d
}

fn _zc_bu_round_bits(sign: u64, num: &u32[129], den: &u32[129]) -> f64 {
    bl_n: i64 := _zc_bu_bitlen(num)
    bl_d: i64 := _zc_bu_bitlen(den)
    if bl_n == 0i64 { return f64_from_bits(sign) }
    e2: i64 := bl_n - bl_d
    if e2 > 1025i64 { return f64_from_bits(sign | 0x7FF0000000000000u64) }
    if e2 < -1076i64 { return f64_from_bits(sign) }
    lhs: u32[129] := [0; 129]
    rhs: u32[129] := [0; 129]
    _zc_bu_copy(&lhs, num)
    _zc_bu_copy(&rhs, den)
    if e2 < 0i64 { _zc_bu_shl(&lhs, -e2) } else if e2 > 0i64 { _zc_bu_shl(&rhs, e2) }
    e2_exact: i64 := (_zc_bu_cmp(&lhs, &rhs) < 0i32) ? (e2 - 1i64) : e2
    if e2_exact >= 1024i64 { return f64_from_bits(sign | 0x7FF0000000000000u64) }
    if e2_exact < -1075i64 { return f64_from_bits(sign) }
    scale_pow: i64 := (e2_exact >= -1022i64) ? (52i64 - e2_exact) : 1074i64
    num_s: u32[129] := [0; 129]
    den_s: u32[129] := [0; 129]
    _zc_bu_copy(&num_s, num)
    _zc_bu_copy(&den_s, den)
    if scale_pow > 0i64 { _zc_bu_shl(&num_s, scale_pow) } else if scale_pow < 0i64 { _zc_bu_shl(&den_s, -scale_pow) }
    d_sh: u32[129] := [0; 129]
    _zc_bu_copy(&d_sh, &den_s)
    _zc_bu_shl(&d_sh, 52i64)
    q: u64 := 0u64
    for k in 0..53 {
        q = q << 1u64
        if _zc_bu_cmp(&num_s, &d_sh) >= 0i32 {
            _zc_bu_sub(&num_s, &d_sh)
            q = q | 1u64
        }
        if k < 52 { _zc_bu_shr1(&d_sh) }
    }
    _zc_bu_shl(&num_s, 1i64)
    cr: i32 := _zc_bu_cmp(&num_s, &den_s)
    if cr > 0i32 || (cr == 0i32 && (q & 1u64) != 0u64) {
        q = q + 1u64
    }
    if e2_exact >= -1022i64 {
        biased: i64 := e2_exact + 1023i64
        if q == (1u64 << 53u64) {
            q = q >> 1u64
            biased = biased + 1i64
        }
        if biased >= 2047i64 { return f64_from_bits(sign | 0x7FF0000000000000u64) }
        return f64_from_bits(sign | (u64(biased) << 52u64) | (q & 0x000FFFFFFFFFFFFFu64))
    }
    return f64_from_bits(sign | q)
}

// Clinger (PLDI 1990) exact IEEE-754 fast-path + normalized-length exact BigUInt fallback (0 B .rodata)
#[noinline]
fn _zc_flat_strtod(m: &_ZcFlatMem, nptr: u32, endptr: u32) -> f64 {
    i: u32 := 0u32
    for _ws in 0..65536 {
        c: u8 := mmu_ld_u8(nptr +% i)
        if c != 32u8 && c != 9u8 && c != 10u8 && c != 13u8 && c != 11u8 && c != 12u8 {
            stop
        }
        i = i +% 1u32
    }
    sign: u64 := 0u64
    if mmu_ld_u8(nptr +% i) == 45u8 {
        sign = 0x8000000000000000u64
        i = i +% 1u32
    } else if mmu_ld_u8(nptr +% i) == 43u8 {
        i = i +% 1u32
    }
    c0: u8 := mmu_ld_u8(nptr +% i)
    c0l: u8 := (c0 >= 65u8 && c0 <= 90u8) ? (c0 + 32u8) : c0
    c1: u8 := mmu_ld_u8(nptr +% i +% 1u32)
    c1l: u8 := (c1 >= 65u8 && c1 <= 90u8) ? (c1 + 32u8) : c1
    c2: u8 := mmu_ld_u8(nptr +% i +% 2u32)
    c2l: u8 := (c2 >= 65u8 && c2 <= 90u8) ? (c2 + 32u8) : c2
    if c0l == 105u8 && c1l == 110u8 && c2l == 102u8 {
        i = i +% 3u32
        c3: u8 := mmu_ld_u8(nptr +% i)
        c3l: u8 := (c3 >= 65u8 && c3 <= 90u8) ? (c3 + 32u8) : c3
        c4: u8 := mmu_ld_u8(nptr +% i +% 1u32)
        c4l: u8 := (c4 >= 65u8 && c4 <= 90u8) ? (c4 + 32u8) : c4
        c5: u8 := mmu_ld_u8(nptr +% i +% 2u32)
        c5l: u8 := (c5 >= 65u8 && c5 <= 90u8) ? (c5 + 32u8) : c5
        c6: u8 := mmu_ld_u8(nptr +% i +% 3u32)
        c6l: u8 := (c6 >= 65u8 && c6 <= 90u8) ? (c6 + 32u8) : c6
        c7: u8 := mmu_ld_u8(nptr +% i +% 4u32)
        c7l: u8 := (c7 >= 65u8 && c7 <= 90u8) ? (c7 + 32u8) : c7
        if c3l == 105u8 && c4l == 110u8 && c5l == 105u8 && c6l == 116u8 && c7l == 121u8 {
            i = i +% 5u32
        }
        if endptr != 0u32 { mmu_st_u32(endptr, nptr +% i) }
        return f64_from_bits(sign | 0x7FF0000000000000u64)
    }
    if c0l == 110u8 && c1l == 97u8 && c2l == 110u8 {
        i = i +% 3u32
        if mmu_ld_u8(nptr +% i) == 40u8 {
            pi: u32 := i +% 1u32
            for _nc in 0..256 {
                nc: u8 := mmu_ld_u8(nptr +% pi)
                if nc == 41u8 {
                    i = pi +% 1u32
                    stop
                }
                if !((nc >= 48u8 && nc <= 57u8) || (nc >= 65u8 && nc <= 90u8) || (nc >= 97u8 && nc <= 122u8) || nc == 95u8) {
                    stop
                }
                pi = pi +% 1u32
            }
        }
        if endptr != 0u32 { mmu_st_u32(endptr, nptr +% i) }
        return f64_from_bits(sign | 0x7FF8000000000000u64)
    }
    if c0 == 48u8 && (c1 == 120u8 || c1 == 88u8) {
        i = i +% 2u32
        hmant: u64 := 0u64
        hseen: bool := false
        hdot: bool := false
        hexp2: i64 := 0i64
        for _h1 in 0..16384 {
            ch: u8 := mmu_ld_u8(nptr +% i)
            if ch == 46u8 && !hdot {
                hdot = true
                i = i +% 1u32
                next
            }
            d: i32 := -1i32
            if ch >= 48u8 && ch <= 57u8 { d = i32(ch - 48u8) }
            else if ch >= 97u8 && ch <= 102u8 { d = i32(ch - 87u8) }
            else if ch >= 65u8 && ch <= 70u8 { d = i32(ch - 55u8) }
            if d < 0i32 { stop }
            hseen = true
            if hmant == 0u64 && d == 0i32 {
                if hdot { hexp2 = hexp2 - 4i64 }
            } else if hmant < (1u64 << 56u64) {
                hmant = (hmant << 4u64) | u64(d)
                if hdot { hexp2 = hexp2 - 4i64 }
            } else {
                if d != 0i32 { hmant = hmant | 1u64 }
                if !hdot { hexp2 = hexp2 + 4i64 }
            }
            i = i +% 1u32
        }
        if !hseen {
            if endptr != 0u32 { mmu_st_u32(endptr, nptr +% i -% 1u32) }
            return f64_from_bits(sign)
        }
        cp: u8 := mmu_ld_u8(nptr +% i)
        if cp == 112u8 || cp == 80u8 {
            pi: u32 := i +% 1u32
            pneg: bool := false
            if mmu_ld_u8(nptr +% pi) == 45u8 {
                pneg = true
                pi = pi +% 1u32
            } else if mmu_ld_u8(nptr +% pi) == 43u8 {
                pi = pi +% 1u32
            }
            pexp: i64 := 0i64
            pdig: i64 := 0i64
            for _h3 in 0..64 {
                ch: u8 := mmu_ld_u8(nptr +% pi)
                if ch < 48u8 || ch > 57u8 { stop }
                if pexp < 1000000i64 { pexp = pexp * 10i64 + i64(ch - 48u8) }
                pdig = pdig + 1i64
                pi = pi +% 1u32
            }
            if pdig > 0i64 {
                i = pi
                if pneg { hexp2 = hexp2 - pexp } else { hexp2 = hexp2 + pexp }
            }
        }
        if endptr != 0u32 { mmu_st_u32(endptr, nptr +% i) }
        if hmant == 0u64 { return f64_from_bits(sign) }
        bl_h: i64 := 0i64
        th: u64 := hmant
        for _hb in 0..64 {
            if th == 0u64 { stop }
            th = th >> 1u64
            bl_h = bl_h + 1i64
        }
        e2h: i64 := hexp2 + bl_h - 1i64
        if e2h >= 1024i64 { return f64_from_bits(sign | 0x7FF0000000000000u64) }
        if e2h < -1075i64 { return f64_from_bits(sign) }
        target_exp: i64 := (e2h >= -1022i64) ? (e2h - 52i64) : -1074i64
        rsh: i64 := target_exp - hexp2
        qh: u64 := hmant
        if rsh > 0i64 {
            if rsh >= 64i64 { return f64_from_bits(sign) }
            sticky_h: u64 := 0u64
            if rsh > 1i64 {
                mask_s: u64 := (1u64 << u64(rsh - 1i64)) -% 1u64
                if (qh & mask_s) != 0u64 { sticky_h = 1u64 }
            }
            rbit: u64 := (qh >> u64(rsh - 1i64)) & 1u64
            qh = qh >> u64(rsh)
            if rbit != 0u64 && (sticky_h != 0u64 || (qh & 1u64) != 0u64) { qh = qh + 1u64 }
        } else if rsh < 0i64 {
            qh = qh << u64(-rsh)
        }
        if e2h >= -1022i64 {
            bh: i64 := e2h + 1023i64
            if qh == (1u64 << 53u64) {
                qh = qh >> 1u64
                bh = bh + 1i64
            }
            if bh >= 2047i64 { return f64_from_bits(sign | 0x7FF0000000000000u64) }
            return f64_from_bits(sign | (u64(bh) << 52u64) | (qh & 0x000FFFFFFFFFFFFFu64))
        }
        return f64_from_bits(sign | qh)
    }
    digs: u8[772] := [0u8; 772]
    ndig: i64 := 0i64
    seen_any: bool := false
    seen_dot: bool := false
    sticky_nz: bool := false
    exp10: i64 := 0i64
    for _d1 in 0..65536 {
        c: u8 := mmu_ld_u8(nptr +% i)
        if c == 46u8 && !seen_dot {
            seen_dot = true
            i = i +% 1u32
            next
        }
        if c < 48u8 || c > 57u8 { stop }
        seen_any = true
        d: u8 := c - 48u8
        if ndig == 0i64 && d == 0u8 {
            if seen_dot { exp10 = exp10 - 1i64 }
        } else if ndig < 768i64 {
            digs[ndig] = d
            ndig = ndig + 1i64
            if seen_dot { exp10 = exp10 - 1i64 }
        } else {
            if d != 0u8 { sticky_nz = true }
            if !seen_dot { exp10 = exp10 + 1i64 }
        }
        i = i +% 1u32
    }
    if !seen_any {
        if endptr != 0u32 { mmu_st_u32(endptr, nptr) }
        return f64_from_bits(0u64)
    }
    c_e: u8 := mmu_ld_u8(nptr +% i)
    if c_e == 101u8 || c_e == 69u8 {
        ei: u32 := i +% 1u32
        eneg: bool := false
        if mmu_ld_u8(nptr +% ei) == 45u8 {
            eneg = true
            ei = ei +% 1u32
        } else if mmu_ld_u8(nptr +% ei) == 43u8 {
            ei = ei +% 1u32
        }
        exp_v: i64 := 0i64
        edig: i64 := 0i64
        for _d3 in 0..64 {
            c: u8 := mmu_ld_u8(nptr +% ei)
            if c < 48u8 || c > 57u8 { stop }
            if exp_v < 1000000i64 { exp_v = exp_v * 10i64 + i64(c - 48u8) }
            edig = edig + 1i64
            ei = ei +% 1u32
        }
        if edig > 0i64 {
            i = ei
            if eneg { exp10 = exp10 - exp_v } else { exp10 = exp10 + exp_v }
        }
    }
    if endptr != 0u32 {
        mmu_st_u32(endptr, nptr +% i)
    }
    if ndig == 0i64 { return f64_from_bits(sign) }
    if !sticky_nz {
        for _tz in 0..768 {
            if ndig <= 0i64 || digs[ndig - 1i64] != 0u8 { stop }
            ndig = ndig - 1i64
            exp10 = exp10 + 1i64
        }
    } else {
        digs[768] = 1u8
        ndig = 769i64
        exp10 = exp10 - 1i64
    }
    if exp10 + ndig > 310i64 { return f64_from_bits(sign | 0x7FF0000000000000u64) }
    if exp10 + ndig < -326i64 { return f64_from_bits(sign) }
    if !sticky_nz && ndig <= 15i64 && exp10 >= -22i64 && exp10 <= 22i64 {
        m64: u64 := 0u64
        for fi in 0..ndig {
            m64 = m64 *% 10u64 +% u64(digs[fi])
        }
        p10: f64 := 1.0
        ae: i64 := (exp10 < 0i64) ? -exp10 : exp10
        for _p in 0..ae {
            p10 = p10 * 10.0
        }
        mag: f64 := (exp10 >= 0i64) ? (f64(m64) * p10) : (f64(m64) / p10)
        return f64_from_bits(sign | f64_to_bits(mag))
    }
    num: u32[129] := [0; 129]
    den: u32[129] := [0; 129]
    _zc_bu_set_u64(&den, 1u64)
    pos: i64 := 0i64
    for _ch in 0..90 {
        if pos >= ndig { stop }
        chunk: u32 := 0u32
        cmul: u32 := 1u32
        for _cd in 0..9 {
            if pos >= ndig { stop }
            chunk = chunk *% 10u32 +% u32(digs[pos])
            cmul = cmul *% 10u32
            pos = pos + 1i64
        }
        _zc_bu_mul_add_u32(&num, cmul, chunk)
    }
    if exp10 > 0i64 {
        _zc_bu_mul_pow10(&num, exp10)
    } else if exp10 < 0i64 {
        _zc_bu_mul_pow10(&den, -exp10)
    }
    return _zc_bu_round_bits(sign, &num, &den)
}

// shortcut: prec capped at 64 digits; raise buffer if wider precision is needed
// mode: 0=%f, 1=%e, 2=%g, 3=%E, 4=%G, 5=%F
#[noinline]
fn _zc_flat_fmt_f64(buf: &FmtBuf, val_in: f64, prec: i64, mode: i32) -> bool {
    upper: bool := (mode == 3i32 || mode == 4i32 || mode == 5i32)
    is_e: bool := (mode == 1i32 || mode == 3i32)
    is_g: bool := (mode == 2i32 || mode == 4i32)
    bits: u64 := f64_to_bits(val_in)
    sign: u64 := bits >> 63u64
    exp_raw: i64 := i64((bits >> 52u64) & 0x7FFu64)
    frac: u64 := bits & 0x000FFFFFFFFFFFFFu64
    if exp_raw == 2047i64 {
        if frac != 0u64 {
            if upper { return fmt_push_bytes(buf, b"NAN") }
            return fmt_push_bytes(buf, b"nan")
        }
        if sign != 0u64 { _ := fmt_push_byte(buf, 45u8) }
        if upper { return fmt_push_bytes(buf, b"INF") }
        return fmt_push_bytes(buf, b"inf")
    }
    if sign != 0u64 { _ := fmt_push_byte(buf, 45u8) }
    p: i64 := (prec < 0i64) ? 6i64 : ((prec > 64i64) ? 64i64 : prec)
    if exp_raw == 0i64 && frac == 0u64 {
        _ := fmt_push_byte(buf, 48u8)
        if !is_g && p > 0i64 {
            _ := fmt_push_byte(buf, 46u8)
            for _zi in 0..p { _ := fmt_push_byte(buf, 48u8) }
        }
        if is_e {
            _ := fmt_push_byte(buf, upper ? 69u8 : 101u8)
            _ := fmt_push_bytes(buf, b"+00")
        }
        return true
    }
    mant: u64 := (exp_raw == 0i64) ? frac : (frac | (1u64 << 52u64))
    e2: i64 := (exp_raw == 0i64) ? -1074i64 : (exp_raw - 1075i64)
    int_digs: u8[320] := [0u8; 320]
    int_len: i64 := 0i64
    rem: u32[129] := [0; 129]
    den: u32[129] := [0; 129]
    _zc_bu_set_u64(&den, 1u64)
    if e2 >= 0i64 {
        val_b: u32[129] := [0; 129]
        _zc_bu_set_u64(&val_b, mant)
        _zc_bu_shl(&val_b, e2)
        rev: u8[320] := [0u8; 320]
        rlen: i64 := 0i64
        for _g in 0..40 {
            if _zc_bu_is_zero(&val_b) { stop }
            chunk: u32 := _zc_bu_div_u32(&val_b, 1000000000u32)
            more: bool := !_zc_bu_is_zero(&val_b)
            for _d in 0..9 {
                if !more && chunk == 0u32 { stop }
                rev[rlen] = u8(chunk % 10u32)
                chunk = chunk / 10u32
                rlen = rlen + 1i64
            }
        }
        int_len = rlen
        for k in 0..rlen { int_digs[k] = rev[rlen - 1i64 - k] }
    } else {
        sh: i64 := -e2
        ip: u64 := (sh >= 53i64) ? 0u64 : (mant >> u64(sh))
        rev2: u8[32] := [0u8; 32]
        rlen2: i64 := 0i64
        t_ip: u64 := ip
        for _d2 in 0..24 {
            if t_ip == 0u64 { stop }
            rev2[rlen2] = u8(t_ip % 10u64)
            t_ip = t_ip / 10u64
            rlen2 = rlen2 + 1i64
        }
        int_len = rlen2
        for k in 0..rlen2 { int_digs[k] = rev2[rlen2 - 1i64 - k] }
        _zc_bu_shl(&den, sh)
        rem_u: u64 := (sh >= 53i64) ? mant : (mant & ((1u64 << u64(sh)) -% 1u64))
        _zc_bu_set_u64(&rem, rem_u)
    }
    if !is_e && !is_g {
        frac_d: u8[68] := [0u8; 68]
        for fi in 0..p { frac_d[fi] = _zc_bu_div_digit(&rem, &den) }
        _zc_bu_shl(&rem, 1i64)
        cr: i32 := _zc_bu_cmp(&rem, &den)
        last_odd: bool := (p > 0i64) ? ((frac_d[p - 1i64] & 1u8) != 0u8) : ((int_len > 0i64) && ((int_digs[int_len - 1i64] & 1u8) != 0u8))
        if cr > 0i32 || (cr == 0i32 && last_odd) {
            carry: u8 := 1u8
            for fi in 0..p {
                if carry == 0u8 { stop }
                idx: i64 := p - 1i64 - fi
                nv: u8 := frac_d[idx] + 1u8
                if nv == 10u8 { frac_d[idx] = 0u8 } else { frac_d[idx] = nv; carry = 0u8 }
            }
            for ii in 0..int_len {
                if carry == 0u8 { stop }
                idx: i64 := int_len - 1i64 - ii
                nv: u8 := int_digs[idx] + 1u8
                if nv == 10u8 { int_digs[idx] = 0u8 } else { int_digs[idx] = nv; carry = 0u8 }
            }
            if carry != 0u8 {
                _ := fmt_push_byte(buf, 49u8)
                for ii in 0..int_len { _ := fmt_push_byte(buf, 48u8) }
            } else if int_len == 0i64 {
                _ := fmt_push_byte(buf, 48u8)
            } else {
                for ii in 0..int_len { _ := fmt_push_byte(buf, 48u8 + int_digs[ii]) }
            }
        } else if int_len == 0i64 {
            _ := fmt_push_byte(buf, 48u8)
        } else {
            for ii in 0..int_len { _ := fmt_push_byte(buf, 48u8 + int_digs[ii]) }
        }
        if p > 0i64 {
            _ := fmt_push_byte(buf, 46u8)
            for fi in 0..p { _ := fmt_push_byte(buf, 48u8 + frac_d[fi]) }
        }
        return true
    }
    g_p: i64 := (prec == 0i64) ? 1i64 : p
    sig: i64 := is_e ? (p + 1i64) : g_p
    sd: u8[72] := [0u8; 72]
    exp10: i64 := 0i64
    round_up: bool := false
    if int_len > 0i64 {
        exp10 = int_len - 1i64
        take: i64 := (sig < int_len) ? sig : int_len
        for si in 0..take { sd[si] = int_digs[si] }
        if sig > int_len {
            need: i64 := sig - int_len
            for si in 0..need { sd[int_len + si] = _zc_bu_div_digit(&rem, &den) }
            _zc_bu_shl(&rem, 1i64)
            cr2: i32 := _zc_bu_cmp(&rem, &den)
            round_up = cr2 > 0i32 || (cr2 == 0i32 && (sd[sig - 1i64] & 1u8) != 0u8)
        } else if sig < int_len {
            nxt: u8 := int_digs[sig]
            if nxt > 5u8 {
                round_up = true
            } else if nxt == 5u8 {
                has_more: bool := !_zc_bu_is_zero(&rem)
                for ri in (sig + 1i64)..int_len {
                    if int_digs[ri] != 0u8 { has_more = true; stop }
                }
                round_up = has_more || ((sd[sig - 1i64] & 1u8) != 0u8)
            }
        } else {
            _zc_bu_shl(&rem, 1i64)
            cr3: i32 := _zc_bu_cmp(&rem, &den)
            round_up = cr3 > 0i32 || (cr3 == 0i32 && (sd[sig - 1i64] & 1u8) != 0u8)
        }
    } else {
        exp10 = -1i64
        bl_r: i64 := _zc_bu_bitlen(&rem)
        gap: i64 := (-e2) - bl_r
        if gap > 3i64 {
            skip: i64 := (gap * 78913i64) >> 18i64
            if skip > 0i64 {
                _zc_bu_mul_pow10(&rem, skip)
                exp10 = exp10 - skip
            }
        }
        for _lz in 0..340 {
            d0: u8 := _zc_bu_div_digit(&rem, &den)
            if d0 != 0u8 {
                sd[0] = d0
                stop
            }
            exp10 = exp10 - 1i64
        }
        for si in 1..sig { sd[si] = _zc_bu_div_digit(&rem, &den) }
        _zc_bu_shl(&rem, 1i64)
        cr4: i32 := _zc_bu_cmp(&rem, &den)
        round_up = cr4 > 0i32 || (cr4 == 0i32 && (sd[sig - 1i64] & 1u8) != 0u8)
    }
    if round_up {
        carry2: u8 := 1u8
        for si in 0..sig {
            if carry2 == 0u8 { stop }
            idx: i64 := sig - 1i64 - si
            nv: u8 := sd[idx] + 1u8
            if nv == 10u8 { sd[idx] = 0u8 } else { sd[idx] = nv; carry2 = 0u8 }
        }
        if carry2 != 0u8 {
            sd[0] = 1u8
            for si in 1..sig { sd[si] = 0u8 }
            exp10 = exp10 + 1i64
        }
    }
    eff_len: i64 := sig
    if is_g {
        for _tr in 0..64 {
            if eff_len <= 1i64 || sd[eff_len - 1i64] != 0u8 { stop }
            eff_len = eff_len - 1i64
        }
    }
    if is_g && exp10 >= -4i64 && exp10 < g_p {
        if exp10 >= 0i64 {
            ip_n: i64 := exp10 + 1i64
            for ii in 0..ip_n {
                _ := fmt_push_byte(buf, 48u8 + ((ii < eff_len) ? sd[ii] : 0u8))
            }
            if eff_len > ip_n {
                _ := fmt_push_byte(buf, 46u8)
                for fi in ip_n..eff_len { _ := fmt_push_byte(buf, 48u8 + sd[fi]) }
            }
        } else {
            _ := fmt_push_bytes(buf, b"0.")
            zs: i64 := -exp10 - 1i64
            for _z in 0..zs { _ := fmt_push_byte(buf, 48u8) }
            for fi in 0..eff_len { _ := fmt_push_byte(buf, 48u8 + sd[fi]) }
        }
        return true
    }
    _ := fmt_push_byte(buf, 48u8 + sd[0])
    if eff_len > 1i64 {
        _ := fmt_push_byte(buf, 46u8)
        for fi in 1..eff_len { _ := fmt_push_byte(buf, 48u8 + sd[fi]) }
    }
    _ := fmt_push_byte(buf, upper ? 69u8 : 101u8)
    if exp10 < 0i64 {
        _ := fmt_push_byte(buf, 45u8)
        exp10 = -exp10
    } else {
        _ := fmt_push_byte(buf, 43u8)
    }
    if exp10 < 10i64 {
        _ := fmt_push_byte(buf, 48u8)
    }
    _ := fmt_push_u64(buf, u64(exp10))
    return true
}

fn _zc_flat_ceil(x: f64) -> f64 {
    return -_zc_flat_floor(-x)
}

fn _zc_flat_trunc(x: f64) -> f64 {
    return (x < 0.0) ? (-_zc_flat_floor(-x)) : _zc_flat_floor(x)
}

fn _zc_flat_fmod(x: f64, y: f64) -> f64 {
    if y == 0.0 { return 0.0 / 0.0 }
    return x - _zc_flat_trunc(x / y) * y
}

fn _zc_flat_sqrt(x: f64) -> f64 {
    if x < 0.0 { return 0.0 / 0.0 }
    if x == 0.0 { return 0.0 }
    g: f64 := x
    if g < 1.0 { g = 1.0 }
    for _i in 0..64 {
        g = 0.5 * (g + x / g)
    }
    return g
}

fn _zc_flat_exp(x_in: f64) -> f64 {
    if x_in > 709.0 { return 1.0 / 0.0 }
    if x_in < -709.0 { return 0.0 }
    k: f64 := _zc_flat_floor(x_in * 1.4426950408889634 + 0.5)
    r: f64 := x_in - k * 0.6931471805599453
    term: f64 := 1.0
    sum: f64 := 1.0
    for _i in 1..25 {
        term = term * r / f64(_i)
        sum = sum + term
    }
    ki: i64 := i64(k)
    if ki > 0i64 {
        for _j in 0..ki { sum = sum * 2.0 }
    } else if ki < 0i64 {
        for _j in 0..(-ki) { sum = sum * 0.5 }
    }
    return sum
}

fn _zc_flat_log(x_in: f64) -> f64 {
    if x_in <= 0.0 { return (x_in == 0.0) ? (-1.0 / 0.0) : (0.0 / 0.0) }
    x: f64 := x_in
    k: i64 := 0i64
    for _i in 0..1100 {
        if x < 1.4142135623730951 { stop }
        x = x * 0.5
        k = k + 1i64
    }
    for _i2 in 0..1100 {
        if x >= 0.7071067811865475 { stop }
        x = x * 2.0
        k = k - 1i64
    }
    y: f64 := (x - 1.0) / (x + 1.0)
    y2: f64 := y * y
    term: f64 := y
    sum: f64 := 0.0
    for _j in 0..24 {
        sum = sum + term / f64(2i64 * _j + 1i64)
        term = term * y2
    }
    return 2.0 * sum + f64(k) * 0.6931471805599453
}

fn _zc_flat_pow(base: f64, exp: f64) -> f64 {
    if exp == 0.0 { return 1.0 }
    if base == 1.0 { return 1.0 }
    if base == 0.0 { return 0.0 }
    if exp == 0.5 { return _zc_flat_sqrt(base) }
    if exp == 2.0 { return base * base }
    if base < 0.0 {
        t: f64 := _zc_flat_trunc(exp)
        if t == exp {
            r: f64 := _zc_flat_exp(exp * _zc_flat_log(-base))
            return ((i64(t) % 2i64) != 0i64) ? (-r) : r
        }
        return 0.0 / 0.0
    }
    return _zc_flat_exp(exp * _zc_flat_log(base))
}

fn _zc_flat_ldexp(x: f64, exp: i32) -> f64 {
    r: f64 := x
    if exp > 0i32 {
        for _i in 0..exp { r = r * 2.0 }
    } else if exp < 0i32 {
        for _i in 0..(-exp) { r = r * 0.5 }
    }
    return r
}

fn _zc_flat_sin(x_in: f64) -> f64 {
    pi2: f64 := 6.283185307179586
    x: f64 := _zc_flat_fmod(x_in, pi2)
    if x > 3.141592653589793 { x = x - pi2 }
    if x < -3.141592653589793 { x = x + pi2 }
    term: f64 := x
    sum: f64 := x
    x2: f64 := x * x
    for _i in 1..14 {
        term = -term * x2 / f64((2i64 * _i) * (2i64 * _i + 1i64))
        sum = sum + term
    }
    return sum
}

fn _zc_flat_cos(x_in: f64) -> f64 {
    return _zc_flat_sin(x_in + 1.5707963267948966)
}

fn _zc_flat_atan(x_in: f64) -> f64 {
    neg: bool := x_in < 0.0
    x: f64 := (neg) ? (-x_in) : x_in
    inv: bool := x > 1.0
    if inv { x = 1.0 / x }
    // Two half-angle reductions for fast convergence
    x = x / (1.0 + _zc_flat_sqrt(1.0 + x * x))
    x = x / (1.0 + _zc_flat_sqrt(1.0 + x * x))
    x2: f64 := x * x
    term: f64 := x
    sum: f64 := 0.0
    for _i in 0..16 {
        s: f64 := term / f64(2i64 * _i + 1i64)
        sum = ((_i % 2i64) == 0i64) ? (sum + s) : (sum - s)
        term = term * x2
    }
    res: f64 := sum * 4.0
    if inv { res = 1.5707963267948966 - res }
    return (neg) ? (-res) : res
}

fn _zc_flat_acos(x: f64) -> f64 {
    if x < -1.0 || x > 1.0 { return 0.0 / 0.0 }
    if x == 1.0 { return 0.0 }
    if x == -1.0 { return 3.141592653589793 }
    return 2.0 * _zc_flat_atan(_zc_flat_sqrt((1.0 - x) / (1.0 + x)))
}

fn _zc_flat_asin(x: f64) -> f64 {
    return 1.5707963267948966 - _zc_flat_acos(x)
}

fn _zc_flat_tan(x: f64) -> f64 {
    return _zc_flat_sin(x) / _zc_flat_cos(x)
}

fn _zc_flat_log2(x: f64) -> f64 {
    return _zc_flat_log(x) * 1.4426950408889634
}

fn _zc_flat_log10(x: f64) -> f64 {
    return _zc_flat_log(x) * 0.4342944819032518
}

fn _zc_flat_atan2(y: f64, x: f64) -> f64 {
    if x != x || y != y { return 0.0 / 0.0 }
    pi: f64 := 3.141592653589793
    pi2: f64 := 1.5707963267948966
    if x > 0.0 {
        return _zc_flat_atan(y / x)
    }
    if x < 0.0 {
        if y >= 0.0 { return _zc_flat_atan(y / x) + pi }
        return _zc_flat_atan(y / x) - pi
    }
    if y > 0.0 { return pi2 }
    if y < 0.0 { return -pi2 }
    yb: u64 := f64_to_bits(y) >> 63u64
    xb: u64 := f64_to_bits(x) >> 63u64
    if xb != 0u64 {
        return (yb != 0u64) ? (-pi) : pi
    }
    return (yb != 0u64) ? (-0.0) : 0.0
}

fn _zc_flat_frexp(m: &_ZcFlatMem, x_in: f64, exp_ptr: u32) -> f64 {
    bits: u64 := f64_to_bits(x_in)
    sign: u64 := bits & 0x8000000000000000u64
    exp_raw: i32 := i32((bits >> 52u64) & 0x7FFu64)
    frac: u64 := bits & 0x000FFFFFFFFFFFFFu64
    if exp_raw == 0i32 && frac == 0u64 {
        if exp_ptr != 0u32 { mmu_st_u32(exp_ptr, 0u32) }
        return x_in
    }
    if exp_raw == 2047i32 {
        if exp_ptr != 0u32 { mmu_st_u32(exp_ptr, 0u32) }
        return x_in
    }
    x: f64 := x_in
    adj: i32 := 0i32
    if exp_raw == 0i32 {
        x = x_in * 18014398509481984.0
        bits = f64_to_bits(x)
        exp_raw = i32((bits >> 52u64) & 0x7FFu64)
        frac = bits & 0x000FFFFFFFFFFFFFu64
        adj = -54i32
    }
    e: i32 := (exp_raw - 1022i32) + adj
    if exp_ptr != 0u32 { mmu_st_u32(exp_ptr, u32(e)) }
    return f64_from_bits(sign | (1022u64 << 52u64) | frac)
}

fn _zc_flat_memchr(m: &_ZcFlatMem, s: u32, c: i32, n: u64) -> u32 {
    target: u8 := u8(c)
    for i in 0u64..n {
        if mmu_ld_u8(s +% u32(i)) == target {
            return s +% u32(i)
        }
    }
    return 0u32
}

fn _zc_flat_strspn(m: &_ZcFlatMem, s: u32, accept: u32) -> u64 {
    for _se in 0u32..4096u32 {
        for _si in 0u32..4096u32 {
            idx: u32 := (_se << 12u32) | _si
            ch: u8 := mmu_ld_u8(s +% idx)
            if ch == 0u8 { return u64(idx) }
            found: bool := false
            for j in 0u32..1024u32 {
                ac: u8 := mmu_ld_u8(accept +% j)
                if ac == 0u8 { stop }
                if ac == ch { found = true; stop }
            }
            if !found { return u64(idx) }
        }
    }
    mmu_trap()
    return 0u64
}

fn _zc_flat_strcspn(m: &_ZcFlatMem, s: u32, reject: u32) -> u64 {
    for _se in 0u32..4096u32 {
        for _si in 0u32..4096u32 {
            idx: u32 := (_se << 12u32) | _si
            ch: u8 := mmu_ld_u8(s +% idx)
            if ch == 0u8 { return u64(idx) }
            for j in 0u32..1024u32 {
                rc: u8 := mmu_ld_u8(reject +% j)
                if rc == 0u8 { stop }
                if rc == ch { return u64(idx) }
            }
        }
    }
    mmu_trap()
    return 0u64
}

fn _zc_flat_strpbrk(m: &_ZcFlatMem, s: u32, accept: u32) -> u32 {
    for _se in 0u32..4096u32 {
        for _si in 0u32..4096u32 {
            idx: u32 := (_se << 12u32) | _si
            ch: u8 := mmu_ld_u8(s +% idx)
            if ch == 0u8 { return 0u32 }
            for j in 0u32..1024u32 {
                ac: u8 := mmu_ld_u8(accept +% j)
                if ac == 0u8 { stop }
                if ac == ch { return s +% idx }
            }
        }
    }
    mmu_trap()
    return 0u32
}

fn _zc_flat_strstr(m: &_ZcFlatMem, hay: u32, needle: u32) -> u32 {
    n0: u8 := mmu_ld_u8(needle)
    if n0 == 0u8 { return hay }
    for _se in 0u32..4096u32 {
        for _si in 0u32..4096u32 {
            idx: u32 := (_se << 12u32) | _si
            hc: u8 := mmu_ld_u8(hay +% idx)
            if hc == 0u8 { return 0u32 }
            if hc == n0 {
                ok: bool := true
                for k in 1u32..65536u32 {
                    nc: u8 := mmu_ld_u8(needle +% k)
                    if nc == 0u8 { stop }
                    if mmu_ld_u8(hay +% idx +% k) != nc {
                        ok = false
                        stop
                    }
                }
                if ok { return hay +% idx }
            }
        }
    }
    mmu_trap()
    return 0u32
}

fn _zc_flat_init_ctype_b(m: &_ZcFlatMem, tbl: u32) {
    for c in 0u32..256u32 {
        mask: u16 := 0u16
        is_up: bool := (c >= 65u32 && c <= 90u32)
        is_lo: bool := (c >= 97u32 && c <= 122u32)
        is_al: bool := is_up || is_lo
        is_dg: bool := (c >= 48u32 && c <= 57u32)
        if is_up { mask = mask | 0x0100u16 }
        if is_lo { mask = mask | 0x0200u16 }
        if is_al { mask = mask | 0x0400u16 }
        if is_dg { mask = mask | 0x0800u16 }
        if is_dg || (c >= 65u32 && c <= 70u32) || (c >= 97u32 && c <= 102u32) { mask = mask | 0x1000u16 }
        if (c >= 9u32 && c <= 13u32) || c == 32u32 { mask = mask | 0x2000u16 }
        if c >= 32u32 && c <= 126u32 { mask = mask | 0x4000u16 }
        if c >= 33u32 && c <= 126u32 { mask = mask | 0x8000u16 }
        if c == 9u32 || c == 32u32 { mask = mask | 0x0001u16 }
        if c <= 31u32 || c == 127u32 { mask = mask | 0x0002u16 }
        if (c >= 33u32 && c <= 47u32) || (c >= 58u32 && c <= 64u32) || (c >= 91u32 && c <= 96u32) || (c >= 123u32 && c <= 126u32) { mask = mask | 0x0004u16 }
        if is_al || is_dg { mask = mask | 0x0008u16 }
        mmu_st_u16(tbl +% 256u32 +% (c *% 2u32), mask)
    }
}

fn _zc_flat_fmt_hex_float(buf: &FmtBuf, val: f64, prec: i64, upper: bool) -> bool {
    bits: u64 := f64_to_bits(val)
    sign: u64 := bits >> 63u64
    exp_raw: i64 := i64((bits >> 52u64) & 0x7FFu64)
    frac: u64 := bits & 0x000FFFFFFFFFFFFFu64
    if exp_raw == 2047i64 {
        if frac != 0u64 { return fmt_push_bytes(buf, upper ? b"NAN" : b"nan") }
        if sign != 0u64 { _ := fmt_push_byte(buf, 45u8) }
        return fmt_push_bytes(buf, upper ? b"INF" : b"inf")
    }
    if sign != 0u64 { _ := fmt_push_byte(buf, 45u8) }
    _ := fmt_push_bytes(buf, upper ? b"0X" : b"0x")
    if exp_raw == 0i64 && frac == 0u64 {
        _ := fmt_push_byte(buf, 48u8)
        if prec > 0i64 {
            _ := fmt_push_byte(buf, 46u8)
            for _z in 0..prec { _ := fmt_push_byte(buf, 48u8) }
        }
        _ := fmt_push_bytes(buf, upper ? b"P+0" : b"p+0")
        return true
    }
    lead: u8 := (exp_raw == 0i64) ? 48u8 : 49u8
    exp2: i64 := (exp_raw == 0i64) ? -1022i64 : (exp_raw - 1023i64)
    _ := fmt_push_byte(buf, lead)
    ndig: i64 := 13i64
    if prec < 0i64 {
        for _t in 0..13 {
            if ndig <= 0i64 { stop }
            sh: u64 := u64((13i64 - ndig) * 4i64)
            if ((frac >> sh) & 0xFu64) != 0u64 { stop }
            ndig = ndig - 1i64
        }
    } else {
        ndig = prec
    }
    if ndig > 0i64 {
        _ := fmt_push_byte(buf, 46u8)
        for di in 0..ndig {
            if di < 13i64 {
                sh2: u64 := u64((12i64 - di) * 4i64)
                nib: u8 := u8((frac >> sh2) & 0xFu64)
                ch: u8 := (nib < 10u8) ? (48u8 + nib) : ((upper ? 55u8 : 87u8) + nib)
                _ := fmt_push_byte(buf, ch)
            } else {
                _ := fmt_push_byte(buf, 48u8)
            }
        }
    }
    _ := fmt_push_byte(buf, upper ? 80u8 : 112u8)
    if exp2 < 0i64 {
        _ := fmt_push_byte(buf, 45u8)
        _ := fmt_push_u64(buf, u64(-exp2))
    } else {
        _ := fmt_push_byte(buf, 43u8)
        _ := fmt_push_u64(buf, u64(exp2))
    }
    return true
}

fn _zc_flat_fmt_rt(m: &_ZcFlatMem, buf: &FmtBuf, fmt: u32, va_in: u32) {
    fi: u32 := 0u32
    va: u32 := va_in
    for _step in 0u32..65536u32 {
        ch: u8 := mmu_ld_u8(fmt +% fi)
        if ch == 0u8 { return }
        if ch != 37u8 {
            _ := fmt_push_byte(buf, ch)
            fi = fi +% 1u32
            next
        }
        fi = fi +% 1u32
        left: bool := false
        plus: bool := false
        space: bool := false
        zpad: bool := false
        alt: bool := false
        for _fl in 0..16 {
            fc: u8 := mmu_ld_u8(fmt +% fi)
            if fc == 45u8 { left = true; fi = fi +% 1u32 }
            else if fc == 43u8 { plus = true; fi = fi +% 1u32 }
            else if fc == 32u8 { space = true; fi = fi +% 1u32 }
            else if fc == 48u8 { zpad = true; fi = fi +% 1u32 }
            else if fc == 35u8 { alt = true; fi = fi +% 1u32 }
            else { stop }
        }
        width: i64 := 0i64
        if mmu_ld_u8(fmt +% fi) == 42u8 {
            wv: i64 := i64(mmu_ld_u64(va))
            va = va +% 8u32
            if wv < 0i64 { left = true; width = -wv } else { width = wv }
            fi = fi +% 1u32
        } else {
            for _wd in 0..16 {
                dc: u8 := mmu_ld_u8(fmt +% fi)
                if dc < 48u8 || dc > 57u8 { stop }
                if width < 4096i64 { width = width * 10i64 + i64(dc - 48u8) }
                fi = fi +% 1u32
            }
        }
        prec: i64 := -1i64
        if mmu_ld_u8(fmt +% fi) == 46u8 {
            fi = fi +% 1u32
            prec = 0i64
            if mmu_ld_u8(fmt +% fi) == 42u8 {
                pv: i64 := i64(mmu_ld_u64(va))
                va = va +% 8u32
                prec = (pv < 0i64) ? -1i64 : pv
                fi = fi +% 1u32
            } else {
                for _pd in 0..16 {
                    dc2: u8 := mmu_ld_u8(fmt +% fi)
                    if dc2 < 48u8 || dc2 > 57u8 { stop }
                    if prec < 4096i64 { prec = prec * 10i64 + i64(dc2 - 48u8) }
                    fi = fi +% 1u32
                }
            }
        }
        is_long: bool := false
        for _lm in 0..4 {
            lc: u8 := mmu_ld_u8(fmt +% fi)
            if lc == 108u8 || lc == 122u8 || lc == 116u8 || lc == 106u8 {
                is_long = true
                fi = fi +% 1u32
            } else if lc == 104u8 {
                fi = fi +% 1u32
            } else {
                stop
            }
        }
        spec: u8 := mmu_ld_u8(fmt +% fi)
        if spec == 0u8 { return }
        fi = fi +% 1u32
        if spec == 37u8 {
            _ := fmt_push_byte(buf, 37u8)
            next
        }
        if spec == 99u8 {
            cv: u8 := u8(mmu_ld_u64(va))
            va = va +% 8u32
            pad: i64 := (width > 1i64) ? (width - 1i64) : 0i64
            if !left {
                for _p in 0..pad { _ := fmt_push_byte(buf, 32u8) }
            }
            _ := fmt_push_byte(buf, cv)
            if left {
                for _p in 0..pad { _ := fmt_push_byte(buf, 32u8) }
            }
            next
        }
        if spec == 115u8 {
            sp: u32 := u32(mmu_ld_u64(va))
            va = va +% 8u32
            slen: i64 := 0i64
            if sp == 0u32 {
                slen = 6i64
            } else {
                for _sl in 0..65536 {
                    if prec >= 0i64 && slen >= prec { stop }
                    if mmu_ld_u8(sp +% u32(slen)) == 0u8 { stop }
                    slen = slen + 1i64
                }
            }
            if prec >= 0i64 && slen > prec { slen = prec }
            pad2: i64 := (width > slen) ? (width - slen) : 0i64
            if !left {
                for _p in 0..pad2 { _ := fmt_push_byte(buf, 32u8) }
            }
            if sp == 0u32 {
                _ := fmt_push_bytes(buf, b"(null)")
            } else {
                for si in 0..slen { _ := fmt_push_byte(buf, mmu_ld_u8(sp +% u32(si))) }
            }
            if left {
                for _p in 0..pad2 { _ := fmt_push_byte(buf, 32u8) }
            }
            next
        }
        if spec == 100u8 || spec == 105u8 {
            raw_d: u64 := mmu_ld_u64(va)
            va = va +% 8u32
            sv: i64 := is_long ? i64(raw_d) : i64(i32(raw_d))
            neg: bool := sv < 0i64
            mag: u64 := neg ? (0u64 -% u64(sv)) : u64(sv)
            tmp_d: FmtBuf := uninit
            fmt_reset(&tmp_d)
            if !(prec == 0i64 && mag == 0u64) {
                _ := fmt_push_u64(&tmp_d, mag)
            }
            dlen: i64 := tmp_d.len
            zprec: i64 := (prec > dlen) ? (prec - dlen) : 0i64
            sign_len: i64 := (neg || plus || space) ? 1i64 : 0i64
            tot: i64 := sign_len + zprec + dlen
            pad3: i64 := (width > tot) ? (width - tot) : 0i64
            use_z: bool := zpad && !left && prec < 0i64
            if !left && !use_z {
                for _p in 0..pad3 { _ := fmt_push_byte(buf, 32u8) }
            }
            if neg { _ := fmt_push_byte(buf, 45u8) }
            else if plus { _ := fmt_push_byte(buf, 43u8) }
            else if space { _ := fmt_push_byte(buf, 32u8) }
            if use_z {
                for _p in 0..pad3 { _ := fmt_push_byte(buf, 48u8) }
            }
            for _zp in 0..zprec { _ := fmt_push_byte(buf, 48u8) }
            for di in 0..dlen { _ := fmt_push_byte(buf, tmp_d.data[di]) }
            if left {
                for _p in 0..pad3 { _ := fmt_push_byte(buf, 32u8) }
            }
            next
        }
        if spec == 117u8 || spec == 111u8 || spec == 120u8 || spec == 88u8 || spec == 112u8 {
            raw_u: u64 := mmu_ld_u64(va)
            va = va +% 8u32
            uv: u64 := (is_long || spec == 112u8) ? raw_u : u64(u32(raw_u))
            upper_h: bool := (spec == 88u8)
            base_u: u64 := (spec == 111u8) ? 8u64 : ((spec == 117u8) ? 10u64 : 16u64)
            rev: u8[32] := [0u8; 32]
            rlen: i64 := 0i64
            if uv == 0u64 {
                if prec != 0i64 {
                    rev[0] = 48u8
                    rlen = 1i64
                }
            } else {
                t_u: u64 := uv
                for _rd in 0..32 {
                    if t_u == 0u64 { stop }
                    dg: u8 := u8(t_u % base_u)
                    rev[rlen] = (dg < 10u8) ? (48u8 + dg) : ((upper_h ? 55u8 : 87u8) + dg)
                    t_u = t_u / base_u
                    rlen = rlen + 1i64
                }
            }
            has_0x: bool := (spec == 112u8) || (alt && (spec == 120u8 || spec == 88u8) && uv != 0u64)
            has_0: bool := alt && spec == 111u8 && (uv != 0u64 || prec == 0i64)
            pfx_len: i64 := has_0x ? 2i64 : (has_0 ? 1i64 : 0i64)
            zprec2: i64 := (prec > rlen) ? (prec - rlen) : 0i64
            tot2: i64 := pfx_len + zprec2 + rlen
            pad4: i64 := (width > tot2) ? (width - tot2) : 0i64
            use_z2: bool := zpad && !left && prec < 0i64
            if !left && !use_z2 {
                for _p in 0..pad4 { _ := fmt_push_byte(buf, 32u8) }
            }
            if has_0x {
                _ := fmt_push_byte(buf, 48u8)
                _ := fmt_push_byte(buf, upper_h ? 88u8 : 120u8)
            } else if has_0 {
                _ := fmt_push_byte(buf, 48u8)
            }
            if use_z2 {
                for _p in 0..pad4 { _ := fmt_push_byte(buf, 48u8) }
            }
            for _zp in 0..zprec2 { _ := fmt_push_byte(buf, 48u8) }
            for ri in 0..rlen { _ := fmt_push_byte(buf, rev[rlen - 1i64 - ri]) }
            if left {
                for _p in 0..pad4 { _ := fmt_push_byte(buf, 32u8) }
            }
            next
        }
        if spec == 102u8 || spec == 70u8 || spec == 101u8 || spec == 69u8 || spec == 103u8 || spec == 71u8 || spec == 97u8 || spec == 65u8 {
            fv: f64 := f64_from_bits(mmu_ld_u64(va))
            va = va +% 8u32
            tmp_f: FmtBuf := uninit
            fmt_reset(&tmp_f)
            if spec == 97u8 || spec == 65u8 {
                _ := _zc_flat_fmt_hex_float(&tmp_f, fv, prec, spec == 65u8)
            } else {
                mode: i32 := 0i32
                if spec == 101u8 { mode = 1i32 }
                else if spec == 103u8 { mode = 2i32 }
                else if spec == 69u8 { mode = 3i32 }
                else if spec == 71u8 { mode = 4i32 }
                else if spec == 70u8 { mode = 5i32 }
                _ := _zc_flat_fmt_f64(&tmp_f, fv, prec, mode)
            }
            flen: i64 := tmp_f.len
            add_sign: bool := (plus || space) && (flen == 0i64 || tmp_f.data[0] != 45u8)
            tot3: i64 := flen + (add_sign ? 1i64 : 0i64)
            pad5: i64 := (width > tot3) ? (width - tot3) : 0i64
            if !left && !zpad {
                for _p in 0..pad5 { _ := fmt_push_byte(buf, 32u8) }
            }
            if add_sign {
                _ := fmt_push_byte(buf, plus ? 43u8 : 32u8)
            }
            if !left && zpad {
                if flen > 0i64 && tmp_f.data[0] == 45u8 {
                    _ := fmt_push_byte(buf, 45u8)
                    for _p in 0..pad5 { _ := fmt_push_byte(buf, 48u8) }
                    for di in 1..flen { _ := fmt_push_byte(buf, tmp_f.data[di]) }
                } else {
                    for _p in 0..pad5 { _ := fmt_push_byte(buf, 48u8) }
                    for di in 0..flen { _ := fmt_push_byte(buf, tmp_f.data[di]) }
                }
            } else {
                for di in 0..flen { _ := fmt_push_byte(buf, tmp_f.data[di]) }
            }
            if left {
                for _p in 0..pad5 { _ := fmt_push_byte(buf, 32u8) }
            }
            next
        }
    }
}

fn _zc_flat_snprintf_rt(m: &_ZcFlatMem, dst: u32, cap: u64, fmt: u32, va_base: u32) -> i32 {
    fb: FmtBuf := uninit
    fmt_reset(&fb)
    _zc_flat_fmt_rt(m, &fb, fmt, va_base)
    n: i64 := fb.len
    if cap > 0u64 && dst != 0u32 {
        lim: i64 := i64(cap -% 1u64)
        take: i64 := (n < lim) ? n : lim
        for i in 0..take {
            mmu_st_u8(dst +% u32(i), fb.data[i])
        }
        mmu_st_u8(dst +% u32(take), 0u8)
    }
    return i32(n)
}

fn _zc_flat_fprintf_rt(m: &_ZcFlatMem, fp: u32, fmt: u32, va_base: u32) -> i32 {
    fb: FmtBuf := uninit
    fmt_reset(&fb)
    _zc_flat_fmt_rt(m, &fb, fmt, va_base)
    if fp == 2u32 {
        _ := stdout_write(fb.data[0..fb.len])
    } else if fp == 3u32 {
        _ := stderr_write(fb.data[0..fb.len])
    }
    return i32(fb.len)
}

fn _zc_flat_fwrite(m: &_ZcFlatMem, src: u32, sz: u64, nmemb: u64, fp: u32) -> u64 {
    tot: u64 := sz *% nmemb
    if tot == 0u64 { return 0u64 }
    if fp != 2u32 && fp != 3u32 { return 0u64 }
    chunk: u8[1024] := [0u8; 1024]
    pos: u64 := 0u64
    for _step in 0..65536 {
        if pos >= tot { stop }
        rem: u64 := tot -% pos
        take: u64 := (rem < 1024u64) ? rem : 1024u64
        for i in 0u64..take {
            chunk[i] = mmu_ld_u8(src +% u32(pos +% i))
        }
        if fp == 2u32 {
            _ := stdout_write(chunk[0..i64(take)])
        } else {
            _ := stderr_write(chunk[0..i64(take)])
        }
        pos = pos +% take
    }
    return nmemb
}

// shortcut: read-only fopen buffered up to 64 KiB via std/fs; raise chunk buffer if larger files are opened
fn _zc_flat_fopen(m: &_ZcFlatMem, tab: u32, errno_p: u32, path: u32, mode: u32) -> u32 {
    if path == 0u32 || mode == 0u32 { return 0u32 }
    m0: u8 := mmu_ld_u8(mode)
    if m0 != 114u8 {
        if errno_p != 0u32 { mmu_st_u32(errno_p, 13u32) }
        return 0u32
    }
    slot: u32 := 16u32
    for s in 0u32..16u32 {
        sa: u32 := tab +% (s *% 24u32)
        if (mmu_ld_u32(sa +% 12u32) & 1u32) == 0u32 {
            slot = s
            stop
        }
    }
    if slot >= 16u32 {
        if errno_p != 0u32 { mmu_st_u32(errno_p, 24u32) }
        return 0u32
    }
    pbuf: u8[512] := [0u8; 512]
    plen: i64 := 0i64
    for i in 0..511 {
        c: u8 := mmu_ld_u8(path +% u32(i))
        if c == 0u8 { stop }
        pbuf[i] = c
        plen = plen + 1i64
    }
    if plen == 0i64 {
        if errno_p != 0u32 { mmu_st_u32(errno_p, 2u32) }
        return 0u32
    }
    fsz: u64 := switch fs_file_size(pbuf[0..plen]) {
        Ok(n) => n
        Err(_) => {
            if errno_p != 0u32 { mmu_st_u32(errno_p, 2u32) }
            return 0u32
        }
    }
    if fsz > 65536u64 {
        if errno_p != 0u32 { mmu_st_u32(errno_p, 27u32) }
        return 0u32
    }
    fbuf: u8[65536] := [0u8; 65536]
    nread: i64 := 0i64
    if fsz > 0u64 {
        nread = switch fs_read_file_into(pbuf[0..plen], fbuf[0..65536]) {
            Ok(n) => n
            Err(_) => {
                if errno_p != 0u32 { mmu_st_u32(errno_p, 5u32) }
                return 0u32
            }
        }
    }
    hptr: u32 := _zc_flat_malloc(m, u64((nread > 0i64) ? nread : 1i64))
    if hptr == 0u32 {
        if errno_p != 0u32 { mmu_st_u32(errno_p, 12u32) }
        return 0u32
    }
    for i in 0..nread {
        mmu_st_u8(hptr +% u32(i), fbuf[i])
    }
    saddr: u32 := tab +% (slot *% 24u32)
    mmu_st_u32(saddr, hptr)
    mmu_st_u32(saddr +% 4u32, u32(nread))
    mmu_st_u32(saddr +% 8u32, 0u32)
    mmu_st_u32(saddr +% 12u32, 1u32)
    mmu_st_u32(saddr +% 16u32, 0u32)
    return 16u32 +% slot
}

fn _zc_flat_fclose(m: &_ZcFlatMem, tab: u32, fp: u32) -> i32 {
    if fp < 16u32 || fp >= 32u32 { return 0i32 }
    saddr: u32 := tab +% ((fp -% 16u32) *% 24u32)
    fl: u32 := mmu_ld_u32(saddr +% 12u32)
    if (fl & 1u32) == 0u32 { return -1i32 }
    hptr: u32 := mmu_ld_u32(saddr)
    if hptr != 0u32 { _zc_flat_free(m, hptr) }
    mmu_st_u32(saddr, 0u32)
    mmu_st_u32(saddr +% 4u32, 0u32)
    mmu_st_u32(saddr +% 8u32, 0u32)
    mmu_st_u32(saddr +% 12u32, 0u32)
    mmu_st_u32(saddr +% 16u32, 0u32)
    return 0i32
}

fn _zc_flat_getc(m: &_ZcFlatMem, tab: u32, fp: u32) -> i32 {
    if fp == 1u32 {
        ib: u8[1] := [0u8; 1]
        nr: u32 := switch stdin_read(ib[0..1]) {
            Ok(n) => n
            Err(_) => 0u32
        }
        return (nr == 1u32) ? i32(ib[0]) : -1i32
    }
    if fp < 16u32 || fp >= 32u32 { return -1i32 }
    saddr: u32 := tab +% ((fp -% 16u32) *% 24u32)
    fl: u32 := mmu_ld_u32(saddr +% 12u32)
    if (fl & 1u32) == 0u32 { return -1i32 }
    if (fl & 8u32) != 0u32 {
        ch_u: i32 := i32(mmu_ld_u32(saddr +% 16u32))
        mmu_st_u32(saddr +% 12u32, fl & (~8u32))
        return ch_u
    }
    pos: u32 := mmu_ld_u32(saddr +% 8u32)
    flen: u32 := mmu_ld_u32(saddr +% 4u32)
    if pos >= flen {
        mmu_st_u32(saddr +% 12u32, fl | 2u32)
        return -1i32
    }
    hptr: u32 := mmu_ld_u32(saddr)
    ch: u8 := mmu_ld_u8(hptr +% pos)
    mmu_st_u32(saddr +% 8u32, pos +% 1u32)
    return i32(ch)
}

fn _zc_flat_ungetc(m: &_ZcFlatMem, tab: u32, c: i32, fp: u32) -> i32 {
    if c == -1i32 || fp < 16u32 || fp >= 32u32 { return -1i32 }
    saddr: u32 := tab +% ((fp -% 16u32) *% 24u32)
    fl: u32 := mmu_ld_u32(saddr +% 12u32)
    if (fl & 1u32) == 0u32 { return -1i32 }
    mmu_st_u32(saddr +% 16u32, u32(u8(c)))
    mmu_st_u32(saddr +% 12u32, (fl | 8u32) & (~2u32))
    return i32(u8(c))
}

fn _zc_flat_fread(m: &_ZcFlatMem, tab: u32, dst: u32, sz: u64, nmemb: u64, fp: u32) -> u64 {
    tot: u64 := sz *% nmemb
    if tot == 0u64 { return 0u64 }
    got: u64 := 0u64
    for i in 0u64..tot {
        ch: i32 := _zc_flat_getc(m, tab, fp)
        if ch < 0i32 { stop }
        mmu_st_u8(dst +% u32(i), u8(ch))
        got = got +% 1u64
    }
    return got / sz
}

fn _zc_flat_fgets(m: &_ZcFlatMem, tab: u32, dst: u32, n: i32, fp: u32) -> u32 {
    if n <= 0i32 { return 0u32 }
    i: i32 := 0i32
    lim: i32 := n - 1i32
    for _k in 0..lim {
        ch: i32 := _zc_flat_getc(m, tab, fp)
        if ch < 0i32 { stop }
        mmu_st_u8(dst +% u32(i), u8(ch))
        i = i + 1i32
        if ch == 10i32 { stop }
    }
    if i == 0i32 { return 0u32 }
    mmu_st_u8(dst +% u32(i), 0u8)
    return dst
}

fn _zc_flat_fseek(m: &_ZcFlatMem, tab: u32, fp: u32, off: i64, whence: i32) -> i32 {
    if fp < 16u32 || fp >= 32u32 { return -1i32 }
    saddr: u32 := tab +% ((fp -% 16u32) *% 24u32)
    fl: u32 := mmu_ld_u32(saddr +% 12u32)
    if (fl & 1u32) == 0u32 { return -1i32 }
    flen: i64 := i64(mmu_ld_u32(saddr +% 4u32))
    pos: i64 := i64(mmu_ld_u32(saddr +% 8u32))
    base: i64 := (whence == 0i32) ? 0i64 : ((whence == 1i32) ? pos : flen)
    npos: i64 := base + off
    if npos < 0i64 { return -1i32 }
    mmu_st_u32(saddr +% 8u32, u32(npos))
    mmu_st_u32(saddr +% 12u32, fl & (~10u32))
    return 0i32
}

fn _zc_flat_ftell(m: &_ZcFlatMem, tab: u32, fp: u32) -> i64 {
    if fp < 16u32 || fp >= 32u32 { return -1i64 }
    saddr: u32 := tab +% ((fp -% 16u32) *% 24u32)
    fl: u32 := mmu_ld_u32(saddr +% 12u32)
    if (fl & 1u32) == 0u32 { return -1i64 }
    return i64(mmu_ld_u32(saddr +% 8u32))
}

fn _zc_flat_feof(m: &_ZcFlatMem, tab: u32, fp: u32) -> i32 {
    if fp < 16u32 || fp >= 32u32 { return 0i32 }
    saddr: u32 := tab +% ((fp -% 16u32) *% 24u32)
    return ((mmu_ld_u32(saddr +% 12u32) & 2u32) != 0u32) ? 1i32 : 0i32
}

fn _zc_flat_ferror(m: &_ZcFlatMem, tab: u32, fp: u32) -> i32 {
    if fp < 16u32 || fp >= 32u32 { return 0i32 }
    saddr: u32 := tab +% ((fp -% 16u32) *% 24u32)
    return ((mmu_ld_u32(saddr +% 12u32) & 4u32) != 0u32) ? 1i32 : 0i32
}

fn _zc_flat_clearerr(m: &_ZcFlatMem, tab: u32, fp: u32) {
    if fp < 16u32 || fp >= 32u32 { return }
    saddr: u32 := tab +% ((fp -% 16u32) *% 24u32)
    fl: u32 := mmu_ld_u32(saddr +% 12u32)
    mmu_st_u32(saddr +% 12u32, fl & (~6u32))
}

fn _zc_flat_gmtime(m: &_ZcFlatMem, tm_addr: u32, ts: i64) -> u32 {
    days: i64 := ts / 86400i64
    sod: i64 := ts % 86400i64
    if sod < 0i64 {
        sod = sod + 86400i64
        days = days - 1i64
    }
    sec: i32 := i32(sod % 60i64)
    min_v: i32 := i32((sod / 60i64) % 60i64)
    hr: i32 := i32(sod / 3600i64)
    wday: i32 := i32(((days + 4i64) % 7i64 + 7i64) % 7i64)
    z: i64 := days + 719468i64
    era: i64 := ((z >= 0i64) ? z : (z - 146096i64)) / 146097i64
    doe: i64 := z - era * 146097i64
    yoe: i64 := (doe - doe / 1460i64 + doe / 36524i64 - doe / 146096i64) / 365i64
    yr: i64 := yoe + era * 400i64
    doy: i64 := doe - (365i64 * yoe + yoe / 4i64 - yoe / 100i64)
    mp: i64 := (5i64 * doy + 2i64) / 153i64
    mday: i64 := doy - (153i64 * mp + 2i64) / 5i64 + 1i64
    mon: i64 := mp + ((mp < 10i64) ? 3i64 : -9i64)
    if mon <= 2i64 { yr = yr + 1i64 }
    is_leap: bool := ((yr % 4i64 == 0i64) && (yr % 100i64 != 0i64)) || (yr % 400i64 == 0i64)
    yday: i64 := doy + ((mon >= 3i64) ? (is_leap ? 60i64 : 59i64) : -306i64)
    mmu_st_u32(tm_addr, u32(sec))
    mmu_st_u32(tm_addr +% 4u32, u32(min_v))
    mmu_st_u32(tm_addr +% 8u32, u32(hr))
    mmu_st_u32(tm_addr +% 12u32, u32(mday))
    mmu_st_u32(tm_addr +% 16u32, u32(mon - 1i64))
    mmu_st_u32(tm_addr +% 20u32, u32(yr - 1900i64))
    mmu_st_u32(tm_addr +% 24u32, u32(wday))
    mmu_st_u32(tm_addr +% 28u32, u32(yday))
    mmu_st_u32(tm_addr +% 32u32, 0u32)
    return tm_addr
}

fn _zc_flat_mktime(m: &_ZcFlatMem, tm_addr: u32) -> i64 {
    if tm_addr == 0u32 { return -1i64 }
    sec: i64 := i64(i32(mmu_ld_u32(tm_addr)))
    min_v: i64 := i64(i32(mmu_ld_u32(tm_addr +% 4u32)))
    hr: i64 := i64(i32(mmu_ld_u32(tm_addr +% 8u32)))
    mday: i64 := i64(i32(mmu_ld_u32(tm_addr +% 12u32)))
    mon: i64 := i64(i32(mmu_ld_u32(tm_addr +% 16u32))) + 1i64
    yr: i64 := i64(i32(mmu_ld_u32(tm_addr +% 20u32))) + 1900i64
    if mon <= 2i64 { yr = yr - 1i64 }
    era: i64 := ((yr >= 0i64) ? yr : (yr - 399i64)) / 400i64
    yoe: i64 := yr - era * 400i64
    mp: i64 := mon + ((mon > 2i64) ? -3i64 : 9i64)
    doy: i64 := (153i64 * mp + 2i64) / 5i64 + mday - 1i64
    doe: i64 := yoe * 365i64 + yoe / 4i64 - yoe / 100i64 + doy
    days: i64 := era * 146097i64 + doe - 719468i64
    return days * 86400i64 + hr * 3600i64 + min_v * 60i64 + sec
}

fn _zc_flat_push_2d(buf: &FmtBuf, v: i32) {
    a: i32 := (v < 0i32) ? 0i32 : v
    _ := fmt_push_byte(buf, 48u8 + u8((a / 10i32) % 10i32))
    _ := fmt_push_byte(buf, 48u8 + u8(a % 10i32))
}

fn _zc_flat_strftime(m: &_ZcFlatMem, dst: u32, cap: u64, fmt: u32, tm_addr: u32) -> u64 {
    fb: FmtBuf := uninit
    fmt_reset(&fb)
    sec: i32 := i32(mmu_ld_u32(tm_addr))
    min_v: i32 := i32(mmu_ld_u32(tm_addr +% 4u32))
    hr: i32 := i32(mmu_ld_u32(tm_addr +% 8u32))
    mday: i32 := i32(mmu_ld_u32(tm_addr +% 12u32))
    mon: i32 := i32(mmu_ld_u32(tm_addr +% 16u32)) + 1i32
    yr: i32 := i32(mmu_ld_u32(tm_addr +% 20u32)) + 1900i32
    fi: u32 := 0u32
    for _k in 0..4096 {
        ch: u8 := mmu_ld_u8(fmt +% fi)
        if ch == 0u8 { stop }
        if ch == 37u8 {
            fi = fi +% 1u32
            sp: u8 := mmu_ld_u8(fmt +% fi)
            if sp == 0u8 { stop }
            if sp == 89u8 { _ := fmt_push_i64(&fb, i64(yr)) }
            else if sp == 109u8 { _zc_flat_push_2d(&fb, mon) }
            else if sp == 100u8 { _zc_flat_push_2d(&fb, mday) }
            else if sp == 72u8 { _zc_flat_push_2d(&fb, hr) }
            else if sp == 77u8 { _zc_flat_push_2d(&fb, min_v) }
            else if sp == 83u8 { _zc_flat_push_2d(&fb, sec) }
            else if sp == 37u8 { _ := fmt_push_byte(&fb, 37u8) }
            else if sp == 99u8 || sp == 120u8 {
                _ := fmt_push_i64(&fb, i64(yr))
                _ := fmt_push_byte(&fb, 45u8)
                _zc_flat_push_2d(&fb, mon)
                _ := fmt_push_byte(&fb, 45u8)
                _zc_flat_push_2d(&fb, mday)
                if sp == 99u8 {
                    _ := fmt_push_byte(&fb, 32u8)
                    _zc_flat_push_2d(&fb, hr)
                    _ := fmt_push_byte(&fb, 58u8)
                    _zc_flat_push_2d(&fb, min_v)
                    _ := fmt_push_byte(&fb, 58u8)
                    _zc_flat_push_2d(&fb, sec)
                }
            } else if sp == 88u8 {
                _zc_flat_push_2d(&fb, hr)
                _ := fmt_push_byte(&fb, 58u8)
                _zc_flat_push_2d(&fb, min_v)
                _ := fmt_push_byte(&fb, 58u8)
                _zc_flat_push_2d(&fb, sec)
            } else {
                _ := fmt_push_byte(&fb, sp)
            }
        } else {
            _ := fmt_push_byte(&fb, ch)
        }
        fi = fi +% 1u32
    }
    if cap == 0u64 || u64(fb.len) >= cap { return 0u64 }
    for i in 0..fb.len {
        mmu_st_u8(dst +% u32(i), fb.data[i])
    }
    mmu_st_u8(dst +% u32(fb.len), 0u8)
    return u64(fb.len)
}

#[noinline]
fn _zc_flat_strtol(m: &_ZcFlatMem, nptr: u32, endptr: u32, base_in: i32) -> i64 {
    i: u32 := 0u32
    for _ws in 0..4096 {
        c: u8 := mmu_ld_u8(nptr +% i)
        if c != 32u8 && c != 9u8 && c != 10u8 && c != 13u8 { stop }
        i = i +% 1u32
    }
    neg: bool := false
    if mmu_ld_u8(nptr +% i) == 45u8 {
        neg = true
        i = i +% 1u32
    } else if mmu_ld_u8(nptr +% i) == 43u8 {
        i = i +% 1u32
    }
    base: i32 := base_in
    if base == 0i32 {
        if mmu_ld_u8(nptr +% i) == 48u8 {
            c2: u8 := mmu_ld_u8(nptr +% i +% 1u32)
            if c2 == 120u8 || c2 == 88u8 {
                base = 16i32
                i = i +% 2u32
            } else {
                base = 8i32
            }
        } else {
            base = 10i32
        }
    } else if base == 16i32 && mmu_ld_u8(nptr +% i) == 48u8 {
        c2: u8 := mmu_ld_u8(nptr +% i +% 1u32)
        if c2 == 120u8 || c2 == 88u8 { i = i +% 2u32 }
    }
    acc: u64 := 0u64
    digs: i64 := 0i64
    for _d in 0..1024 {
        c: u8 := mmu_ld_u8(nptr +% i)
        d: i32 := -1i32
        if c >= 48u8 && c <= 57u8 { d = i32(c - 48u8) }
        else if c >= 97u8 && c <= 122u8 { d = i32(c - 87u8) }
        else if c >= 65u8 && c <= 90u8 { d = i32(c - 55u8) }
        if d < 0i32 || d >= base { stop }
        acc = acc * u64(base) + u64(d)
        digs = digs + 1i64
        i = i +% 1u32
    }
    if endptr != 0u32 {
        mmu_st_u32(endptr, (digs > 0i64) ? (nptr +% i) : nptr)
    }
    return (neg) ? (-i64(acc)) : i64(acc)
}
""".strip()

_IDENT_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_]*)\b")
_BUILTIN_ALLOC_TAGS = (("malloc", 1000001), ("calloc", 1000002), ("realloc", 1000003), ("free", 1000004))


def _split_runtime_blocks(src: str) -> List[Tuple[str, str]]:
    """Split `_FLAT_MEM_RUNTIME` into ordered `(name, block_source)` top-level definitions."""
    blocks: List[Tuple[str, str]] = []
    cur_name: Optional[str] = None
    cur_lines: List[str] = []
    pending_attrs: List[str] = []
    for line in src.splitlines():
        if line.strip().startswith("#["):
            pending_attrs.append(line)
            continue
        m = re.match(r"^(?:struct|fn)\s+([A-Za-z_][A-Za-z0-9_]*)\b", line)
        if m:
            if cur_name is not None:
                blocks.append((cur_name, "\n".join(cur_lines).rstrip()))
            cur_name = m.group(1)
            cur_lines = pending_attrs + [line]
            pending_attrs = []
        elif cur_name is not None:
            if pending_attrs:
                cur_lines.extend(pending_attrs)
                pending_attrs = []
            cur_lines.append(line)
    if cur_name is not None:
        blocks.append((cur_name, "\n".join(cur_lines).rstrip()))
    return blocks


def _prune_flat_runtime(user_code: str) -> str:
    """Emit only the transitive closure of `_FLAT_MEM_RUNTIME` defs referenced by `user_code`."""
    blocks = _split_runtime_blocks(_FLAT_MEM_RUNTIME)
    by_name = {nm: blk for nm, blk in blocks}
    needed: Set[str] = set()
    work: List[str] = [tok for tok in _IDENT_RE.findall(user_code) if tok in by_name]
    while work:
        nm = work.pop()
        if nm in needed:
            continue
        needed.add(nm)
        for dep in _IDENT_RE.findall(by_name[nm]):
            if dep in by_name and dep not in needed:
                work.append(dep)
    return "\n\n".join(blk for nm, blk in blocks if nm in needed)


@dataclass
class _VarSlot:
    zc_name: str
    zc_type: str
    c_type: CType
    in_mem: bool = False  # True => `zc_name` holds a `u32` MMU offset in `_ZcFlatMem`
    is_ref_scalar: bool = False  # True => `zc_name` is a native ZC `&T` scalar ref parameter
    native_array_len: Optional[int] = None  # non-None => native ZC `T[N]` local or `&T[N]` param
    is_native_array_param: bool = False  # True => `&T[N]` param (already a reference)


def _stmt_always_exits_switch(stmt: CStmt) -> bool:
    if isinstance(stmt, (CBreak, CReturn, CGoto)):
        return True
    if isinstance(stmt, CBlock):
        return bool(stmt.stmts) and _stmt_always_exits_switch(stmt.stmts[-1])
    if isinstance(stmt, CIf):
        return (
            stmt.else_branch is not None
            and _stmt_always_exits_switch(stmt.then_branch)
            and _stmt_always_exits_switch(stmt.else_branch)
        )
    if isinstance(stmt, CLabel):
        return stmt.stmt is not None and _stmt_always_exits_switch(stmt.stmt)
    return False


def _stmt_always_exits(stmt: CStmt) -> bool:
    if isinstance(stmt, (CReturn, CBreak, CContinue, CGoto)):
        return True
    if isinstance(stmt, CBlock):
        return bool(stmt.stmts) and _stmt_always_exits(stmt.stmts[-1])
    if isinstance(stmt, CIf):
        return (
            stmt.else_branch is not None
            and _stmt_always_exits(stmt.then_branch)
            and _stmt_always_exits(stmt.else_branch)
        )
    if isinstance(stmt, CLabel):
        return stmt.stmt is not None and _stmt_always_exits(stmt.stmt)
    return False


def _is_u8_byte_ptr_type(cty: Optional[CType], layout: FlatLayout) -> bool:
    if cty is None or cty.ptr_depth != 1 or cty.array_dims:
        return False
    return layout.scalar_zc_type(cty.pointee()) in ("u8", "i8")


def _classify_wire_u32_helper(fn: CFuncDecl, layout: FlatLayout) -> Optional[Tuple[str, ...]]:
    """Detect trivial non-recursive 4-byte LE wire u32 load/store leaf helpers (pure AST)."""
    if sys.byteorder != "little" or fn.body is None:
        return None
    stmts = fn.body.stmts
    if len(fn.params) == 1 and len(stmts) == 1 and isinstance(stmts[0], CReturn) and isinstance(stmts[0].value, CBinOp):
        p0 = fn.params[0]
        if not _is_u8_byte_ptr_type(p0.type, layout) or layout.scalar_zc_type(fn.ret_type) != "u32":
            return None
        terms: List[CExpr] = []
        stack: List[CExpr] = [stmts[0].value]
        while stack:
            cur = stack.pop()
            if isinstance(cur, CBinOp) and cur.op == "|":
                stack.append(cur.right)
                stack.append(cur.left)
            else:
                terms.append(cur)
        if len(terms) != 4:
            return None
        shifts: Dict[int, int] = {}
        for t in terms:
            sh = 0
            inner = t
            if isinstance(inner, CBinOp) and inner.op == "<<":
                sv = layout.eval_const(inner.right)
                if sv not in (0, 8, 16, 24):
                    return None
                sh = sv
                inner = inner.left
            while isinstance(inner, CCast):
                if layout.scalar_zc_type(inner.target_type) not in ("u32", "i32", "u64", "i64", "u8"):
                    return None
                inner = inner.expr
            if not isinstance(inner, CIndex) or not isinstance(inner.base, CIdent) or inner.base.name != p0.name:
                return None
            idx_v = layout.eval_const(inner.index)
            if idx_v not in (0, 1, 2, 3) or idx_v in shifts:
                return None
            shifts[idx_v] = sh
        if shifts == {0: 0, 1: 8, 2: 16, 3: 24}:
            return ("ld_u32",)
        return None
    if len(fn.params) == 2 and len(stmts) == 4 and layout.scalar_zc_type(fn.ret_type) == "void":
        p0, p1 = fn.params[0], fn.params[1]
        if not _is_u8_byte_ptr_type(p0.type, layout) or layout.scalar_zc_type(p1.type) != "u32":
            return None
        shifts_st: Dict[int, int] = {}
        for st in stmts:
            if not isinstance(st, CExprStmt) or not isinstance(st.expr, CAssign) or st.expr.op != "=":
                return None
            tgt = st.expr.target
            if not isinstance(tgt, CIndex) or not isinstance(tgt.base, CIdent) or tgt.base.name != p0.name:
                return None
            k = layout.eval_const(tgt.index)
            if k not in (0, 1, 2, 3) or k in shifts_st:
                return None
            rhs = st.expr.value
            while isinstance(rhs, CCast) and layout.scalar_zc_type(rhs.target_type) in ("u8", "u32", "i32"):
                rhs = rhs.expr
            if isinstance(rhs, CBinOp) and rhs.op == "&":
                if layout.eval_const(rhs.right) != 0xFF:
                    return None
                rhs = rhs.left
            sh = 0
            if isinstance(rhs, CBinOp) and rhs.op == ">>":
                sv = layout.eval_const(rhs.right)
                if sv not in (8, 16, 24):
                    return None
                sh = sv
                rhs = rhs.left
            if not isinstance(rhs, CIdent) or rhs.name != p1.name:
                return None
            shifts_st[k] = sh
        if shifts_st == {0: 0, 1: 8, 2: 16, 3: 24}:
            return ("st_u32",)
    return None


def _collect_local_mutated_vars(stmt: Optional[CStmt]) -> Set[str]:
    mut: Set[str] = set()
    if stmt is None:
        return mut
    for e in _walk_exprs(stmt):
        if isinstance(e, CAssign):
            t = e.target
            while isinstance(t, CMember) and not t.is_arrow:
                t = t.base
            if isinstance(t, CIdent):
                mut.add(t.name)
        elif isinstance(e, CUnaryOp) and e.op in ("++", "--", "post++", "post--") and isinstance(e.operand, CIdent):
            mut.add(e.operand.name)
    return mut


def _collect_ident_names_in_stmts(stmts: Sequence[CStmt]) -> Set[str]:
    names: Set[str] = set()
    for st in stmts:
        for e in _walk_exprs(st):
            if isinstance(e, CIdent):
                names.add(e.name)
    return names


def _collect_decl_names_in_stmts(stmts: Sequence[CStmt]) -> Set[str]:
    names: Set[str] = set()
    for st in stmts:
        for sub in _walk_stmts(st):
            if isinstance(sub, CVarDecl):
                names.add(sub.name)
    return names


def _collect_ident_uses_with_parent(stmt: Optional[CStmt]) -> List[Tuple[str, Optional[object], str]]:
    """Return `(ident_name, parent_node, role)` for every identifier inside `stmt`."""
    out: List[Tuple[str, Optional[object], str]] = []
    if stmt is None:
        return out

    def _ve(e: Optional[CExpr], parent: Optional[object], role: str) -> None:
        if e is None:
            return
        if isinstance(e, CIdent):
            out.append((e.name, parent, role))
            return
        if isinstance(e, CUnaryOp):
            _ve(e.operand, e, f"unary:{e.op}")
        elif isinstance(e, CBinOp):
            _ve(e.left, e, f"bin_l:{e.op}")
            _ve(e.right, e, f"bin_r:{e.op}")
        elif isinstance(e, CAssign):
            _ve(e.target, e, f"assign_l:{e.op}")
            _ve(e.value, e, f"assign_r:{e.op}")
        elif isinstance(e, CCast):
            _ve(e.expr, e, "cast")
        elif isinstance(e, CCall):
            _ve(e.callee, e, "callee")
            for idx_a, a in enumerate(e.args):
                _ve(a, e, f"arg:{idx_a}")
        elif isinstance(e, CIndex):
            _ve(e.base, e, "index_base")
            _ve(e.index, e, "index_idx")
        elif isinstance(e, CMember):
            _ve(e.base, e, "member_base")
        elif isinstance(e, CTernary):
            _ve(e.cond, e, "tern_cond")
            _ve(e.then_expr, e, "tern_then")
            _ve(e.else_expr, e, "tern_else")
        elif isinstance(e, (CSizeof, CAlignof)):
            if e.expr is not None:
                _ve(e.expr, e, "sizeof" if isinstance(e, CSizeof) else "alignof")
        elif isinstance(e, CBuiltinTypesCompatible):
            pass
        elif isinstance(e, CBuiltinChooseExpr):
            _ve(e.cond, e, "choose_cond")
            _ve(e.then_expr, e, "choose_then")
            _ve(e.else_expr, e, "choose_else")
        elif isinstance(e, CComma):
            for sub in e.exprs:
                _ve(sub, e, "comma")
        elif isinstance(e, CInitList):
            for it in e.items:
                _ve(it, e, "init_item")
        elif isinstance(e, CStmtExpr) and e.block is not None:
            _vs(e.block)

    def _vs(st: Optional[CStmt]) -> None:
        if st is None:
            return
        if isinstance(st, CBlock):
            for sub in st.stmts:
                _vs(sub)
        elif isinstance(st, CVarDecl):
            _ve(st.init, st, "decl_init")
        elif isinstance(st, CExprStmt):
            _ve(st.expr, st, "expr_stmt")
        elif isinstance(st, CReturn):
            _ve(st.value, st, "return")
        elif isinstance(st, CIf):
            _ve(st.cond, st, "if_cond")
            _vs(st.then_branch)
            _vs(st.else_branch)
        elif isinstance(st, (CWhile, CDoWhile)):
            _ve(st.cond, st, "loop_cond")
            _vs(st.body)
        elif isinstance(st, CFor):
            if isinstance(st.init, CStmt):
                _vs(st.init)
            elif isinstance(st.init, CExpr):
                _ve(st.init, st, "for_init")
            _ve(st.cond, st, "for_cond")
            _ve(st.step, st, "for_step")
            _vs(st.body)
        elif isinstance(st, CSwitch):
            _ve(st.expr, st, "switch_expr")
            for c in st.cases:
                _ve(c.value, c, "case_val")
                for cs in c.stmts:
                    _vs(cs)
        elif isinstance(st, CLabel):
            _vs(st.stmt)
        elif isinstance(st, CGotoExpr):
            _ve(st.target, st, "goto_expr")

    _vs(stmt)
    return out


def _find_tail_cleanup_goto(body: CBlock) -> Optional[Tuple[str, int, int]]:
    """Return `(label_name, first_goto_stmt_idx, label_stmt_idx)` for single forward tail-cleanup gotos."""
    all_stmts = _walk_stmts(body)
    if any(isinstance(s, CGotoExpr) for s in all_stmts):
        return None
    if any(isinstance(e, CAddrOfLabel) for e in _walk_exprs(body)):
        return None
    goto_labels = {s.label for s in all_stmts if isinstance(s, CGoto)}
    if len(goto_labels) != 1:
        return None
    lbl_name = next(iter(goto_labels))
    label_hits = [s for s in all_stmts if isinstance(s, CLabel) and s.name == lbl_name]
    if len(label_hits) != 1:
        return None
    top_label_idx: Optional[int] = None
    for idx, st in enumerate(body.stmts):
        if isinstance(st, CLabel) and st.name == lbl_name:
            top_label_idx = idx
            break
    if top_label_idx is None or top_label_idx < 1:
        return None
    # No goto inside or after the cleanup label block
    for st in body.stmts[top_label_idx:]:
        if any(isinstance(s, CGoto) for s in _walk_stmts(st)):
            return None
    first_goto_idx: Optional[int] = None
    for idx, st in enumerate(body.stmts[:top_label_idx]):
        if any(isinstance(s, CGoto) and s.label == lbl_name for s in _walk_stmts(st)):
            first_goto_idx = idx
            break
    if first_goto_idx is None:
        return None
    # Every identifier referenced in the cleanup tail that is declared anywhere before `top_label_idx`
    # must be declared at top level strictly before `first_goto_idx` so it stays in scope.
    tail_idents = _collect_ident_names_in_stmts(body.stmts[top_label_idx:])
    decls_before = _collect_decl_names_in_stmts(body.stmts[:top_label_idx])
    top_decls_safe = {st.name for st in body.stmts[:first_goto_idx] if isinstance(st, CVarDecl)}
    for nm in tail_idents:
        if nm in decls_before and nm not in top_decls_safe:
            return None
    return (lbl_name, first_goto_idx, top_label_idx)


def _compute_sccs(nodes: Sequence[str], adj: Dict[str, Set[str]]) -> List[List[str]]:
    idx_counter = [0]
    indices: Dict[str, int] = {}
    lowlink: Dict[str, int] = {}
    stack: List[str] = []
    on_stack: Set[str] = set()
    sccs: List[List[str]] = []

    def _strongconnect(v: str) -> None:
        indices[v] = idx_counter[0]
        lowlink[v] = idx_counter[0]
        idx_counter[0] += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj.get(v, ()):
            if w not in indices:
                _strongconnect(w)
                if lowlink[w] < lowlink[v]:
                    lowlink[v] = lowlink[w]
            elif w in on_stack:
                if indices[w] < lowlink[v]:
                    lowlink[v] = indices[w]
        if lowlink[v] == indices[v]:
            comp: List[str] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for n in nodes:
        if n not in indices:
            _strongconnect(n)
    return sccs


# 4-state unwind/trap effect lattice (report §4.1.3):
# NoUnwind (0) allows omitting `_m.jmp_target != 0u32` checks; MayTrap (1) is
# orthogonal to longjmp unwinding; MayUnwind (2) and Unknown (4) force checks.
EFF_NO_UNWIND = 0
EFF_MAY_TRAP = 1
EFF_MAY_UNWIND = 2
EFF_UNKNOWN = 4

_TRAP_CALLEE_NAMES = frozenset({"abort", "exit", "_exit", "_Exit", "mmu_trap"})


def _canon_sig_kind(ct: Optional[CType]) -> Optional[Any]:
    if ct is None:
        return None
    if ct.kind == "fn_ptr":
        return (
            "fn",
            _canon_sig_kind(ct.ret),
            tuple(_canon_sig_kind(p) for p in ct.params),
            bool(ct.is_variadic),
        )
    if ct.ptr_depth > 0 or ct.array_dims:
        if ct.kind == "void":
            return ("ptr", "void", None, ct.ptr_depth)
        if ct.kind in ("struct", "union"):
            return ("ptr", ct.kind, ct.name, ct.ptr_depth)
        if ct.kind in ("i8", "u8"):
            return ("ptr", "char", None, ct.ptr_depth)
        return ("ptr", ct.kind, None, ct.ptr_depth)
    if ct.kind == "void":
        return ("void",)
    if ct.kind in ("struct", "union"):
        return ("agg", ct.name)
    if ct.kind == "prim" and ct.name in ("f32", "f64"):
        return (ct.name,)
    if ct.kind in ("f32", "f64"):
        return (ct.kind,)
    return ("int",)


def _sig_kind_compatible(want: Optional[Any], got: Optional[Any], *, allow_int_to_ptr: bool = False) -> bool:
    if want is None or got is None or want == got:
        return True
    if want[0] == "ptr" and got[0] == "ptr":
        # Conservative C11 void* / object-ptr compatibility at equal indirection depth
        # (points-to refinement narrows actual assigned callback targets below).
        if want[3] == got[3] and (want[1] == "void" or got[1] == "void"):
            return True
        if want[3] == got[3] and want[1] == "char" and got[1] == "char":
            return True
        return False
    if allow_int_to_ptr and want[0] == "ptr" and got[0] == "int":
        return True
    return False


def _fn_ptr_sig_matches(
    fp_ct: Optional[CType],
    fn: CFuncDecl,
    n_args: int,
    arg_kinds: Optional[Sequence[Optional[Any]]] = None,
    want_ret_void: Optional[bool] = None,
) -> bool:
    if fn.is_variadic:
        if n_args < len(fn.params):
            return False
    elif len(fn.params) != n_args:
        return False
    fn_ret_k = _canon_sig_kind(fn.ret_type)
    if want_ret_void is not None and fn_ret_k is not None:
        if (fn_ret_k == ("void",)) != want_ret_void:
            return False
    if fp_ct is not None and fp_ct.kind == "fn_ptr":
        if not fp_ct.is_variadic and len(fp_ct.params) != len(fn.params):
            return False
        if fp_ct.ret is not None and fn_ret_k is not None:
            want_rk = _canon_sig_kind(fp_ct.ret)
            # In C, a caller ignoring a non-void return (or typed fn_ptr) still matches
            # only when void-ness agrees with the declared function-pointer type.
            if want_rk is not None and not _sig_kind_compatible(want_rk, fn_ret_k):
                return False
        for pt, fp in zip(fp_ct.params, fn.params):
            if not _sig_kind_compatible(_canon_sig_kind(pt), _canon_sig_kind(fp.type)):
                return False
        return True
    if arg_kinds is not None:
        for ak, fp in zip(arg_kinds, fn.params):
            if not _sig_kind_compatible(_canon_sig_kind(fp.type), ak, allow_int_to_ptr=True):
                return False
    return True


def _lookup_field_type(bt: Optional[CType], fname: str, layout: FlatLayout) -> Optional[CType]:
    if bt is None:
        return None
    for f in layout._fields_of(bt):
        if f.name == fname:
            return f.type
    return None


def _resolve_expr_ctype_shallow(
    expr: CExpr,
    pmap: Dict[str, CType],
    vmap: Dict[str, CType],
    gmap: Dict[str, CType],
    layout: FlatLayout,
) -> Optional[CType]:
    if isinstance(expr, CUnaryOp) and expr.op == "*":
        op_t = _resolve_expr_ctype_shallow(expr.operand, pmap, vmap, gmap, layout)
        if op_t is None:
            return None
        if op_t.kind == "fn_ptr":
            return op_t
        if op_t.ptr_depth > 0:
            return replace(op_t, ptr_depth=op_t.ptr_depth - 1)
        return op_t
    if isinstance(expr, CUnaryOp) and expr.op == "&":
        op_t = _resolve_expr_ctype_shallow(expr.operand, pmap, vmap, gmap, layout)
        if op_t is None:
            return None
        return replace(op_t, ptr_depth=op_t.ptr_depth + 1)
    if isinstance(expr, CIdent):
        if expr.name in vmap:
            return vmap[expr.name]
        if expr.name in pmap:
            return pmap[expr.name]
        return gmap.get(expr.name)
    if isinstance(expr, CMember):
        bt = _resolve_expr_ctype_shallow(expr.base, pmap, vmap, gmap, layout)
        return _lookup_field_type(bt, expr.field, layout)
    if isinstance(expr, CIndex):
        bt = _resolve_expr_ctype_shallow(expr.base, pmap, vmap, gmap, layout)
        if bt is None:
            return None
        if bt.array_dims:
            return replace(bt, array_dims=bt.array_dims[1:])
        if bt.ptr_depth > 0:
            return replace(bt, ptr_depth=bt.ptr_depth - 1)
        return None
    if isinstance(expr, CCast):
        return expr.target_type
    if isinstance(expr, CTernary):
        t1 = _resolve_expr_ctype_shallow(expr.then_expr, pmap, vmap, gmap, layout)
        t2 = _resolve_expr_ctype_shallow(expr.else_expr, pmap, vmap, gmap, layout)
        return t1 if t1 is not None else t2
    return None


def _pts_node_for_expr(
    expr: CExpr,
    fn_nm: Optional[str],
    pmap: Dict[str, CType],
    vmap: Dict[str, CType],
    gmap: Dict[str, CType],
    layout: FlatLayout,
) -> Optional[Tuple[str, ...]]:
    while isinstance(expr, CUnaryOp) and expr.op == "*":
        expr = expr.operand
    if isinstance(expr, CCast):
        # Preserve node only if cast keeps fn_ptr kind (ignore int-to-fnptr casts).
        if expr.target_type.kind != "fn_ptr":
            return None
        return _pts_node_for_expr(expr.expr, fn_nm, pmap, vmap, gmap, layout)
    if isinstance(expr, CIdent):
        if fn_nm is not None and (expr.name in vmap or expr.name in pmap):
            return ("var", fn_nm, expr.name)
        if expr.name in gmap:
            return ("glob", expr.name)
        return None
    if isinstance(expr, CMember):
        bt = _resolve_expr_ctype_shallow(expr.base, pmap, vmap, gmap, layout)
        owner = bt.name if (bt is not None and bt.kind in ("struct", "union") and bt.name) else None
        if owner is not None:
            return ("field", owner, expr.field)
        return ("anyfield", expr.field)
    return None


def _iter_pts_rhs_exprs(expr: CExpr) -> List[CExpr]:
    if isinstance(expr, CTernary):
        return _iter_pts_rhs_exprs(expr.then_expr) + _iter_pts_rhs_exprs(expr.else_expr)
    if isinstance(expr, CCast) and expr.target_type.kind == "fn_ptr":
        return _iter_pts_rhs_exprs(expr.expr)
    if isinstance(expr, CUnaryOp) and expr.op == "&":
        return _iter_pts_rhs_exprs(expr.operand)
    return [expr]


def _solve_fnptr_points_to(
    unit: CLiftUnit,
    func_order: List[str],
    funcs: Dict[str, CFuncDecl],
    addr_taken_funcs: Set[str],
    layout: FlatLayout,
    gmap: Dict[str, CType],
) -> Tuple[Dict[Tuple[str, ...], int], Set[Tuple[str, ...]], List[str]]:
    """Sparse field-sensitive Andersen points-to over function pointers.

    Uses pure Python arbitrary-precision `int` bitmasks (zero floats) and an
    on-the-fly worklist fixed point. A node's mask is only allowed to narrow
    an indirect call when the node is NOT in `tainted` and its mask is != 0.
    """
    at_list = sorted(addr_taken_funcs)
    fn_bit: Dict[str, int] = {nm: (1 << i) for i, nm in enumerate(at_list)}
    pts: Dict[Tuple[str, ...], int] = {}
    edges: Dict[Tuple[str, ...], Set[Tuple[str, ...]]] = {}
    tainted: Set[Tuple[str, ...]] = set()
    tainted_structs: Set[str] = set()
    anyfield_tainted: Set[str] = set()
    # Indirect call sites deferred for on-the-fly call-edge instantiation:
    # (callee_node, arg_rhs_list, ret_dst_node, fp_ct, n_args)
    ind_sites: List[Tuple[Tuple[str, ...], List[Optional[Tuple[str, ...]]], Optional[Tuple[str, ...]], Optional[CType], int, List[int]]] = []
    # Also remember direct arg bitmasks for each indirect site
    # Each entry in `ind_sites` stores: (callee_node, arg_nodes, ret_dst, fp_ct, n_args, arg_bits)

    def _add_bits(node: Tuple[str, ...], bits: int) -> None:
        if bits:
            pts[node] = pts.get(node, 0) | bits

    def _add_edge(src: Tuple[str, ...], dst: Tuple[str, ...]) -> None:
        if src == dst:
            return
        edges.setdefault(src, set()).add(dst)

    def _taint(node: Optional[Tuple[str, ...]]) -> None:
        if node is None:
            return
        tainted.add(node)
        if node[0] == "field":
            anyfield_tainted.add(node[2])

    def _is_null_ptr_const(ex: CExpr) -> bool:
        while isinstance(ex, CCast) and (ex.target_type.kind == "fn_ptr" or (ex.target_type.kind == "void" and ex.target_type.ptr_depth == 1)):
            ex = ex.expr
        return (isinstance(ex, CIdent) and ex.name == "NULL") or (isinstance(ex, CIntLit) and ex.value == 0)

    def _bind_init_to_type(init: CExpr, ty: Optional[CType], fallback_node: Optional[Tuple[str, ...]]) -> None:
        if isinstance(init, CInitList):
            fields = layout._fields_of(ty) if (ty is not None and ty.kind in ("struct", "union") and not ty.array_dims and ty.ptr_depth == 0) else ()
            elem_ty = replace(ty, array_dims=ty.array_dims[1:]) if (ty is not None and ty.array_dims) else None
            owner = ty.name if (ty is not None and ty.kind in ("struct", "union") and ty.name and not ty.array_dims) else None
            pos = 0
            for idx, item in enumerate(init.items):
                des = init.designators[idx] if idx < len(init.designators) else None
                fty: Optional[CType] = None
                fnode: Optional[Tuple[str, ...]] = None
                if elem_ty is not None and not (des and des.startswith(".")):
                    fty = elem_ty
                    fnode = fallback_node
                elif fields:
                    fld = None
                    if des and des.startswith("."):
                        fn_s = des[1:]
                        for f in fields:
                            if f.name == fn_s:
                                fld = f
                                break
                    elif pos < len(fields):
                        fld = fields[pos]
                        pos += 1
                    if fld is not None:
                        fty = fld.type
                        if fty.kind == "fn_ptr":
                            fnode = ("field", owner, fld.name) if owner else ("anyfield", fld.name)
                _bind_init_to_type(item, fty, fnode)
            return
        if ty is not None and ty.kind == "fn_ptr" and fallback_node is not None:
            for re_i in _iter_pts_rhs_exprs(init):
                if _is_null_ptr_const(re_i):
                    continue
                if isinstance(re_i, CIdent) and re_i.name in fn_bit:
                    _add_bits(fallback_node, fn_bit[re_i.name])
                    continue
                rn = _pts_node_for_expr(re_i, None, {}, {}, gmap, layout)
                if rn is not None:
                    _add_edge(rn, fallback_node)
                else:
                    _taint(fallback_node)
        elif fallback_node is None and isinstance(init, CIdent) and init.name in fn_bit:
            # Untyped init referencing a fn_ptr inside an unknown aggregate: stay safe
            pass

    def _handle_rhs_to_dst(
        rhs: CExpr,
        dst: Tuple[str, ...],
        fn_nm: str,
        pmap: Dict[str, CType],
        vmap: Dict[str, CType],
    ) -> None:
        for re_i in _iter_pts_rhs_exprs(rhs):
            if _is_null_ptr_const(re_i):
                continue
            if isinstance(re_i, CIdent):
                if re_i.name in fn_bit:
                    _add_bits(dst, fn_bit[re_i.name])
                    continue
                rn = _pts_node_for_expr(re_i, fn_nm, pmap, vmap, gmap, layout)
                if rn is not None:
                    _add_edge(rn, dst)
                else:
                    _taint(dst)
                continue
            if isinstance(re_i, CCall):
                if isinstance(re_i.callee, CIdent) and re_i.callee.name in funcs:
                    _add_edge(("ret", re_i.callee.name), dst)
                else:
                    _taint(dst)
                continue
            rn = _pts_node_for_expr(re_i, fn_nm, pmap, vmap, gmap, layout)
            if rn is not None:
                _add_edge(rn, dst)
            else:
                _taint(dst)

    # 1. Global initializers
    for gv in unit.globals:
        if gv.init is not None:
            gnode: Optional[Tuple[str, ...]] = ("glob", gv.name) if gv.type.kind == "fn_ptr" else None
            _bind_init_to_type(gv.init, gv.type, gnode)

    # 2. Function bodies
    for fn_nm in func_order:
        fn = funcs[fn_nm]
        if fn.body is None:
            continue
        pmap = {p.name: p.type for p in fn.params}
        stmts = _walk_stmts(fn.body)
        vmap = {s.name: s.type for s in stmts if isinstance(s, CVarDecl)}
        fn_vars = set(pmap) | set(vmap) | set(gmap)
        fn_ret_is_fp = fn.ret_type.kind == "fn_ptr"
        ret_node = ("ret", fn_nm)

        for st in stmts:
            if isinstance(st, CVarDecl) and st.init is not None:
                if st.type.kind == "fn_ptr":
                    _handle_rhs_to_dst(st.init, ("var", fn_nm, st.name), fn_nm, pmap, vmap)
                elif isinstance(st.init, CInitList):
                    _bind_init_to_type(st.init, st.type, None)
            elif isinstance(st, CReturn) and st.value is not None and fn_ret_is_fp:
                _handle_rhs_to_dst(st.value, ret_node, fn_nm, pmap, vmap)

        for e in _walk_exprs(fn.body):
            # Taking the address of a fn-ptr variable allows indirect mutation -> taint it.
            if isinstance(e, CUnaryOp) and e.op == "&":
                op_t = _resolve_expr_ctype_shallow(e.operand, pmap, vmap, gmap, layout)
                if op_t is not None and op_t.kind == "fn_ptr":
                    _taint(_pts_node_for_expr(e.operand, fn_nm, pmap, vmap, gmap, layout))
            elif isinstance(e, CAssign) and e.op == "=":
                lt = _resolve_expr_ctype_shallow(e.target, pmap, vmap, gmap, layout)
                if lt is not None and lt.kind == "fn_ptr":
                    dst = _pts_node_for_expr(e.target, fn_nm, pmap, vmap, gmap, layout)
                    if dst is not None:
                        _handle_rhs_to_dst(e.value, dst, fn_nm, pmap, vmap)
                elif isinstance(e.value, CIdent) and e.value.name in fn_bit:
                    dst = _pts_node_for_expr(e.target, fn_nm, pmap, vmap, gmap, layout)
                    if dst is not None:
                        _add_bits(dst, fn_bit[e.value.name])
            elif isinstance(e, CCall):
                # Conservative taint when memcpy/memmove copies opaque bytes into a struct
                if isinstance(e.callee, CIdent) and e.callee.name in ("memcpy", "memmove", "__builtin_memcpy", "__builtin_memmove") and len(e.args) >= 1:
                    dt = _resolve_expr_ctype_shallow(e.args[0], pmap, vmap, gmap, layout)
                    if dt is not None and dt.kind in ("struct", "union") and dt.name:
                        tainted_structs.add(dt.name)
                elif isinstance(e.callee, CIdent) and e.callee.name in funcs:
                    cf = funcs[e.callee.name]
                    for ai, aexpr in enumerate(e.args):
                        if ai < len(cf.params) and cf.params[ai].type.kind == "fn_ptr":
                            _handle_rhs_to_dst(aexpr, ("var", cf.name, cf.params[ai].name), fn_nm, pmap, vmap)
                        else:
                            # If a function pointer is passed into a void*/untyped param of a known fn,
                            # we still track direct arg flow if it matches a fn_ptr param in another site.
                            pass
                elif not isinstance(e.callee, CIdent) or e.callee.name in fn_vars:
                    cnode = _pts_node_for_expr(e.callee, fn_nm, pmap, vmap, gmap, layout)
                    fp_ct = _resolve_expr_ctype_shallow(e.callee, pmap, vmap, gmap, layout)
                    if cnode is not None:
                        arg_nodes: List[Optional[Tuple[str, ...]]] = []
                        arg_bits: List[int] = []
                        for aexpr in e.args:
                            an: Optional[Tuple[str, ...]] = None
                            ab = 0
                            for re_i in _iter_pts_rhs_exprs(aexpr):
                                if isinstance(re_i, CIdent) and re_i.name in fn_bit:
                                    ab |= fn_bit[re_i.name]
                                elif isinstance(re_i, CIdent) and re_i.name == "NULL":
                                    pass
                                else:
                                    cand_an = _pts_node_for_expr(re_i, fn_nm, pmap, vmap, gmap, layout)
                                    if cand_an is not None:
                                        an = cand_an
                            arg_nodes.append(an)
                            arg_bits.append(ab)
                        ind_sites.append((cnode, arg_nodes, None, fp_ct, len(e.args), arg_bits))

    # Propagate taint across copy edges and taint fields of memcpy-written structs
    for st_nm in tainted_structs:
        for node in list(pts.keys()) + list(edges.keys()):
            if node[0] == "field" and node[1] == st_nm:
                tainted.add(node)
    for node in list(pts.keys()) + list(edges.keys()):
        if node[0] == "field" and node[2] in anyfield_tainted:
            tainted.add(node)
        elif node[0] == "anyfield":
            # Keep anyfield conservatively tainted if any struct with same field is tainted
            if node[1] in anyfield_tainted:
                tainted.add(node)

    # 3. Iterative worklist propagation (pure int bitmasks)
    changed = True
    iters = 0
    while changed and iters < 64:
        changed = False
        iters += 1
        for src, dsts in list(edges.items()):
            sb = pts.get(src, 0)
            src_t = src in tainted
            for dst in dsts:
                if src_t and dst not in tainted:
                    tainted.add(dst)
                    changed = True
                if sb:
                    old = pts.get(dst, 0)
                    new = old | sb
                    if new != old:
                        pts[dst] = new
                        changed = True
        # On-the-fly instantiation for resolved indirect call arguments
        for cnode, arg_nodes, _ret_dst, fp_ct, n_args, arg_bits in ind_sites:
            if cnode in tainted:
                continue
            cbits = pts.get(cnode, 0)
            rem = cbits
            while rem:
                lsb = rem & -rem
                idx = lsb.bit_length() - 1
                rem ^= lsb
                cnm = at_list[idx]
                cf = funcs[cnm]
                if not _fn_ptr_sig_matches(fp_ct, cf, n_args):
                    continue
                for ai, p_def in enumerate(cf.params):
                    if p_def.type.kind == "fn_ptr" and ai < len(arg_nodes):
                        pnode = ("var", cnm, p_def.name)
                        ab = arg_bits[ai]
                        if ab:
                            old = pts.get(pnode, 0)
                            if (old | ab) != old:
                                pts[pnode] = old | ab
                                changed = True
                        an = arg_nodes[ai]
                        if an is not None:
                            _add_edge(an, pnode)
                            sb = pts.get(an, 0)
                            if an in tainted and pnode not in tainted:
                                tainted.add(pnode)
                                changed = True
                            if sb:
                                old = pts.get(pnode, 0)
                                if (old | sb) != old:
                                    pts[pnode] = old | sb
                                    changed = True

    return pts, tainted, at_list


class FlatLifter:
    """Agnostic C -> Flat Linear-Memory ZC emitter."""

    def _indirect_call_cands(
        self,
        fn_nm: str,
        call_expr: CCall,
        callee_ct: Optional[CType] = None,
        *,
        want_ret_void: Optional[bool] = None,
    ) -> Tuple[List[str], bool]:
        """Single unified indirect-call target resolver shared by call_adj,
        effect/may_longjmp propagation, and `_emit_call` dispatch emission.

        Returns `(candidates_in_func_order, is_unknown_target)`.
        """
        fn = self.funcs.get(fn_nm)
        pmap = {p.name: p.type for p in fn.params} if fn is not None else {}
        vmap = self._fn_vmaps.get(fn_nm, {})
        if callee_ct is None:
            callee_ct = _resolve_expr_ctype_shallow(call_expr.callee, pmap, vmap, self._gmap, self.layout)
        if want_ret_void is None and callee_ct is not None and callee_ct.kind == "fn_ptr" and callee_ct.ret is not None:
            want_ret_void = _canon_sig_kind(callee_ct.ret) == ("void",)

        def _arg_kind(ae: CExpr) -> Optional[Any]:
            if isinstance(ae, CIdent):
                if ae.name == "NULL":
                    return ("ptr", "void", None, 1)
                if ae.name in vmap:
                    return _canon_sig_kind(vmap[ae.name])
                if ae.name in pmap:
                    return _canon_sig_kind(pmap[ae.name])
                if ae.name in self._gmap:
                    return _canon_sig_kind(self._gmap[ae.name])
                return None
            if isinstance(ae, CStrLit):
                return ("ptr", "char", None, 1)
            if isinstance(ae, CUnaryOp) and ae.op == "&":
                ot = _resolve_expr_ctype_shallow(ae.operand, pmap, vmap, self._gmap, self.layout)
                if ot is not None:
                    return _canon_sig_kind(replace(ot, ptr_depth=ot.ptr_depth + 1))
                return ("ptr", "void", None, 1)
            if isinstance(ae, CCast):
                return _canon_sig_kind(ae.target_type)
            if isinstance(ae, CFloatLit):
                return ("f32",) if getattr(ae, "is_float", False) else ("f64",)
            if isinstance(ae, (CIntLit, CCharLit)):
                return ("int",)
            return None

        arg_kinds = None if (callee_ct is not None and callee_ct.kind == "fn_ptr") else [_arg_kind(a) for a in call_expr.args]
        n_args = len(call_expr.args)

        # Narrow via sparse field-sensitive points-to when the callee node is
        # untainted and non-empty (always intersected with signature compatibility).
        cnode = _pts_node_for_expr(call_expr.callee, fn_nm, pmap, vmap, self._gmap, self.layout)
        pts_mask = 0
        use_pts = False
        if cnode is not None and cnode not in self._fnptr_tainted:
            pts_mask = self._fnptr_pts.get(cnode, 0)
            if pts_mask != 0:
                use_pts = True

        if use_pts:
            pts_set: Set[str] = set()
            rem = pts_mask
            while rem:
                lsb = rem & -rem
                pts_set.add(self._fnptr_at_list[lsb.bit_length() - 1])
                rem ^= lsb
            cands = [
                cand for cand in self.func_order
                if cand in pts_set
                and cand != "main"
                and _fn_ptr_sig_matches(callee_ct, self.funcs[cand], n_args, arg_kinds, want_ret_void)
            ]
            if cands:
                return cands, False

        cands = [
            cand for cand in self.func_order
            if cand in self.addr_taken_funcs
            and cand != "main"
            and _fn_ptr_sig_matches(callee_ct, self.funcs[cand], n_args, arg_kinds, want_ret_void)
        ]
        # Only mark Unknown if the callee has no declared fn_ptr signature AND is tainted.
        is_unknown = (callee_ct is None or callee_ct.kind != "fn_ptr") and (cnode is None or cnode in self._fnptr_tainted)
        return cands, is_unknown

    def __init__(
        self,
        unit: CLiftUnit,
        dialect_paths: Optional[Sequence[str]] = None,
        extern_mode: str = "strict",
    ) -> None:
        from zclang.silicon_dialect import load_default_dialects
        if extern_mode not in _VALID_EXTERN_MODES:
            raise ValueError(f"unsupported extern_mode `{extern_mode}` (expected 'strict' or 'abi')")
        self.unit = unit
        self.extern_mode = extern_mode
        self.extern_symbols_bound: List[Dict[str, Any]] = []
        self._extern_bound_keys: Set[Tuple[str, str]] = set()
        self.link_sections_preserved: Dict[str, str] = {}
        self.extern_fn_protos: Dict[str, CFuncDecl] = {}
        self.extern_fn_stubs: Dict[str, Tuple[str, List[Tuple[str, str]], str, bool]] = {}
        self.extern_global_slots: Dict[str, Tuple[int, CType]] = {}
        self.extern_field_slots: Dict[Tuple[str, str], Tuple[int, CType]] = {}
        self._dedup_globals: Tuple[CGlobalVar, ...] = _dedup_globals(unit.globals, filename=unit.filename)
        self._extern_global_names: Set[str] = {
            gv.name for gv in self._dedup_globals if gv.is_extern and gv.init is None
        }
        self.dialect = load_default_dialects(dialect_paths)
        self.silicon_asm_hits: List[Dict[str, object]] = []
        self.dialect_rewrites_used: List[str] = []
        self.dialect_helpers_needed: Set[str] = set()
        self.layout = FlatLayout(unit)
        self.funcs: Dict[str, CFuncDecl] = {}
        self.func_order: List[str] = []
        _proto_secs: Dict[str, str] = {}
        for fn in unit.functions:
            fsec = getattr(fn, "link_section", "") or ""
            if fsec and fn.name not in _proto_secs:
                _proto_secs[fn.name] = fsec
            if fn.body is not None:
                if fn.name not in self.funcs:
                    self.func_order.append(fn.name)
                if not fsec and fn.name in _proto_secs and hasattr(fn, "link_section"):
                    fn = replace(fn, link_section=_proto_secs[fn.name])
                self.funcs[fn.name] = fn
            else:
                if fn.name not in self.extern_fn_protos:
                    self.extern_fn_protos[fn.name] = fn
                elif not (getattr(self.extern_fn_protos[fn.name], "link_section", "") or "") and fsec and hasattr(fn, "link_section"):
                    self.extern_fn_protos[fn.name] = fn
        for _fn_nm in list(self.funcs.keys()):
            if _fn_nm in self.extern_fn_protos:
                del self.extern_fn_protos[_fn_nm]
            if not (getattr(self.funcs[_fn_nm], "link_section", "") or "") and _fn_nm in _proto_secs and hasattr(self.funcs[_fn_nm], "link_section"):
                self.funcs[_fn_nm] = replace(self.funcs[_fn_nm], link_section=_proto_secs[_fn_nm])
        self.fn_tags: Dict[str, int] = {name: i + 1 for i, name in enumerate(self.func_order)}
        for bname, btag in _BUILTIN_ALLOC_TAGS:
            if bname not in self.fn_tags:
                self.fn_tags[bname] = btag
        _builtin_names = {bn for bn, _ in _BUILTIN_ALLOC_TAGS}
        self.addr_taken_funcs: Set[str] = set()
        self.addr_taken_builtins: Set[str] = set()
        for fn in unit.functions:
            if fn.body is None:
                continue
            exprs = _walk_exprs(fn.body)
            direct_callees = {id(e.callee) for e in exprs if isinstance(e, CCall) and isinstance(e.callee, CIdent)}
            for e in exprs:
                if isinstance(e, CIdent) and id(e) not in direct_callees:
                    if e.name in self.funcs:
                        self.addr_taken_funcs.add(e.name)
                    elif e.name in _builtin_names:
                        self.addr_taken_builtins.add(e.name)
        for gv in unit.globals:
            if gv.init is not None:
                for e in _walk_exprs(CExprStmt(gv.init)):
                    if isinstance(e, CIdent):
                        if e.name in self.funcs:
                            self.addr_taken_funcs.add(e.name)
                        elif e.name in _builtin_names:
                            self.addr_taken_builtins.add(e.name)
        # Precompute type maps and sparse field-sensitive function-pointer points-to
        self._gmap: Dict[str, CType] = {gv.name: gv.type for gv in self._dedup_globals}
        self._fn_vmaps: Dict[str, Dict[str, CType]] = {}
        for fn_nm in self.func_order:
            fn = self.funcs[fn_nm]
            if fn.body is not None:
                self._fn_vmaps[fn_nm] = {s.name: s.type for s in _walk_stmts(fn.body) if isinstance(s, CVarDecl)}
        self._fnptr_pts, self._fnptr_tainted, self._fnptr_at_list = _solve_fnptr_points_to(
            unit, self.func_order, self.funcs, self.addr_taken_funcs, self.layout, self._gmap
        )
        # Build unified call graph & indirect candidate map (shared across SCC, effects, and emit)
        global_var_names = set(self._gmap)
        call_adj: Dict[str, Set[str]] = {fn_nm: set() for fn_nm in self.func_order}
        self._call_indirect_cands: Dict[str, List[Set[str]]] = {fn_nm: [] for fn_nm in self.func_order}
        self.fn_effects: Dict[str, int] = {fn_nm: EFF_NO_UNWIND for fn_nm in self.func_order}
        self.uses_setjmp: bool = False
        self.setjmp_callers: Set[str] = set()
        for fn_nm in self.func_order:
            fn = self.funcs[fn_nm]
            if fn.body is None:
                continue
            fn_var_names = (
                global_var_names
                | {p.name for p in fn.params}
                | set(self._fn_vmaps.get(fn_nm, ()))
            )
            for e in _walk_exprs(fn.body):
                if isinstance(e, CCall):
                    if isinstance(e.callee, CIdent) and e.callee.name in self.funcs:
                        call_adj[fn_nm].add(e.callee.name)
                    elif isinstance(e.callee, CIdent) and e.callee.name in ("longjmp", "_longjmp"):
                        self.fn_effects[fn_nm] |= EFF_MAY_UNWIND
                        self.uses_setjmp = True
                    elif isinstance(e.callee, CIdent) and e.callee.name in ("setjmp", "_setjmp"):
                        self.setjmp_callers.add(fn_nm)
                        self.uses_setjmp = True
                    elif isinstance(e.callee, CIdent) and e.callee.name in _TRAP_CALLEE_NAMES:
                        self.fn_effects[fn_nm] |= EFF_MAY_TRAP
                    elif not isinstance(e.callee, CIdent) or e.callee.name in fn_var_names:
                        cands_list, is_unk = self._indirect_call_cands(fn_nm, e)
                        if cands_list:
                            cset = set(cands_list)
                            call_adj[fn_nm].update(cset)
                            self._call_indirect_cands[fn_nm].append(cset)
                        if is_unk:
                            self.fn_effects[fn_nm] |= EFF_UNKNOWN
        # Prune unreachable `static` functions (e.g. unused `static inline` helpers from headers like zig.h)
        if "main" in self.funcs:
            _reach_work: List[str] = ["main"] + [
                fn_nm
                for fn_nm in self.func_order
                if fn_nm != "main" and (fn_nm in self.addr_taken_funcs or not self.funcs[fn_nm].is_static)
            ]
            _reachable: Set[str] = set()
            while _reach_work:
                _cur_fn = _reach_work.pop()
                if _cur_fn in _reachable or _cur_fn not in self.funcs:
                    continue
                _reachable.add(_cur_fn)
                for _callee_fn in call_adj.get(_cur_fn, ()):
                    if _callee_fn not in _reachable:
                        _reach_work.append(_callee_fn)
            if len(_reachable) < len(self.func_order):
                self.func_order = [fn_nm for fn_nm in self.func_order if fn_nm in _reachable]
                self.funcs = {k: v for k, v in self.funcs.items() if k in _reachable}
                call_adj = {
                    k: (v & _reachable)
                    for k, v in call_adj.items()
                    if k in _reachable
                }
        # Merge mutually-recursive SCCs of size >= 2 into single self-recursive dispatchers for AARA E5001
        self.fn_to_scc: Dict[str, Tuple[str, int, List[str], str]] = {}
        self.scc_groups: List[Tuple[str, List[str], List[str], str]] = []
        self.scc_has_va: Set[str] = set()
        self.self_rec_funcs: Set[str] = set()
        scc_idx = 0
        for comp in _compute_sccs(self.func_order, call_adj):
            is_self_rec = len(comp) == 1 and comp[0] in call_adj.get(comp[0], ())
            if len(comp) >= 2 or (is_self_rec and comp[0] in self.addr_taken_funcs):
                members = sorted(comp)
                scc_fn = f"_zc_scc_{scc_idx}"
                scc_idx += 1
                max_arity = max(len(self.funcs[m].params) for m in members)
                slot_types: List[str] = []
                for k in range(max_arity):
                    pts_t = {self.layout.scalar_zc_type(self.funcs[m].params[k].type) for m in members if len(self.funcs[m].params) > k}
                    slot_types.append(next(iter(pts_t)) if len(pts_t) == 1 else "u64")
                nv_rets = {self.layout.scalar_zc_type(self.funcs[m].ret_type) for m in members if self.layout.scalar_zc_type(self.funcs[m].ret_type) != "void"}
                scc_ret = next(iter(nv_rets)) if len(nv_rets) == 1 else ("void" if not nv_rets else "u64")
                if any(self.funcs[m].is_variadic for m in members):
                    self.scc_has_va.add(scc_fn)
                self.scc_groups.append((scc_fn, members, slot_types, scc_ret))
                for tid, m in enumerate(members):
                    self.fn_to_scc[m] = (scc_fn, tid, slot_types, scc_ret)
            elif is_self_rec:
                self.self_rec_funcs.add(comp[0])

        # Fixed-point propagation of the 4-state effect lattice over unified call_adj
        _changed_eff = True
        while _changed_eff:
            _changed_eff = False
            for fn_nm in self.func_order:
                old_eff = self.fn_effects[fn_nm]
                new_eff = old_eff
                for cal in call_adj.get(fn_nm, ()):
                    new_eff |= self.fn_effects.get(cal, 0)
                if new_eff != old_eff:
                    self.fn_effects[fn_nm] = new_eff
                    _changed_eff = True
        self.may_longjmp: Set[str] = {
            fn_nm for fn_nm, eff in self.fn_effects.items() if eff & (EFF_MAY_UNWIND | EFF_UNKNOWN)
        }

        self.inline_mmu_wire_helpers: Dict[str, Tuple[str, ...]] = {}
        for fn_nm in self.func_order:
            if fn_nm in self.self_rec_funcs or fn_nm in self.fn_to_scc or fn_nm in self.addr_taken_funcs:
                continue
            wkind = _classify_wire_u32_helper(self.funcs[fn_nm], self.layout)
            if wkind is not None:
                self.inline_mmu_wire_helpers[fn_nm] = wkind
        self.pure_struct_ctors: Dict[str, Optional[Dict[int, Tuple[str, Any, CType]]]] = {}
        self._ro_param_cache: Dict[Tuple[str, int], bool] = {}

        self.rec_base_cases: Dict[str, Tuple[int, str, str, Optional[str]]] = {}
        for fn_nm in self.self_rec_funcs:
            if fn_nm in self.fn_to_scc or fn_nm in self.may_longjmp or fn_nm in self.setjmp_callers or self.funcs[fn_nm].is_variadic:
                continue
            rfn = self.funcs[fn_nm]
            if rfn.body is None or not rfn.body.stmts:
                continue
            rty = rfn.ret_type
            if rty.kind in ("struct", "union") and rty.ptr_depth == 0 and not rty.array_dims:
                continue
            ret_zc = self.layout.scalar_zc_type(rty)
            s0 = rfn.body.stmts[0]
            if not isinstance(s0, CIf) or s0.else_branch is not None:
                continue
            cond = s0.cond
            if not isinstance(cond, CBinOp) or cond.op != "==":
                continue

            def _is_zero_or_null(e: CExpr) -> bool:
                u = e
                while isinstance(u, CCast):
                    u = u.expr
                return (isinstance(u, CIdent) and u.name == "NULL") or (self.layout.eval_const(u) == 0)

            pname: Optional[str] = None
            if isinstance(cond.left, CIdent) and _is_zero_or_null(cond.right):
                pname = cond.left.name
            elif isinstance(cond.right, CIdent) and _is_zero_or_null(cond.left):
                pname = cond.right.name
            if pname is None:
                continue
            pidx = next((i for i, p in enumerate(rfn.params) if p.name == pname), -1)
            if pidx < 0:
                continue
            p_ty = self.layout.scalar_zc_type(rfn.params[pidx].type)
            if p_ty not in ("u32", "u64", "i32", "i64"):
                continue
            tb = s0.then_branch
            if isinstance(tb, CBlock):
                if len(tb.stmts) != 1:
                    continue
                tb = tb.stmts[0]
            if not isinstance(tb, CReturn):
                continue
            if ret_zc == "void":
                if tb.value is not None:
                    continue
                self.rec_base_cases[fn_nm] = (pidx, p_ty, f"0{p_ty}", None)
            elif ret_zc in ("u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64") and tb.value is not None:
                rv = self.layout.eval_const(tb.value)
                if rv is None:
                    continue
                if ret_zc.startswith("u") and rv < 0:
                    continue
                self.rec_base_cases[fn_nm] = (pidx, p_ty, f"0{p_ty}", f"{rv}{ret_zc}")

        # Step 4A: Detect immutable `static const` struct globals holding fn-ptr vtables
        mutated_globals: Set[str] = set()
        for fn_nm in self.func_order:
            fn = self.funcs[fn_nm]
            if fn.body is None:
                continue
            shadowed = {p.name for p in fn.params} | _collect_decl_names_in_stmts(fn.body.stmts)
            for m in _collect_local_mutated_vars(fn.body):
                if m not in shadowed:
                    mutated_globals.add(m)
            for nm, parent, role in _collect_ident_uses_with_parent(fn.body):
                if nm in shadowed:
                    continue
                if role == "unary:&" and isinstance(parent, CUnaryOp) and isinstance(parent.operand, CIdent):
                    # Check if address of global struct is stored/passed mutably (we allow const vtable ptr args)
                    pass
        self.const_vtable_globals: Dict[str, Dict[str, Optional[str]]] = {}
        for gv in unit.globals:
            if (
                (gv.is_const or gv.type.is_const)
                and gv.type.kind == "struct"
                and gv.type.ptr_depth == 0
                and not gv.type.array_dims
                and isinstance(gv.init, CInitList)
                and gv.name not in mutated_globals
            ):
                fld_map: Dict[str, Optional[str]] = {}
                for fname, item in self.layout.resolve_struct_init_items(gv.type, gv.init):
                    fi = self.layout.field_info(gv.type, fname)
                    fty = fi[1] if fi is not None else None
                    unwrapped = item
                    while isinstance(unwrapped, CCast):
                        unwrapped = unwrapped.expr
                    if isinstance(unwrapped, CUnaryOp) and unwrapped.op == "&" and isinstance(unwrapped.operand, CIdent):
                        unwrapped = unwrapped.operand
                    if isinstance(unwrapped, CIdent) and unwrapped.name in self.funcs and unwrapped.name != "main":
                        fld_map[fname] = unwrapped.name
                    elif fty is not None and fty.kind == "fn_ptr":
                        cv = self.layout.eval_const(item)
                        if cv == 0 or (isinstance(item, CIdent) and item.name == "NULL"):
                            fld_map[fname] = None
                if fld_map:
                    self.const_vtable_globals[gv.name] = fld_map

        # Step 4B: Non-escaped immutable 1D global scalar arrays -> native ZC `.rodata` const arrays
        self.ro_const_arrays: Dict[str, Tuple[str, int, str, CType]] = {}
        self.ro_const_decls: List[str] = []
        self.ro_const_u32_256: Dict[str, Tuple[int, ...]] = {}
        self._gf2_slice4_cache: Dict[str, Optional[Tuple[str, str, str, str]]] = {}
        _ro_scalar_bits = {
            "u8": (8, False),
            "i8": (8, True),
            "u16": (16, False),
            "i16": (16, True),
            "u32": (32, False),
            "i32": (32, True),
            "u64": (64, False),
            "i64": (64, True),
        }
        all_fn_locals: Set[str] = set()
        for fn_nm in self.func_order:
            fn = self.funcs[fn_nm]
            all_fn_locals |= {p.name for p in fn.params}
            if fn.body is not None:
                all_fn_locals |= _collect_decl_names_in_stmts(fn.body.stmts)
        for gv in unit.globals:
            if not (
                (gv.is_const or gv.type.is_const)
                and gv.type.ptr_depth == 0
                and len(gv.type.array_dims) == 1
                and isinstance(gv.init, CInitList)
            ):
                continue
            if gv.name in all_fn_locals:
                continue
            elem_ty = replace(gv.type, array_dims=())
            if elem_ty.ptr_depth != 0 or elem_ty.array_dims:
                continue
            elem_zc = self.layout.scalar_zc_type(elem_ty)
            if elem_zc not in _ro_scalar_bits:
                continue
            dim0 = gv.type.array_dims[0]
            arr_len = dim0 if (dim0 is not None and dim0 > 0) else len(gv.init.items)
            if arr_len < 1 or arr_len > 4096 or len(gv.init.items) > arr_len:
                continue
            # Check no positional designators (only pure positional or empty)
            if any(d for d in gv.init.designators):
                continue
            raw_vals: List[Optional[int]] = [self.layout.eval_const(it) for it in gv.init.items]
            if any(v is None for v in raw_vals):
                continue
            # Verify sound non-escape across all functions and global initializers
            escaped = False
            for fn_nm in self.func_order:
                fn = self.funcs[fn_nm]
                if fn.body is None:
                    continue
                for nm, parent, role in _collect_ident_uses_with_parent(fn.body):
                    if nm != gv.name:
                        continue
                    if role == "sizeof":
                        continue
                    if role == "index_base" and isinstance(parent, CIndex):
                        continue
                    escaped = True
                    break
                if escaped:
                    break
            if not escaped:
                for other_gv in unit.globals:
                    if other_gv.init is not None:
                        for nm, _p, role in _collect_ident_uses_with_parent(CExprStmt(other_gv.init)):
                            if nm == gv.name and role != "sizeof":
                                escaped = True
                                break
                    if escaped:
                        break
            if not escaped:
                # Also verify no `g[idx]` appears as an lvalue target or address-of operand
                for fn_nm in self.func_order:
                    fn = self.funcs[fn_nm]
                    if fn.body is None:
                        continue
                    for e in _walk_exprs(fn.body):
                        if isinstance(e, CAssign) and isinstance(e.target, CIndex) and isinstance(e.target.base, CIdent) and e.target.base.name == gv.name:
                            escaped = True
                            break
                        if isinstance(e, CUnaryOp) and e.op in ("&", "++", "--", "post++", "post--") and isinstance(e.operand, CIndex) and isinstance(e.operand.base, CIdent) and e.operand.base.name == gv.name:
                            escaped = True
                            break
                    if escaped:
                        break
            if escaped:
                continue
            bits, is_signed = _ro_scalar_bits[elem_zc]
            mask = (1 << bits) - 1
            min_s = -(1 << (bits - 1))
            max_s = (1 << (bits - 1)) - 1
            lits: List[str] = []
            ok_vals = True
            for rv in raw_vals:
                assert rv is not None
                if is_signed:
                    if rv < min_s or rv > max_s:
                        # Two's complement wrap only if outside? Conservatively skip promotion
                        ok_vals = False
                        break
                    lits.append(f"{rv}{elem_zc}")
                else:
                    lits.append(f"{rv & mask}{elem_zc}")
            if not ok_vals:
                continue
            while len(lits) < arr_len:
                lits.append(f"0{elem_zc}")
            ro_name = f"_ro_{_safe_id(gv.name)}"
            self.ro_const_arrays[gv.name] = (ro_name, arr_len, elem_zc, replace(gv.type, array_dims=(arr_len,)))
            self.ro_const_decls.append(f"const {ro_name}: {elem_zc}[{arr_len}] := [{', '.join(lits)}]")
            if elem_zc == "u32" and arr_len == 256:
                self.ro_const_u32_256[gv.name] = tuple((rv & 0xFFFFFFFF) for rv in raw_vals) + (0,) * (256 - len(raw_vals))

        # Step 4G: Non-escaping scalar by-ref `&T` promotion
        self.ref_scalar_params: Set[Tuple[str, int]] = set()
        self.promoted_ref_locals: Set[Tuple[str, str]] = set()
        self._compute_ref_scalar_promotions()

        # Step 4H: Non-escaping 1D fixed scalar array promotion (`T[N]` + `&T[N]`) + index `requires(...)`
        self.native_array_locals: Dict[Tuple[str, str], Tuple[str, int]] = {}
        self.native_array_params: Dict[Tuple[str, int], Tuple[str, int]] = {}
        self.native_array_index_reqs: Dict[str, List[Tuple[str, str, int]]] = {}
        self._compute_native_array_promotions()

        # Step 4I: Proved bounded self-recursion (eliminates `_zc_fuel` for depth-guarded recursion)
        self.bounded_rec_params: Dict[str, Tuple[int, str, int, CStmt, bool]] = {}
        self._compute_bounded_rec_params()

        self.str_pool: Dict[str, int] = {}
        self.static_cursor: int = 65536
        self.globals: Dict[str, Tuple[int, CType]] = {}
        self.global_inits: List[str] = []
        self._fresh_id: int = 0
        self._fnptr_spec_cache: Dict[Tuple[str, Tuple[Tuple[int, str], ...]], str] = {}
        self._fnptr_spec_queue: List[Tuple[str, Tuple[Tuple[int, str], ...], str]] = []
        self._fnptr_param_cache: Dict[str, Set[int]] = {}
        self._vtable_param_cache: Dict[str, Set[int]] = {}
        self._errno_addr: Optional[int] = None
        self._ctype_loc_addr: Optional[int] = None
        self._lconv_addr: Optional[int] = None
        self._tm_addr: Optional[int] = None
        self._file_tab_addr: Optional[int] = None

    def _compute_ref_scalar_promotions(self) -> None:
        _ok_scalars = {"u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "f32", "f64"}
        cand_params: Dict[Tuple[str, int], str] = {}  # (fname, idx) -> elem_zc_ty
        cand_param_uses: Dict[Tuple[str, int], List[Tuple[Optional[object], str]]] = {}
        cand_deref_ids: Dict[str, Set[int]] = {}
        fn_uses_map: Dict[str, List[Tuple[str, Optional[object], str]]] = {}
        fn_param_idx: Dict[str, Dict[str, int]] = {}
        for fn_nm in self.func_order:
            fn = self.funcs[fn_nm]
            if fn.body is None:
                continue
            uses = _collect_ident_uses_with_parent(fn.body)
            fn_uses_map[fn_nm] = uses
            fn_param_idx[fn_nm] = {p.name: i for i, p in enumerate(fn.params)}
            if fn_nm == "main" or fn_nm in self.addr_taken_funcs or fn_nm in self.fn_to_scc:
                continue
            deref_ids: Set[int] = set()
            for e in _walk_exprs(fn.body):
                if isinstance(e, CUnaryOp) and e.op == "&" and isinstance(e.operand, CUnaryOp) and e.operand.op == "*":
                    deref_ids.add(id(e.operand))
            cand_deref_ids[fn_nm] = deref_ids
            for idx, p in enumerate(fn.params):
                if p.type.ptr_depth != 1 or p.type.array_dims:
                    continue
                pt_ty = p.type.pointee()
                if pt_ty.ptr_depth != 0 or pt_ty.array_dims or pt_ty.kind in ("struct", "union", "void"):
                    continue
                elem_zc = self.layout.scalar_zc_type(pt_ty)
                if elem_zc not in _ok_scalars:
                    continue
                p_uses = [(parent, role) for nm, parent, role in uses if nm == p.name]
                if not p_uses:
                    continue
                ok = True
                for parent, role in p_uses:
                    if role == "unary:*" and isinstance(parent, CUnaryOp) and id(parent) not in deref_ids:
                        continue
                    if (
                        role.startswith("arg:")
                        and isinstance(parent, CCall)
                        and isinstance(parent.callee, CIdent)
                    ):
                        continue
                    ok = False
                    break
                if ok:
                    cand_params[(fn_nm, idx)] = elem_zc
                    cand_param_uses[(fn_nm, idx)] = p_uses
        if not cand_params:
            return
        # Gather local scalar decl types per caller
        global_names: Set[str] = {gv.name for gv in self.unit.globals}
        fn_local_types: Dict[str, Dict[str, str]] = {}
        for fn_nm in self.func_order:
            fn = self.funcs[fn_nm]
            if fn.body is None:
                continue
            lmap: Dict[str, str] = {}
            param_names: Set[str] = {p.name for p in fn.params}
            dup_names: Set[str] = set()
            for st in _walk_stmts(fn.body):
                if isinstance(st, CVarDecl):
                    if st.name in param_names or st.name in global_names:
                        dup_names.add(st.name)
                        continue
                    is_ok_scalar = (
                        not getattr(st, "is_static", False)
                        and st.type.ptr_depth == 0
                        and not st.type.array_dims
                        and st.type.kind not in ("struct", "union", "void")
                    )
                    if is_ok_scalar:
                        zt = self.layout.scalar_zc_type(st.type)
                        if zt in _ok_scalars:
                            if st.name in lmap and lmap[st.name] != zt:
                                dup_names.add(st.name)
                            else:
                                lmap[st.name] = zt
                        else:
                            dup_names.add(st.name)
                    else:
                        dup_names.add(st.name)
            for dn in dup_names:
                lmap.pop(dn, None)
            fn_local_types[fn_nm] = lmap
        # Iterate to fixed point: verify forwarding targets and all call sites
        changed = True
        while changed and cand_params:
            changed = False
            call_counts: Dict[Tuple[str, int], int] = {k: 0 for k in cand_params}
            bad_params: Set[Tuple[str, int]] = set()
            caller_local_refs: Dict[Tuple[str, str], List[Tuple[str, int]]] = {}
            # Check forwarding uses of each candidate parameter
            for key, p_uses in list(cand_param_uses.items()):
                if key not in cand_params:
                    continue
                for parent, role in p_uses:
                    if role.startswith("arg:") and isinstance(parent, CCall) and isinstance(parent.callee, CIdent):
                        ai = int(role.split(":", 1)[1])
                        tkey = (parent.callee.name, ai)
                        if tkey not in cand_params or cand_params[tkey] != cand_params[key]:
                            bad_params.add(key)
                            break
            for caller_nm in self.func_order:
                cfn = self.funcs[caller_nm]
                if cfn.body is None:
                    continue
                lmap = fn_local_types[caller_nm]
                pmap = fn_param_idx[caller_nm]
                ok_addr_exprs: Dict[int, Tuple[str, int, str]] = {}
                for e in _walk_exprs(cfn.body):
                    if isinstance(e, CCall) and isinstance(e.callee, CIdent):
                        seen_in_call: Set[str] = set()
                        for ai, arg in enumerate(e.args):
                            key = (e.callee.name, ai)
                            if key not in cand_params:
                                continue
                            call_counts[key] += 1
                            if isinstance(arg, CUnaryOp) and arg.op == "&" and isinstance(arg.operand, CIdent):
                                vnm = arg.operand.name
                                if vnm in lmap and lmap[vnm] == cand_params[key] and vnm not in seen_in_call:
                                    seen_in_call.add(vnm)
                                    ok_addr_exprs[id(arg)] = (e.callee.name, ai, vnm)
                                    caller_local_refs.setdefault((caller_nm, vnm), []).append(key)
                                else:
                                    bad_params.add(key)
                            elif isinstance(arg, CIdent) and arg.name in pmap:
                                src_key = (caller_nm, pmap[arg.name])
                                if src_key in cand_params and cand_params[src_key] == cand_params[key] and arg.name not in seen_in_call:
                                    seen_in_call.add(arg.name)
                                else:
                                    bad_params.add(key)
                            else:
                                bad_params.add(key)
                # Ensure no promoted local has `&vnm` outside `ok_addr_exprs`
                for nm, parent, role in fn_uses_map[caller_nm]:
                    ck = (caller_nm, nm)
                    if ck in caller_local_refs and role == "unary:&":
                        if not (isinstance(parent, CUnaryOp) and id(parent) in ok_addr_exprs):
                            for pk in caller_local_refs[ck]:
                                bad_params.add(pk)
            for k, cnt in call_counts.items():
                if cnt == 0:
                    bad_params.add(k)
            if bad_params:
                for bk in bad_params:
                    cand_params.pop(bk, None)
                changed = True
        self.ref_scalar_params = set(cand_params.keys())
        for caller_nm in self.func_order:
            cfn = self.funcs[caller_nm]
            if cfn.body is None:
                continue
            for e in _walk_exprs(cfn.body):
                if isinstance(e, CCall) and isinstance(e.callee, CIdent):
                    for ai, arg in enumerate(e.args):
                        if (e.callee.name, ai) in self.ref_scalar_params and isinstance(arg, CUnaryOp) and arg.op == "&" and isinstance(arg.operand, CIdent):
                            self.promoted_ref_locals.add((caller_nm, arg.operand.name))

    def _compute_native_array_promotions(self) -> None:
        _ok_scalars = {"u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "f32", "f64"}
        global_names: Set[str] = {gv.name for gv in self.unit.globals}
        cand_locals: Dict[Tuple[str, str], Tuple[str, int]] = {}  # (fname, vname) -> (elem_zc, N)
        cand_params: Dict[Tuple[str, int], str] = {}  # (fname, p_idx) -> elem_zc
        cand_param_uses: Dict[Tuple[str, int], List[Tuple[Optional[object], str]]] = {}
        fn_uses_map: Dict[str, List[Tuple[str, Optional[object], str]]] = {}
        fn_param_idx: Dict[str, Dict[str, int]] = {}

        for fn_nm in self.func_order:
            fn = self.funcs[fn_nm]
            if fn.body is None:
                continue
            uses = _collect_ident_uses_with_parent(fn.body)
            fn_uses_map[fn_nm] = uses
            fn_param_idx[fn_nm] = {p.name: i for i, p in enumerate(fn.params)}

            all_stmts = _walk_stmts(fn.body)
            has_goto = any(isinstance(s, (CGoto, CGotoExpr)) for s in all_stmts)
            uses_goto_sm = has_goto and _find_tail_cleanup_goto(fn.body) is None

            addr_of_index_ids: Set[int] = set()
            mutated_names: Set[str] = set()
            for e in _walk_exprs(fn.body):
                if isinstance(e, CUnaryOp) and e.op == "&" and isinstance(e.operand, CIndex):
                    addr_of_index_ids.add(id(e.operand))
                elif isinstance(e, CAssign) and isinstance(e.target, CIdent):
                    mutated_names.add(e.target.name)
                elif isinstance(e, CUnaryOp) and e.op in ("++", "--", "post++", "post--") and isinstance(e.operand, CIdent):
                    mutated_names.add(e.operand.name)

            # Candidate local 1D fixed scalar arrays (skip goto-SM bodies where decls hoist)
            if not uses_goto_sm:
                param_names: Set[str] = {p.name for p in fn.params}
                decl_counts: Dict[str, int] = {}
                decl_nodes: Dict[str, CVarDecl] = {}
                for st in all_stmts:
                    if isinstance(st, CVarDecl):
                        decl_counts[st.name] = decl_counts.get(st.name, 0) + 1
                        decl_nodes[st.name] = st
                size_cap = 4096 if (fn_nm in self.self_rec_funcs or fn_nm in self.fn_to_scc) else 16384
                for vname, cnt in decl_counts.items():
                    if cnt != 1 or vname in param_names or vname in global_names:
                        continue
                    st = decl_nodes[vname]
                    if getattr(st, "is_static", False):
                        continue
                    if st.type.ptr_depth != 0 or len(st.type.array_dims) != 1:
                        continue
                    dim0 = st.type.array_dims[0]
                    if dim0 is None or dim0 == 0:
                        if isinstance(st.init, CInitList):
                            dim0 = len(st.init.items)
                        else:
                            continue
                    if dim0 < 1 or dim0 > 4096:
                        continue
                    elem_ty = replace(st.type, array_dims=())
                    if elem_ty.ptr_depth != 0 or elem_ty.array_dims or elem_ty.kind in ("struct", "union", "void", "bool"):
                        continue
                    elem_zc = self.layout.scalar_zc_type(elem_ty)
                    if elem_zc not in _ok_scalars:
                        continue
                    elem_sz = max(1, self.layout.sizeof_type(elem_ty))
                    if dim0 * elem_sz > size_cap:
                        continue
                    if st.init is not None:
                        if not isinstance(st.init, CInitList):
                            continue
                        if any(d for d in st.init.designators):
                            continue
                        if len(st.init.items) > dim0 or len(st.init.items) > 64:
                            continue
                        if any(isinstance(it, (CInitList, CStrLit)) for it in st.init.items):
                            continue
                    v_uses = [(parent, role) for nm, parent, role in uses if nm == vname]
                    ok_local = True
                    for parent, role in v_uses:
                        if role == "index_base" and isinstance(parent, CIndex) and id(parent) not in addr_of_index_ids:
                            continue
                        if role == "sizeof":
                            continue
                        if role.startswith("arg:") and isinstance(parent, CCall) and isinstance(parent.callee, CIdent):
                            continue
                        ok_local = False
                        break
                    if ok_local:
                        cand_locals[(fn_nm, vname)] = (elem_zc, dim0)

            # Candidate `&T[N]` parameters (non-main, non-addr-taken, non-SCC, non-self-rec)
            if fn_nm == "main" or fn_nm in self.addr_taken_funcs or fn_nm in self.fn_to_scc or fn_nm in self.self_rec_funcs:
                continue
            for p_idx, p in enumerate(fn.params):
                if (fn_nm, p_idx) in self.ref_scalar_params:
                    continue
                if p.name in mutated_names:
                    continue
                if p.type.ptr_depth == 1 and not p.type.array_dims:
                    pt_ty = p.type.pointee()
                elif p.type.ptr_depth == 0 and len(p.type.array_dims) == 1:
                    pt_ty = replace(p.type, array_dims=())
                else:
                    continue
                if pt_ty.ptr_depth != 0 or pt_ty.array_dims or pt_ty.kind in ("struct", "union", "void", "bool"):
                    continue
                elem_zc = self.layout.scalar_zc_type(pt_ty)
                if elem_zc not in _ok_scalars:
                    continue
                p_uses = [(parent, role) for nm, parent, role in uses if nm == p.name]
                if not p_uses:
                    continue
                ok_param = True
                for parent, role in p_uses:
                    if role == "index_base" and isinstance(parent, CIndex) and id(parent) not in addr_of_index_ids:
                        continue
                    if role.startswith("arg:") and isinstance(parent, CCall) and isinstance(parent.callee, CIdent):
                        continue
                    ok_param = False
                    break
                if ok_param:
                    cand_params[(fn_nm, p_idx)] = elem_zc
                    cand_param_uses[(fn_nm, p_idx)] = p_uses

        if not cand_locals and not cand_params:
            return

        param_len: Dict[Tuple[str, int], Optional[int]] = {k: None for k in cand_params}
        changed = True
        while changed:
            changed = False
            call_counts: Dict[Tuple[str, int], int] = {k: 0 for k in cand_params}
            bad_params: Set[Tuple[str, int]] = set()
            len_changed = False

            for caller_nm in self.func_order:
                cfn = self.funcs[caller_nm]
                if cfn.body is None:
                    continue
                pmap = fn_param_idx[caller_nm]
                for e in _walk_exprs(cfn.body):
                    if isinstance(e, CCall) and isinstance(e.callee, CIdent):
                        seen_roots: Set[str] = set()
                        for ai, arg in enumerate(e.args):
                            key = (e.callee.name, ai)
                            if key not in cand_params:
                                continue
                            call_counts[key] += 1
                            if isinstance(arg, CIdent) and (caller_nm, arg.name) in cand_locals:
                                loc_elem, loc_n = cand_locals[(caller_nm, arg.name)]
                                if loc_elem != cand_params[key] or arg.name in seen_roots:
                                    bad_params.add(key)
                                    continue
                                seen_roots.add(arg.name)
                                cur_n = param_len[key]
                                if cur_n is None:
                                    param_len[key] = loc_n
                                    len_changed = True
                                elif cur_n != loc_n:
                                    bad_params.add(key)
                            elif isinstance(arg, CIdent) and arg.name in pmap:
                                src_key = (caller_nm, pmap[arg.name])
                                if src_key not in cand_params or cand_params[src_key] != cand_params[key] or arg.name in seen_roots:
                                    bad_params.add(key)
                                    continue
                                seen_roots.add(arg.name)
                                src_n = param_len[src_key]
                                cur_n = param_len[key]
                                if src_n is not None and cur_n is not None and src_n != cur_n:
                                    bad_params.add(key)
                                elif cur_n is None and src_n is not None:
                                    param_len[key] = src_n
                                    len_changed = True
                            else:
                                bad_params.add(key)

            for key, p_uses in list(cand_param_uses.items()):
                if key not in cand_params:
                    continue
                for parent, role in p_uses:
                    if role.startswith("arg:") and isinstance(parent, CCall) and isinstance(parent.callee, CIdent):
                        ai = int(role.split(":", 1)[1])
                        tkey = (parent.callee.name, ai)
                        if tkey not in cand_params or cand_params[tkey] != cand_params[key]:
                            bad_params.add(key)
                            break
                        if param_len[key] is not None and param_len[tkey] is not None and param_len[key] != param_len[tkey]:
                            bad_params.add(key)
                            break

            if bad_params:
                for bk in bad_params:
                    cand_params.pop(bk, None)
                    param_len.pop(bk, None)
                changed = True
            elif len_changed:
                changed = True
            else:
                stale = [k for k in cand_params if call_counts[k] == 0 or param_len[k] is None]
                if stale:
                    for sk in stale:
                        cand_params.pop(sk, None)
                        param_len.pop(sk, None)
                    changed = True

            bad_locals: List[Tuple[str, str]] = []
            for lkey, (loc_elem, loc_n) in list(cand_locals.items()):
                caller_nm, vnm = lkey
                for nm, parent, role in fn_uses_map[caller_nm]:
                    if nm != vnm:
                        continue
                    if role.startswith("arg:") and isinstance(parent, CCall) and isinstance(parent.callee, CIdent):
                        ai = int(role.split(":", 1)[1])
                        tkey = (parent.callee.name, ai)
                        if tkey not in cand_params or cand_params[tkey] != loc_elem:
                            bad_locals.append(lkey)
                            break
                        tn = param_len[tkey]
                        if tn is not None and tn != loc_n:
                            bad_locals.append(lkey)
                            break
            if bad_locals:
                for lk in bad_locals:
                    cand_locals.pop(lk, None)
                changed = True

        self.native_array_locals = dict(cand_locals)
        self.native_array_params = {
            k: (cand_params[k], int(param_len[k]))
            for k in cand_params
            if param_len[k] is not None
        }
        # Infer `requires(...)` bounds for immutable scalar index params passed only in-bounds constants
        _req_int_tys = {"u8", "u16", "u32", "u64", "i32", "i64"}
        req_map: Dict[str, Dict[str, Tuple[str, int]]] = {}
        for (fn_nm, arr_p_idx), (_elem_zc, arr_n) in self.native_array_params.items():
            fn = self.funcs[fn_nm]
            if fn.body is None:
                continue
            arr_p_nm = fn.params[arr_p_idx].name
            mut_p: Set[str] = set()
            addr_p: Set[str] = set()
            idx_used_params: Set[str] = set()
            for e in _walk_exprs(fn.body):
                if isinstance(e, CAssign) and isinstance(e.target, CIdent):
                    mut_p.add(e.target.name)
                elif isinstance(e, CUnaryOp) and e.op in ("++", "--", "post++", "post--") and isinstance(e.operand, CIdent):
                    mut_p.add(e.operand.name)
                elif isinstance(e, CUnaryOp) and e.op == "&" and isinstance(e.operand, CIdent):
                    addr_p.add(e.operand.name)
                elif (
                    isinstance(e, CIndex)
                    and isinstance(e.base, CIdent)
                    and e.base.name == arr_p_nm
                    and isinstance(e.index, CIdent)
                ):
                    idx_used_params.add(e.index.name)
            for idx_p_idx, p in enumerate(fn.params):
                if idx_p_idx == arr_p_idx or p.name not in idx_used_params:
                    continue
                if p.name in mut_p or p.name in addr_p:
                    continue
                if (fn_nm, idx_p_idx) in self.ref_scalar_params or (fn_nm, idx_p_idx) in self.native_array_params:
                    continue
                if p.type.ptr_depth != 0 or p.type.array_dims:
                    continue
                zc_ty = self.layout.scalar_zc_type(p.type)
                if zc_ty not in _req_int_tys:
                    continue
                call_seen = 0
                ok_bound = True
                for caller_nm in self.func_order:
                    cfn = self.funcs[caller_nm]
                    if cfn.body is None:
                        continue
                    for ce in _walk_exprs(cfn.body):
                        if isinstance(ce, CCall) and isinstance(ce.callee, CIdent) and ce.callee.name == fn_nm:
                            call_seen += 1
                            if idx_p_idx >= len(ce.args):
                                ok_bound = False
                                break
                            cval = self.layout.eval_const(ce.args[idx_p_idx])
                            if cval is None or cval < 0 or cval >= arr_n:
                                ok_bound = False
                                break
                    if not ok_bound:
                        break
                if ok_bound and call_seen > 0:
                    f_reqs = req_map.setdefault(fn_nm, {})
                    if p.name in f_reqs:
                        f_reqs[p.name] = (zc_ty, min(f_reqs[p.name][1], arr_n))
                    else:
                        f_reqs[p.name] = (zc_ty, arr_n)
        for fn_nm, f_reqs in req_map.items():
            fn = self.funcs[fn_nm]
            ordered = [(p.name, f_reqs[p.name][0], f_reqs[p.name][1]) for p in fn.params if p.name in f_reqs]
            if ordered:
                self.native_array_index_reqs[fn_nm] = ordered

    def _is_alias_free_sret_callee(self, fname: str) -> bool:
        if fname not in self.funcs or fname == "main" or fname in self.fn_to_scc:
            return False
        fn = self.funcs[fname]
        if fn.body is None:
            return False
        rt = fn.ret_type
        if not (rt.kind in ("struct", "union") and rt.ptr_depth == 0 and not rt.array_dims):
            return False
        for p in fn.params:
            if p.type.ptr_depth != 0 or p.type.array_dims:
                return False
        global_names = {gv.name for gv in self.unit.globals}
        for e in _walk_exprs(fn.body):
            if isinstance(e, CIdent) and e.name in global_names:
                return False
            if isinstance(e, CCall):
                if not isinstance(e.callee, CIdent):
                    return False
                if e.callee.name in self.funcs and e.callee.name != fname:
                    return False
        return True

    def _compute_bounded_rec_params(self) -> None:
        def _always_returns(st: CStmt) -> bool:
            if isinstance(st, CReturn):
                return True
            if isinstance(st, CBlock):
                return bool(st.stmts) and _always_returns(st.stmts[-1])
            return False

        def _is_inc1_of(arg: CExpr, p_nm: str) -> bool:
            if not (isinstance(arg, CBinOp) and arg.op == "+"):
                return False
            if isinstance(arg.left, CIdent) and arg.left.name == p_nm and self.layout.eval_const(arg.right) == 1:
                return True
            if isinstance(arg.right, CIdent) and arg.right.name == p_nm and self.layout.eval_const(arg.left) == 1:
                return True
            return False

        for fn_nm in sorted(self.self_rec_funcs):
            if fn_nm == "main" or fn_nm in self.addr_taken_funcs or fn_nm in self.fn_to_scc:
                continue
            fn = self.funcs[fn_nm]
            if fn.body is None or not fn.params:
                continue
            pmap = {p.name: i for i, p in enumerate(fn.params)}
            mutated = _collect_local_mutated_vars(fn.body)
            addr_taken: Set[str] = set()
            for e in _walk_exprs(fn.body):
                if isinstance(e, CUnaryOp) and e.op == "&" and isinstance(e.operand, CIdent):
                    addr_taken.add(e.operand.name)

            found_guard: Optional[Tuple[int, str, int, CStmt, str]] = None
            for st in fn.body.stmts:
                if isinstance(st, (CWhile, CDoWhile, CFor, CGoto, CGotoExpr, CSwitch)):
                    break
                if any(isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name == fn_nm for e in _walk_exprs(st)):
                    break
                if isinstance(st, CIf) and st.else_branch is None and isinstance(st.cond, CBinOp) and st.cond.op in (">", ">=") and isinstance(st.cond.left, CIdent):
                    p_nm = st.cond.left.name
                    if p_nm in pmap and p_nm not in mutated and p_nm not in addr_taken and _always_returns(st.then_branch):
                        p_idx = pmap[p_nm]
                        p_ty = fn.params[p_idx].type
                        if p_ty.ptr_depth != 0 or p_ty.array_dims:
                            continue
                        zc_ty = self.layout.scalar_zc_type(p_ty)
                        max_c = self.layout.eval_const(st.cond.right)
                        if zc_ty in ("i32", "i64") and max_c is not None and 0 <= max_c <= 4096:
                            if any(isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name == fn_nm for e in _walk_exprs(st.then_branch)):
                                continue
                            lim = (max_c + 1) if st.cond.op == ">" else max_c
                            found_guard = (p_idx, zc_ty, lim, st, p_nm)
                            break
            if found_guard is None:
                continue
            p_idx, zc_ty, lim, guard_st, p_nm = found_guard

            # Verify every self-recursive call passes `p_nm + 1` at `p_idx`
            self_calls: List[CCall] = []
            ok_rec = True
            for e in _walk_exprs(fn.body):
                if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name == fn_nm:
                    if p_idx >= len(e.args) or not _is_inc1_of(e.args[p_idx], p_nm):
                        ok_rec = False
                        break
                    self_calls.append(e)
            if not ok_rec or not self_calls:
                continue

            # Ensure all external call sites pass safe integer constants or guarded bounds
            ok_ext = True
            for caller_nm in self.func_order:
                cfn = self.funcs[caller_nm]
                if cfn.body is None or caller_nm == fn_nm:
                    continue
                for e in _walk_exprs(cfn.body):
                    if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name == fn_nm:
                        if p_idx >= len(e.args):
                            ok_ext = False
                            break
                        c_arg = self.layout.eval_const(e.args[p_idx])
                        if c_arg is None or c_arg < -1000000 or c_arg > 1000000:
                            ok_ext = False
                            break
                if not ok_ext:
                    break
            if not ok_ext:
                continue

            allowed_arg_ids = {id(c.args[p_idx]) for c in self_calls}
            allowed_ident_ids: Set[int] = set()
            assert isinstance(guard_st, CIf) and isinstance(guard_st.cond, CBinOp) and isinstance(guard_st.cond.left, CIdent)
            allowed_ident_ids.add(id(guard_st.cond.left))
            for c in self_calls:
                a_e = c.args[p_idx]
                assert isinstance(a_e, CBinOp)
                if isinstance(a_e.left, CIdent) and a_e.left.name == p_nm:
                    allowed_ident_ids.add(id(a_e.left))
                if isinstance(a_e.right, CIdent) and a_e.right.name == p_nm:
                    allowed_ident_ids.add(id(a_e.right))
            _ = allowed_arg_ids
            depth_read_elsewhere = any(
                isinstance(e, CIdent) and e.name == p_nm and id(e) not in allowed_ident_ids
                for e in _walk_exprs(fn.body)
            )
            self.bounded_rec_params[fn_nm] = (p_idx, zc_ty, lim, guard_st, depth_read_elsewhere)

    def fnptr_param_indices(self, fname: str) -> Set[int]:
        if fname in self._fnptr_param_cache:
            return self._fnptr_param_cache[fname]
        res: Set[int] = set()
        fn = self.funcs.get(fname)
        if fn is not None and fn.body is not None:
            pnames = {p.name: i for i, p in enumerate(fn.params)}
            for e in _walk_exprs(fn.body):
                if isinstance(e, CCall):
                    cal = e.callee
                    while isinstance(cal, CUnaryOp) and cal.op == "*":
                        cal = cal.operand
                    if isinstance(cal, CIdent) and cal.name in pnames:
                        res.add(pnames[cal.name])
            for i, p in enumerate(fn.params):
                if p.type.kind in ("func", "fn_ptr") or p.type.params is not None:
                    res.add(i)
        self._fnptr_param_cache[fname] = res
        return res

    def vtable_param_indices(self, fname: str) -> Set[int]:
        if fname in self._vtable_param_cache:
            return self._vtable_param_cache[fname]
        res: Set[int] = set()
        if not self.const_vtable_globals:
            self._vtable_param_cache[fname] = res
            return res
        fn = self.funcs.get(fname)
        if fn is not None and fn.body is not None:
            pnames: Dict[str, int] = {}
            for i, p in enumerate(fn.params):
                if p.type.kind == "struct" and p.type.ptr_depth == 1 and not p.type.array_dims:
                    pnames[p.name] = i
            if pnames:
                for e in _walk_exprs(fn.body):
                    if isinstance(e, CCall) and isinstance(e.callee, CMember) and e.callee.is_arrow and isinstance(e.callee.base, CIdent):
                        if e.callee.base.name in pnames:
                            res.add(pnames[e.callee.base.name])
                    elif isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name != fname and e.callee.name in self.funcs:
                        callee = self.funcs[e.callee.name]
                        for ai, a in enumerate(e.args):
                            if isinstance(a, CIdent) and a.name in pnames and ai < len(callee.params):
                                cp = callee.params[ai]
                                if cp.type.kind == "struct" and cp.type.ptr_depth == 1:
                                    # Also treat forwarding parameter as vtable param if callee directly calls field
                                    if callee.body is not None and any(
                                        isinstance(ce, CCall) and isinstance(ce.callee, CMember) and ce.callee.is_arrow and isinstance(ce.callee.base, CIdent) and ce.callee.base.name == cp.name
                                        for ce in _walk_exprs(callee.body)
                                    ):
                                        res.add(pnames[a.name])
        self._vtable_param_cache[fname] = res
        return res

    def request_fnptr_spec(self, fname: str, bindings: Tuple[Tuple[int, str], ...]) -> str:
        key = (fname, bindings)
        if key in self._fnptr_spec_cache:
            return self._fnptr_spec_cache[key]
        if len(self._fnptr_spec_cache) >= 64:
            return _safe_id(fname)
        spec_name = f"_zcs_{_safe_id(fname)}_{len(self._fnptr_spec_cache)}"
        self._fnptr_spec_cache[key] = spec_name
        self._fnptr_spec_queue.append((fname, bindings, spec_name))
        return spec_name

    def fresh(self, prefix: str) -> str:
        self._fresh_id += 1
        return f"{prefix}_{self._fresh_id}"

    def intern_str(self, s: str) -> int:
        if s in self.str_pool:
            return self.str_pool[s]
        raw = s.encode("latin-1") + b"\x00"
        addr = self.static_cursor
        self.static_cursor = _align_up(addr + len(raw), 8)
        self.str_pool[s] = addr
        self.layout.pack_bytes_init(addr, raw, self.global_inits, "")
        return addr

    def ensure_errno_addr(self) -> int:
        if self._errno_addr is None:
            addr = _align_up(self.static_cursor, 4)
            self.static_cursor = _align_up(addr + 4, 8)
            self.global_inits.append(f"mmu_st_u32({addr}u32, 0u32)")
            self._errno_addr = addr
        return self._errno_addr

    def ensure_ctype_b_loc_addr(self) -> int:
        if self._ctype_loc_addr is None:
            tbl = _align_up(self.static_cursor, 8)
            self.static_cursor = _align_up(tbl + 768, 8)
            ptr = _align_up(self.static_cursor, 4)
            self.static_cursor = _align_up(ptr + 4, 8)
            self.global_inits.append(f"_zc_flat_init_ctype_b(_m, {tbl}u32)")
            self.global_inits.append(f"mmu_st_u32({ptr}u32, {tbl + 256}u32)")
            self._ctype_loc_addr = ptr
        return self._ctype_loc_addr

    def ensure_lconv_addr(self) -> int:
        if self._lconv_addr is None:
            lc_ct = CType(kind="struct", name="lconv")
            sz = max(64, self.layout.sizeof_type(lc_ct))
            addr = _align_up(self.static_cursor, 8)
            self.static_cursor = _align_up(addr + sz, 8)
            dp_fi = self.layout.field_info(lc_ct, "decimal_point")
            ts_fi = self.layout.field_info(lc_ct, "thousands_sep")
            dp_off = dp_fi[0] if dp_fi is not None else 0
            ts_off = ts_fi[0] if ts_fi is not None else 4
            dot_s = self.intern_str(".")
            emp_s = self.intern_str("")
            self.global_inits.append(f"mmu_st_u32({addr + dp_off}u32, {dot_s}u32)")
            self.global_inits.append(f"mmu_st_u32({addr + ts_off}u32, {emp_s}u32)")
            self._lconv_addr = addr
        return self._lconv_addr

    def ensure_tm_addr(self) -> int:
        if self._tm_addr is None:
            addr = _align_up(self.static_cursor, 8)
            self.static_cursor = _align_up(addr + 64, 8)
            self._tm_addr = addr
        return self._tm_addr

    def ensure_file_tab_addr(self) -> int:
        if self._file_tab_addr is None:
            addr = _align_up(self.static_cursor, 8)
            self.static_cursor = _align_up(addr + 384, 8)
            self._file_tab_addr = addr
        return self._file_tab_addr

    def _get_gf2_slice4_tables(self, gv_name: str) -> Optional[Tuple[str, str, str, str]]:
        if gv_name in self._gf2_slice4_cache:
            return self._gf2_slice4_cache[gv_name]
        t0 = self.ro_const_u32_256.get(gv_name)
        if t0 is None or t0[0] != 0 or not all(t0[x] == (t0[x & (x - 1)] ^ t0[x & -x]) for x in range(1, 256)):
            self._gf2_slice4_cache[gv_name] = None
            return None
        t1 = tuple(((v >> 8) ^ t0[v & 0xFF]) & 0xFFFFFFFF for v in t0)
        t2 = tuple(((v >> 8) ^ t0[v & 0xFF]) & 0xFFFFFFFF for v in t1)
        t3 = tuple(((v >> 8) ^ t0[v & 0xFF]) & 0xFFFFFFFF for v in t2)
        ro0 = self.ro_const_arrays[gv_name][0]
        ro1, ro2, ro3 = f"{ro0}_s1", f"{ro0}_s2", f"{ro0}_s3"
        for rok, tk in ((ro1, t1), (ro2, t2), (ro3, t3)):
            self.ro_const_decls.append(f"const {rok}: u32[256] := [{', '.join(f'{v}u32' for v in tk)}]")
        res = (ro0, ro1, ro2, ro3)
        self._gf2_slice4_cache[gv_name] = res
        return res

    def record_extern_symbol(self, kind: str, name: str, **meta: Any) -> None:
        key = (kind, name)
        if key in self._extern_bound_keys:
            return
        self._extern_bound_keys.add(key)
        entry: Dict[str, Any] = {"kind": kind, "name": name}
        entry.update(meta)
        self.extern_symbols_bound.append(entry)

    def ensure_extern_fn_stub(
        self,
        cname: str,
        arg_zc_types: Sequence[str],
    ) -> Tuple[str, List[Tuple[str, str]], str, bool]:
        existing = self.extern_fn_stubs.get(cname)
        if existing is not None:
            return existing
        safe_nm = _safe_id(cname)
        proto = self.extern_fn_protos.get(cname)
        if proto is not None:
            ret_zc = self.layout.scalar_zc_type(proto.ret_type)
            raw_params = [
                p for p in proto.params
                if not (len(proto.params) == 1 and p.type.kind == "void" and p.type.ptr_depth == 0 and not p.type.array_dims)
            ]
            params_out: List[Tuple[str, str]] = []
            seen_p: Set[str] = set()
            for pi, p in enumerate(raw_params):
                pnm = _safe_id(p.name) if p.name else f"_p{pi}"
                if pnm in seen_p:
                    pnm = f"{pnm}_{pi}"
                seen_p.add(pnm)
                params_out.append((pnm, self.layout.scalar_zc_type(p.type)))
            is_var = proto.is_variadic
            has_proto = True
            psec = getattr(proto, "link_section", "") or ""
            if psec:
                self.link_sections_preserved[cname] = psec
        else:
            ret_zc = "u64"
            params_out = [(f"_p{pi}", t if t != "void" else "u64") for pi, t in enumerate(arg_zc_types)]
            is_var = False
            has_proto = False
        stub = (safe_nm, params_out, ret_zc, is_var)
        self.extern_fn_stubs[cname] = stub
        if cname not in self.fn_tags:
            self.fn_tags[cname] = 2000000 + len(self.fn_tags)
        self.record_extern_symbol(
            "fn",
            cname,
            ret=ret_zc,
            params=[t for _, t in params_out],
            variadic=is_var,
            has_proto=has_proto,
        )
        return stub

    def bind_extern_global(self, name: str) -> Tuple[int, CType]:
        if name in self.extern_global_slots:
            return self.extern_global_slots[name]
        if name in self.globals:
            gaddr, gty = self.globals[name]
            self.extern_global_slots[name] = (gaddr, gty)
            self.record_extern_symbol("global", name, addr=gaddr, ctype=self.layout.scalar_zc_type(gty))
            return gaddr, gty
        addr = _align_up(self.static_cursor, 8)
        self.static_cursor = _align_up(addr + 8, 8)
        gty = CType.prim("u64")
        self.globals[name] = (addr, gty)
        self.extern_global_slots[name] = (addr, gty)
        self._extern_global_names.add(name)
        self.record_extern_symbol("global", name, addr=addr, ctype="u64")
        return addr, gty

    def bind_extern_field(self, st_ty: Optional[CType], field_name: str) -> Tuple[int, CType]:
        st_name = st_ty.name if (st_ty is not None and st_ty.name) else ""
        key = (st_name, field_name)
        if key in self.extern_field_slots:
            return self.extern_field_slots[key]
        addr = _align_up(self.static_cursor, 8)
        self.static_cursor = _align_up(addr + 8, 8)
        fty = CType.prim("u8", ptr_depth=1)
        self.extern_field_slots[key] = (addr, fty)
        self.record_extern_symbol("field", field_name, struct=(st_name or "<anon>"), addr=addr, ctype="u8*")
        return addr, fty

    def lift(self) -> str:
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
        _global_sec_comments: List[str] = []
        _ro_sec_map: Dict[str, str] = {}
        for gv in self._dedup_globals:
            gsec = getattr(gv, "link_section", "") or ""
            if gsec:
                self.link_sections_preserved[gv.name] = gsec
                if gv.name in self.ro_const_arrays and _LINK_SECTION_RE.fullmatch(gsec):
                    _ro_sec_map[gv.name] = gsec
                elif _LINK_SECTION_RE.fullmatch(gsec):
                    _global_sec_comments.append(f'// #[link_section(section = "{gsec}")] global {gv.name}')
                else:
                    _global_sec_comments.append(f"// #[link_section(invalid)] global {gv.name}")
            if gv.name in self.ro_const_arrays:
                continue
            gty = gv.type
            if gty.kind == "void" and gty.ptr_depth == 0 and not gty.array_dims:
                if gv.is_extern and self.extern_mode == "abi" and gv.name not in self.funcs:
                    self.extern_fn_protos.setdefault(
                        gv.name,
                        CFuncDecl(name=gv.name, ret_type=CType.prim("void"), params=(), body=None),
                    )
                continue
            if gty.array_dims and (gty.array_dims[0] is None or gty.array_dims[0] == 0):
                if isinstance(gv.init, CInitList):
                    gty = replace(gty, array_dims=(len(gv.init.items),) + gty.array_dims[1:])
                elif isinstance(gv.init, CStrLit):
                    gty = replace(gty, array_dims=(len(gv.init.value.encode("latin-1")) + 1,) + gty.array_dims[1:])
            sz = max(1, self.layout.sizeof_type(gty))
            al = max(1, self.layout.align_of(gty))
            addr = _align_up(self.static_cursor, al)
            self.static_cursor = _align_up(addr + sz, 8)
            self.globals[gv.name] = (addr, gty)
            if gv.name in ("stdin", "__stdinp"):
                self.global_inits.append(f"mmu_st_u32({addr}u32, 1u32)")
            elif gv.name in ("stdout", "__stdoutp"):
                self.global_inits.append(f"mmu_st_u32({addr}u32, 2u32)")
            elif gv.name in ("stderr", "__stderrp"):
                self.global_inits.append(f"mmu_st_u32({addr}u32, 3u32)")
        if _ro_sec_map:
            _new_ro_decls: List[str] = []
            _ro_name_to_sec = {
                self.ro_const_arrays[gn][0]: gs for gn, gs in _ro_sec_map.items()
            }
            for decl in self.ro_const_decls:
                m_ro = re.match(r"^const\s+([A-Za-z_][A-Za-z0-9_]*)\s*:", decl)
                if m_ro is not None and m_ro.group(1) in _ro_name_to_sec:
                    _new_ro_decls.append(f'#[link_section(section = "{_ro_name_to_sec[m_ro.group(1)]}")]')
                _new_ro_decls.append(decl)
            self.ro_const_decls = _new_ro_decls
        _stdio_map = {
            "stdin": 1, "__stdinp": 1,
            "stdout": 2, "__stdoutp": 2,
            "stderr": 3, "__stderrp": 3,
        }
        _used_stdio: Set[str] = set()
        for _fn in self.funcs.values():
            if _fn.body is not None:
                for _e in _walk_exprs(_fn.body):
                    if isinstance(_e, CIdent) and _e.name in _stdio_map:
                        _used_stdio.add(_e.name)
        for _gv in self.unit.globals:
            if isinstance(_gv.init, CIdent) and _gv.init.name in _stdio_map:
                _used_stdio.add(_gv.init.name)
        for _stdio_nm, _stdio_h in _stdio_map.items():
            if _stdio_nm in _used_stdio and _stdio_nm not in self.globals:
                _s_addr = _align_up(self.static_cursor, 4)
                self.static_cursor = _align_up(_s_addr + 4, 8)
                self.globals[_stdio_nm] = (_s_addr, CType(kind="struct", name="_IO_FILE", ptr_depth=1))
                self.global_inits.append(f"mmu_st_u32({_s_addr}u32, {_stdio_h}u32)")
        # Ensure all string literals are interned before computing dynamic arena sizes
        body_blocks: List[str] = []
        for scc_fn, members, slot_types, scc_ret in self.scc_groups:
            for tid, m in enumerate(members):
                em = _FlatFnEmitter(self, self.funcs[m], scc_arm=(scc_fn, tid, slot_types, scc_ret))
                body_blocks.append(em.emit())

        for fname in self.func_order:
            if fname in self.fn_to_scc:
                scc_fn, _tid, _slot_types, _scc_ret = self.fn_to_scc[fname]
                fn = self.funcs[fname]
                w_params = ["_m: &_ZcFlatMem"] + [
                    f"{_safe_id(p.name)}: {self.layout.scalar_zc_type(p.type)}" for p in fn.params
                ]
                if fn.is_variadic:
                    w_params.append("_va_base: u32")
                orig_ret = self.layout.scalar_zc_type(fn.ret_type)
                w_ret_sig = f" -> {orig_ret}" if orig_ret != "void" else ""
                c_args = ["_m", "4096u64"] + [_safe_id(p.name) for p in fn.params]
                if fn.is_variadic:
                    c_args.append("_va_base")
                call_s = f"_zcscc_{_safe_id(fname)}({', '.join(c_args)})"
                if orig_ret == "void":
                    body_blocks.append(f"fn {_safe_id(fname)}({', '.join(w_params)}) {{\n    {call_s}\n}}")
                else:
                    body_blocks.append(f"fn {_safe_id(fname)}({', '.join(w_params)}){w_ret_sig} {{\n    return {call_s}\n}}")
            else:
                body_blocks.append(self._emit_function(self.funcs[fname]))

        while self._fnptr_spec_queue:
            sf_orig, sf_bindings, sf_name = self._fnptr_spec_queue.pop(0)
            orig_fn = self.funcs[sf_orig]
            cfp: Dict[str, str] = {}
            cvt: Dict[str, str] = {}
            for k, val in sf_bindings:
                if k >= len(orig_fn.params):
                    continue
                pname = orig_fn.params[k].name
                if val.startswith("vt:"):
                    cvt[pname] = val[3:]
                elif val.startswith("fn:"):
                    cfp[pname] = val[3:]
                else:
                    cfp[pname] = val
            em = _FlatFnEmitter(self, orig_fn, const_fn_params=cfp, const_vtable_params=cvt, spec_name=sf_name)
            body_blocks.append(em.emit())

        # Dead `_m: &_ZcFlatMem` parameter elimination (pure non-address-taken non-SCC functions)
        def _strip_quoted(txt: str) -> str:
            return re.sub(r'b?"(?:\\.|[^"\\])*"', '""', txt)

        def _split_fn_header(blk: str) -> Tuple[int, Optional[str]]:
            ls = blk.splitlines()
            for hi, ln in enumerate(ls):
                m_fn = re.match(r"^fn\s+([A-Za-z_][A-Za-z0-9_]*)\(_m:\s*&_ZcFlatMem\b", ln)
                if m_fn is not None:
                    return hi, m_fn.group(1)
            return -1, None

        excluded_m = (
            {"main"}
            | {_safe_id(fn) for fn in self.addr_taken_funcs}
            | {_safe_id(fn) for fn in self.fn_to_scc}
            | {_safe_id(fn) for fn in self.may_longjmp}
            | {_safe_id(fn) for fn in self.setjmp_callers}
            | {_safe_id(fn) for fn in self.func_order if self.funcs[fn].is_variadic}
        )
        m_cands: Dict[str, Tuple[int, int]] = {}
        for bi, blk in enumerate(body_blocks):
            hi, fn_nm = _split_fn_header(blk)
            if (
                fn_nm is not None
                and fn_nm not in excluded_m
                and not fn_nm.startswith("_zc_flat_")
                and not fn_nm.startswith("_zc_scc_")
            ):
                m_cands[fn_nm] = (bi, hi)
        if m_cands:
            m_edges: Dict[str, Set[str]] = {fn_nm: set() for fn_nm in m_cands}
            needs_m: Set[str] = set()
            _call_m_re = re.compile(r"(?<![.\w])([A-Za-z_][A-Za-z0-9_]*)\(\s*&?_m\s*(?:,|\))")
            _m_tok_re = re.compile(r"\b_m\b")
            for fn_nm, (bi, hi) in m_cands.items():
                body_lines = body_blocks[bi].splitlines()[hi + 1 :]
                body_no_q = _strip_quoted("\n".join(body_lines))
                stripped_parts: List[str] = []
                last_pos = 0
                for cm in _call_m_re.finditer(body_no_q):
                    callee_nm = cm.group(1)
                    if callee_nm in m_cands:
                        m_edges[fn_nm].add(callee_nm)
                        stripped_parts.append(body_no_q[last_pos : cm.start()])
                        stripped_parts.append(f"{callee_nm}(")
                        last_pos = cm.end()
                stripped_parts.append(body_no_q[last_pos:])
                if _m_tok_re.search("".join(stripped_parts)) is not None:
                    needs_m.add(fn_nm)
            changed_m = True
            while changed_m:
                changed_m = False
                for fn_nm, callees in m_edges.items():
                    if fn_nm not in needs_m and any(c in needs_m for c in callees):
                        needs_m.add(fn_nm)
                        changed_m = True
            drop_m = set(m_cands.keys()) - needs_m
            if drop_m:
                _drop_alt = "|".join(re.escape(nm) for nm in sorted(drop_m, key=len, reverse=True))
                _drop_call_comma_re = re.compile(rf"(?<![.\w])({_drop_alt})\(\s*&?_m\s*,\s*")
                _drop_call_solo_re = re.compile(rf"(?<![.\w])({_drop_alt})\(\s*&?_m\s*\)")
                _q_split_re = re.compile(r'(b?"(?:\\.|[^"\\])*")')

                def _rewrite_call_line(line: str) -> str:
                    parts = _q_split_re.split(line)
                    for pi in range(0, len(parts), 2):
                        seg = parts[pi]
                        seg = _drop_call_comma_re.sub(r"\1(", seg)
                        seg = _drop_call_solo_re.sub(r"\1()", seg)
                        parts[pi] = seg
                    return "".join(parts)

                new_blocks: List[str] = []
                for bi, blk in enumerate(body_blocks):
                    hi, fn_nm = _split_fn_header(blk)
                    ls = blk.splitlines()
                    for li, ln in enumerate(ls):
                        if li == hi and fn_nm in drop_m:
                            ln = re.sub(
                                rf"^(fn\s+{re.escape(fn_nm)}\()_m:\s*&_ZcFlatMem(?:,\s*)?",
                                r"\1",
                                ln,
                                count=1,
                            )
                            ls[li] = ln
                        elif li > hi or hi == -1:
                            ls[li] = _rewrite_call_line(ln)
                    new_blocks.append("\n".join(ls))
                body_blocks = new_blocks

        # Emit all file-scope global initializers into _zc_flat_init_globals (works for both main() and libraries)
        _inited_globals = [gv for gv in self._dedup_globals if gv.init is not None and gv.name in self.globals]
        if _inited_globals:
            _init_fn = CFuncDecl(name="_zc_flat_init_globals", ret_type=CType(kind="void"), params=[], body=None)
            _init_em = _FlatFnEmitter(self, _init_fn)
            _init_em.m_arg = "_m"
            for gv in _inited_globals:
                gaddr, gty = self.globals[gv.name]
                _init_em.pre = []
                _init_em._emit_init_into_mem(gaddr, gty, gv.init, self.global_inits, "")
                if _init_em.pre:
                    self.global_inits.extend(_init_em.pre)

        # Compute dynamic MMU arena layout (64 KiB aligned sections inside 4 GiB reservation)
        static_size = max(0, self.static_cursor - 65536)
        if static_size <= 65536:
            stack_sz = 196608
        else:
            stack_sz = _align_up(static_size + 196608, 65536)
        stack_limit = 65536 + stack_sz
        heap_base = stack_limit + 65536
        init_heap_sz = 720896
        max_limit = 0xFFFF0000
        if heap_base + init_heap_sz > max_limit:
            raise CLiftError(
                f"static globals and string literals ({static_size} bytes) exceed 4 GiB arena reservation",
                self.unit.filename,
            )
        heap_max_cap = min(67108864, max_limit - heap_base)
        heap_max_cap = (heap_max_cap // 65536) * 65536
        heap_end = heap_base + init_heap_sz
        heap_max = heap_base + heap_max_cap

        # Post-SROA RuntimeCaps: omit MMU arena init/close if no emitted body accesses linear memory
        _mmu_use_re = re.compile(
            r"\b(?:mmu_(?:ld_|st_|memcpy|memmove|memset|memcmp|meta_|check_zero)"
            r"|_zc_flat_(?:alloca|malloc|calloc|realloc|free|memcpy|memmove|memset|memcmp|str|ld_|st_|fmt_))"
        )
        uses_mmu = bool(self.globals or self.global_inits or self.str_pool or self.extern_global_slots or self.extern_field_slots) or any(
            _mmu_use_re.search(blk) is not None for blk in body_blocks
        )
        uses_heap = any(
            re.search(r"\b_zc_flat_(?:malloc|calloc|realloc|free|fopen|fclose)\b", blk) is not None for blk in body_blocks
        )
        if not uses_heap:
            init_heap_sz = 0
            heap_end = heap_base
            heap_max = heap_base
        has_global_inits = bool(self.global_inits)

        # Patch `main()` arena init/close placeholders with final dynamic sizes (or strip if pure)
        init_stmt = f"mmu_arena_init_sized({stack_sz}u32, {init_heap_sz}u32)" if uses_mmu else ""
        _sj_init = ", jmp_target: 0u32, jmp_val: 0i32" if self.uses_setjmp else ""
        mem_init = (
            f"_m: _ZcFlatMem := _ZcFlatMem {{ sp: {self.static_cursor}u32, stack_limit: {stack_limit}u32, "
            f"heap_base: {heap_base}u32, heap_ptr: {heap_base + (512 if uses_heap else 0)}u32, "
            f"heap_end: {heap_end}u32, heap_max: {heap_max}u32{_sj_init} }}"
        )
        patched_blocks: List[str] = []
        for blk in body_blocks:
            out_lines: List[str] = []
            for ln in blk.splitlines():
                st_ln = ln.strip()
                if st_ln == "__ZC_FLAT_MMU_INIT__":
                    if uses_mmu:
                        out_lines.append(ln.replace("__ZC_FLAT_MMU_INIT__", init_stmt))
                elif st_ln == "__ZC_FLAT_MEM_INIT__":
                    out_lines.append(ln.replace("__ZC_FLAT_MEM_INIT__", mem_init))
                elif st_ln == "__ZC_FLAT_INIT_GLOBALS__":
                    if has_global_inits:
                        out_lines.append(ln.replace("__ZC_FLAT_INIT_GLOBALS__", "_zc_flat_init_globals(&_m)"))
                elif st_ln == "__ZC_FLAT_MMU_CLOSE__":
                    if uses_mmu:
                        out_lines.append(ln.replace("__ZC_FLAT_MMU_CLOSE__", "mmu_arena_close()"))
                else:
                    out_lines.append(ln)
            patched_blocks.append("\n".join(out_lines))
        body_blocks = patched_blocks

        if has_global_inits:
            _st_re = re.compile(r"^mmu_st_u(8|16|32|64)\((\d+)u32, (\d+)u\1\)$")
            def _esc_blob(bs: bytearray) -> str:
                out_c: List[str] = []
                for bv in bs:
                    if 32 <= bv <= 126 and bv not in (34, 92):
                        out_c.append(chr(bv))
                    else:
                        out_c.append(f"\\x{bv:02x}")
                return 'b"' + "".join(out_c) + '"'

            def _flush_run(run_base: int, run_buf: bytearray, dst: List[str], used_blob: List[bool]) -> None:
                if len(run_buf) < 16:
                    # Emit small runs directly to avoid helper overhead
                    off_i = 0
                    while off_i < len(run_buf):
                        dst.append(f"mmu_st_u8({run_base + off_i}u32, {run_buf[off_i]}u8)")
                        off_i += 1
                    return
                used_blob[0] = True
                pos = 0
                while pos < len(run_buf):
                    chunk = run_buf[pos : pos + 2048]
                    dst.append(f"_zc_flat_copy_ro({run_base + pos}u32, {_esc_blob(chunk)})")
                    pos += len(chunk)

            def _emit_const_seg(
                seg: List[Tuple[int, int, bytes, str]],
                dst: List[str],
                used_blob: List[bool],
                prior_written: Set[int],
                allow_zero_gap: bool,
            ) -> None:
                if not seg:
                    return
                # Only reorder when every byte range in this segment is pairwise disjoint.
                ordered = sorted(seg, key=lambda x: (x[0], x[1]))
                disjoint = True
                for _i in range(1, len(ordered)):
                    if ordered[_i][0] < ordered[_i - 1][0] + ordered[_i - 1][1]:
                        disjoint = False
                        break
                items = ordered if disjoint else seg
                rb = -1
                rbuf = bytearray()
                for addr, nbytes, raw_b, _orig in items:
                    if rb < 0:
                        rb = addr
                        rbuf = bytearray(raw_b)
                        continue
                    end_a = rb + len(rbuf)
                    gap = addr - end_a
                    if gap == 0:
                        rbuf.extend(raw_b)
                        continue
                    if (
                        allow_zero_gap
                        and disjoint
                        and 0 < gap <= 8
                        and all((end_a + g) not in prior_written for g in range(gap))
                    ):
                        rbuf.extend(bytes(gap))
                        rbuf.extend(raw_b)
                        continue
                    _flush_run(rb, rbuf, dst, used_blob)
                    rb = addr
                    rbuf = bytearray(raw_b)
                if rb >= 0:
                    _flush_run(rb, rbuf, dst, used_blob)
                for addr, nbytes, _raw_b, _orig in items:
                    for off_b in range(nbytes):
                        prior_written.add(addr + off_b)

            _ctype_re = re.compile(r"^_zc_flat_init_ctype_b\([^,]+,\s*(\d+)u32\)$")
            _any_st_re = re.compile(r"^mmu_st_u(8|16|32|64)\((\d+)u32,")
            prior_written: Set[int] = set()
            allow_zero_gap = True
            used_blob_flag = [False]
            init_lines = [
                "fn _zc_flat_init_globals(_m: &_ZcFlatMem) {",
                f"    _m.sp = {self.static_cursor}u32",
            ]
            const_seg: List[Tuple[int, int, bytes, str]] = []
            for ln in self.global_inits:
                s_ln = ln.strip()
                m_st = _st_re.match(s_ln)
                if m_st is not None:
                    bits = int(m_st.group(1))
                    addr = int(m_st.group(2))
                    val = int(m_st.group(3))
                    nbytes = bits // 8
                    raw_b = val.to_bytes(nbytes, "little", signed=False)
                    const_seg.append((addr, nbytes, raw_b, ln))
                    continue
                if const_seg:
                    _emit_const_seg(const_seg, init_lines, used_blob_flag, prior_written, allow_zero_gap)
                    const_seg = []
                m_ct = _ctype_re.match(s_ln)
                m_ast = _any_st_re.match(s_ln)
                if m_ct is not None:
                    tbl_a = int(m_ct.group(1))
                    for off_b in range(768):
                        prior_written.add(tbl_a + off_b)
                elif m_ast is not None:
                    nb_a = int(m_ast.group(1)) // 8
                    addr_a = int(m_ast.group(2))
                    for off_b in range(nb_a):
                        prior_written.add(addr_a + off_b)
                else:
                    # Unknown dynamic initializer: stop zero-filling gaps from here on.
                    allow_zero_gap = False
                init_lines.append(f"    {ln}")
            if const_seg:
                _emit_const_seg(const_seg, init_lines, used_blob_flag, prior_written, allow_zero_gap)
            init_lines = [init_lines[0], init_lines[1]] + [
                (ln if ln.startswith("    ") else f"    {ln}") for ln in init_lines[2:]
            ]
            init_lines.append("}")
            blob_helper = ""
            if used_blob_flag[0]:
                blob_helper = (
                    "fn _zc_flat_copy_ro(dst: u32, src: const u8[]) {\n"
                    "    for _bi in 0..src.len {\n"
                    "        mmu_st_u8(dst +% u32(_bi), src[_bi])\n"
                    "    }\n"
                    "}\n\n"
                )
            init_block = blob_helper + "\n".join(init_lines) + "\n\n"
        else:
            init_block = ""

        ro_block = ("\n".join(self.ro_const_decls) + "\n\n") if self.ro_const_decls else ""
        gsec_block = ("\n".join(_global_sec_comments) + "\n\n") if _global_sec_comments else ""
        ext_c_decls: List[str] = []
        ext_wrap_decls: List[str] = []
        for ext_cname, (ext_safe, ext_params, ext_ret, ext_var) in self.extern_fn_stubs.items():
            p_sig = ", ".join(f"{pn}: {pt}" for pn, pt in ext_params)
            ret_sig = f" -> {ext_ret}" if ext_ret != "void" else " -> void"
            if ext_var or ext_cname in _ZC_EXTERN_COLLIDE or ext_cname in _RESERVED_ZC or ext_cname.startswith("_zc_") or ext_safe != ext_cname:
                ext_wrap_decls.append(f"// extern ABI stub for `{ext_cname}` (variadic={ext_var})")
                ret_body = "    mmu_trap()\n" + (f"    return 0{ext_ret}\n" if ext_ret != "void" else "")
                ret_w = f" -> {ext_ret}" if ext_ret != "void" else ""
                if ext_var:
                    ext_wrap_decls.append(f"fn _zc_ext_{ext_safe}() {ret_w}{{\n{ret_body}}}")
                else:
                    ext_wrap_decls.append(f"fn _zc_ext_{ext_safe}({p_sig}){ret_w} {{\n{ret_body}}}")
            else:
                ext_c_decls.append(f"    fn {ext_cname}({p_sig}){ret_sig}")
        ext_parts: List[str] = []
        if ext_c_decls:
            ext_parts.append('extern "C" {\n' + "\n".join(ext_c_decls) + "\n}")
        ext_parts.extend(ext_wrap_decls)
        extern_block = ("\n\n".join(ext_parts) + "\n\n") if ext_parts else ""
        if self.dialect_helpers_needed:
            from zclang.silicon_dialect import GNU_DIALECT_HELPERS
            h_snips = [GNU_DIALECT_HELPERS[hk] for hk in sorted(self.dialect_helpers_needed) if hk in GNU_DIALECT_HELPERS]
            helper_block = ("\n\n".join(h_snips) + "\n\n") if h_snips else ""
        else:
            helper_block = ""
        user_code = gsec_block + extern_block + ro_block + helper_block + init_block + "\n\n".join(body_blocks)
        pruned_rt = _prune_flat_runtime(user_code)
        if self.uses_setjmp:
            pruned_rt = pruned_rt.replace(
                "    heap_max: u32,\n}",
                "    heap_max: u32,\n    jmp_target: u32,\n    jmp_val: i32,\n}",
                1,
            )
        combined = pruned_rt + "\n" + user_code
        imports = ['import "std/io"']
        if "FmtBuf" in combined or "fmt_" in combined:
            imports.append('import "std/fmt"')
        if "now_ns(" in combined:
            imports.append('import "std/time"')
        if "fs_file_size(" in combined or "fs_read_file_into(" in combined:
            imports.append('import "std/fs"')

        parts = [
            f"// Lifted from `{self.unit.filename}` by `zc lift --flat` (Agnostic Linear-Memory ZC, zero raw blocks, zero malloc)",
            *imports,
            "",
            pruned_rt,
            "",
            user_code,
        ]
        return format_source("\n".join(parts))

    def _emit_function(self, fn: CFuncDecl) -> str:
        em = _FlatFnEmitter(self, fn)
        return em.emit()


_KNOWN_OPAQUE_VALUE_TYPES = frozenset({
    "jmp_buf", "__jmp_buf_tag", "sigjmp_buf",
    "va_list", "__builtin_va_list", "__gnuc_va_list",
    "fpos_t", "mbstate_t", "div_t", "ldiv_t", "lldiv_t", "imaxdiv_t",
    "timespec", "timeval", "tm", "stat", "FILE", "_IO_FILE",
    "pthread_mutex_t", "pthread_t",
})


class _PEAbort(Exception):
    pass


def _resolve_member_chain_offset(
    expr: CExpr,
    root_name: str,
    root_ty: CType,
    layout: FlatLayout,
) -> Optional[Tuple[int, CType]]:
    chain: List[str] = []
    cur: CExpr = expr
    while isinstance(cur, CMember) and not cur.is_arrow:
        chain.append(cur.field)
        cur = cur.base
    if not chain or not isinstance(cur, CIdent) or cur.name != root_name:
        return None
    chain.reverse()
    off = 0
    cty = root_ty
    for fname in chain:
        bf = layout.bitfield_info(cty, fname)
        if bf is None or bf[2] is not None:
            return None
        off += bf[0]
        cty = bf[1]
    return off, cty


def _analyze_pure_struct_ctor(
    fn: CFuncDecl,
    layout: FlatLayout,
) -> Optional[Dict[int, Tuple[Any, ...]]]:
    if fn.body is None or len(fn.body.stmts) < 2:
        return None
    rty = fn.ret_type
    if rty.kind not in ("struct", "union") or rty.ptr_depth != 0 or rty.array_dims:
        return None
    stmts = fn.body.stmts
    s0 = stmts[0]
    if not isinstance(s0, CVarDecl) or s0.init is not None or getattr(s0, "is_static", False):
        return None
    if s0.type.kind != rty.kind or s0.type.name != rty.name or s0.type.ptr_depth != 0 or s0.type.array_dims:
        return None
    slast = stmts[-1]
    if not isinstance(slast, CReturn) or not isinstance(slast.value, CIdent) or slast.value.name != s0.name:
        return None
    param_idx = {p.name: i for i, p in enumerate(fn.params)}
    summary: Dict[int, Tuple[Any, ...]] = {}
    for st in stmts[1:-1]:
        if not isinstance(st, CExprStmt) or not isinstance(st.expr, CAssign) or st.expr.op != "=":
            return None
        mc = _resolve_member_chain_offset(st.expr.target, s0.name, rty, layout)
        if mc is None:
            return None
        off, fty = mc
        if fty.ptr_depth != 0 or fty.array_dims or fty.kind in ("struct", "union"):
            return None
        rhs = st.expr.value
        cv = layout.eval_const(rhs)
        if cv is not None:
            summary[off] = ("const", cv, fty)
        elif isinstance(rhs, CIdent) and rhs.name in param_idx:
            summary[off] = ("param", param_idx[rhs.name], fty)
        else:
            return None
    return summary if summary else None


def _collect_stmt_mutations(stmt: CStmt) -> Set[str]:
    written: Set[str] = set()

    def _root_ident(e: CExpr) -> Optional[str]:
        cur = e
        while True:
            if isinstance(cur, CIdent):
                return cur.name
            if isinstance(cur, (CMember, CIndex)):
                cur = cur.base
            elif isinstance(cur, CCast):
                cur = cur.expr
            else:
                return None

    for e in _walk_exprs(stmt):
        if isinstance(e, CAssign):
            r = _root_ident(e.target)
            if r is not None:
                written.add(r)
        elif isinstance(e, CUnaryOp) and e.op in ("++", "--", "&"):
            r = _root_ident(e.operand)
            if r is not None:
                written.add(r)
        elif isinstance(e, CCall):
            for a in e.args:
                while isinstance(a, CCast):
                    a = a.expr
                if isinstance(a, CIdent):
                    written.add(a.name)
    return written


def _param_is_readonly_ptr(
    fn_name: str,
    param_idx: int,
    funcs: Dict[str, CFuncDecl],
    cache: Dict[Tuple[str, int], bool],
    visiting: Optional[Set[Tuple[str, int]]] = None,
) -> bool:
    key = (fn_name, param_idx)
    if key in cache:
        return cache[key]
    if visiting is None:
        visiting = set()
    if key in visiting:
        return True
    fn = funcs.get(fn_name)
    if fn is None or fn.body is None or param_idx < 0 or param_idx >= len(fn.params):
        return False
    p = fn.params[param_idx]
    if p.type.ptr_depth < 1 and not p.type.array_dims:
        return False
    visiting.add(key)
    aliases: Set[str] = {p.name}
    ok = True
    try:
        # Collect simple local read-only pointer aliases: T *e = &alias[i]; or T *q = alias;
        changed = True
        all_stmts = _walk_stmts(fn.body)
        while changed:
            changed = False
            for st in all_stmts:
                if isinstance(st, CVarDecl) and st.init is not None and st.name not in aliases:
                    rhs = st.init
                    while isinstance(rhs, CCast):
                        rhs = rhs.expr
                    if isinstance(rhs, CIdent) and rhs.name in aliases:
                        aliases.add(st.name)
                        changed = True
                    elif (
                        isinstance(rhs, CUnaryOp)
                        and rhs.op == "&"
                        and isinstance(rhs.operand, CIndex)
                        and isinstance(rhs.operand.base, CIdent)
                        and rhs.operand.base.name in aliases
                    ):
                        aliases.add(st.name)
                        changed = True

        def _root_of(e: CExpr) -> Optional[str]:
            cur = e
            while True:
                if isinstance(cur, CIdent):
                    return cur.name
                if isinstance(cur, (CMember, CIndex)):
                    cur = cur.base
                elif isinstance(cur, CCast):
                    cur = cur.expr
                else:
                    return None

        for st in all_stmts:
            if isinstance(st, CReturn) and st.value is not None:
                rv = st.value
                while isinstance(rv, CCast):
                    rv = rv.expr
                if isinstance(rv, CIdent) and rv.name in aliases:
                    ok = False
                    break
            if isinstance(st, CVarDecl) and st.init is not None:
                rhs = st.init
                while isinstance(rhs, CCast):
                    rhs = rhs.expr
                if isinstance(rhs, CIdent) and rhs.name in aliases and st.name not in aliases:
                    ok = False
                    break
        if ok:
            for e in _walk_exprs(fn.body):
                if isinstance(e, CAssign):
                    if _root_of(e.target) in aliases:
                        ok = False
                        break
                    if isinstance(e.target, CUnaryOp) and e.target.op == "*" and _root_of(e.target.operand) in aliases:
                        ok = False
                        break
                    rv = e.value
                    while isinstance(rv, CCast):
                        rv = rv.expr
                    if isinstance(rv, CIdent) and rv.name in aliases:
                        ok = False
                        break
                elif isinstance(e, CUnaryOp) and e.op in ("++", "--"):
                    if _root_of(e.operand) in aliases:
                        ok = False
                        break
                    if isinstance(e.operand, CUnaryOp) and e.operand.op == "*" and _root_of(e.operand.operand) in aliases:
                        ok = False
                        break
                elif isinstance(e, CCall):
                    cname = e.callee.name if isinstance(e.callee, CIdent) else None
                    for ai, a in enumerate(e.args):
                        av = a
                        while isinstance(av, CCast):
                            av = av.expr
                        if isinstance(av, CUnaryOp) and av.op == "&" and isinstance(av.operand, CIndex):
                            av = av.operand.base
                        if isinstance(av, CIdent) and av.name in aliases:
                            if cname is None or cname not in funcs:
                                ok = False
                                break
                            if not _param_is_readonly_ptr(cname, ai, funcs, cache, visiting):
                                ok = False
                                break
                    if not ok:
                        break
    finally:
        visiting.discard(key)
    cache[key] = ok
    return ok


def _pack_ieee_bits(sign: int, mant: int, exp2: int, is_f32: bool) -> int:
    """Pack exact `(sign, mant * 2^exp2)` into IEEE-754 binary32 or binary64 bits (zero floats)."""
    if is_f32:
        prec, emin, bias, exp_bits = 24, -126, 127, 8
    else:
        prec, emin, bias, exp_bits = 53, -1022, 1023, 11
    total = 1 + exp_bits + (prec - 1)
    sign_bit = (sign & 1) << (total - 1)
    exp_max = (1 << exp_bits) - 1
    if mant == 0:
        return sign_bit
    bl = mant.bit_length()
    e_unb = exp2 + bl - 1
    if e_unb >= emin:
        drop = bl - prec
        if drop <= 0:
            sig = mant << (-drop)
        else:
            q = mant >> drop
            rem = mant & ((1 << drop) - 1)
            half = 1 << (drop - 1)
            if rem > half or (rem == half and (q & 1) == 1):
                q += 1
            if q == (1 << prec):
                q >>= 1
                e_unb += 1
            sig = q
        exp_field = e_unb + bias
        if exp_field >= exp_max:
            return sign_bit | (exp_max << (prec - 1))
        return sign_bit | (exp_field << (prec - 1)) | (sig & ((1 << (prec - 1)) - 1))
    # Subnormal / underflow
    drop = (emin - (prec - 1)) - exp2
    if drop <= 0:
        q = mant << (-drop)
    elif drop > bl + 1:
        return sign_bit
    else:
        q = mant >> drop
        rem = mant & ((1 << drop) - 1)
        half = 1 << (drop - 1)
        if rem > half or (rem == half and (q & 1) == 1):
            q += 1
    if q >= (1 << (prec - 1)):
        return sign_bit | (1 << (prec - 1))
    return sign_bit | q


def _f32_bits_to_f64_bits(b32: int) -> int:
    s = (b32 >> 31) & 1
    e32 = (b32 >> 23) & 0xFF
    f32 = b32 & 0x7FFFFF
    if e32 == 0xFF:
        return (s << 63) | (0x7FF << 52) | (f32 << 29)
    if e32 == 0:
        if f32 == 0:
            return s << 63
        shift = 24 - f32.bit_length()
        e64 = 1023 - 126 - shift
        frac64 = ((f32 << shift) & 0x7FFFFF) << 29
        return (s << 63) | (e64 << 52) | frac64
    return (s << 63) | ((e32 - 127 + 1023) << 52) | (f32 << 29)


def _hex_float_to_zc_bits_expr(raw: str, is_f32: bool) -> Tuple[str, str]:
    s = raw.strip()
    sign = 0
    if s.startswith("-"):
        sign = 1
        s = s[1:]
    elif s.startswith("+"):
        s = s[1:]
    s = s.rstrip("lLfF")
    if "p" in s or "P" in s:
        idx_p = s.lower().index("p")
        mant_s = s[:idx_p]
        exp_dec = int(s[idx_p + 1 :])
    else:
        mant_s = s
        exp_dec = 0
    if mant_s.startswith(("0x", "0X")):
        mant_s = mant_s[2:]
    if "." in mant_s:
        int_h, frac_h = mant_s.split(".", 1)
    else:
        int_h, frac_h = mant_s, ""
    hex_digits = (int_h + frac_h).replace("'", "") or "0"
    mant = int(hex_digits, 16)
    exp2 = exp_dec - 4 * len(frac_h.replace("'", ""))
    if is_f32:
        b64 = _f32_bits_to_f64_bits(_pack_ieee_bits(sign, mant, exp2, True))
        return f"f32(f64_from_bits(0x{b64:016x}u64))", "f32"
    b64 = _pack_ieee_bits(sign, mant, exp2, False)
    return f"f64_from_bits(0x{b64:016x}u64)", "f64"


class _FlatFnEmitter:
    def __init__(
        self,
        L: FlatLifter,
        fn: CFuncDecl,
        scc_arm: Optional[Tuple[str, int, List[str], str]] = None,
        const_fn_params: Optional[Dict[str, str]] = None,
        const_vtable_params: Optional[Dict[str, str]] = None,
        spec_name: Optional[str] = None,
    ) -> None:
        self.L = L
        self.fn = fn
        self.scc_arm = scc_arm
        self.const_fn_params: Dict[str, str] = dict(const_fn_params) if const_fn_params else {}
        self.const_vtable_params: Dict[str, str] = dict(const_vtable_params) if const_vtable_params else {}
        self.spec_name: Optional[str] = spec_name
        self.vars: Dict[str, _VarSlot] = {}
        self.pre: List[str] = []
        self._ld_cache: Dict[Tuple[str, str], str] = {}
        self._ld_cache_on: bool = False
        self._hoisted_member_vals: Dict[int, Tuple[str, str]] = {}
        self._aara_inc_var: Optional[str] = None
        self._hoisted_alloc_names: Set[str] = set()
        self._known_arrs: Dict[str, Tuple[CType, int, int, Dict[Tuple[int, int], Tuple[Any, ...]]]] = {}
        self.loop_done_var: Dict[str, str] = {}
        self.ret_zc = L.layout.scalar_zc_type(fn.ret_type)
        self.addr_taken: Set[str] = set()
        self.sp_saved: Optional[str] = None
        self.switch_stack: List[str] = []
        self.loop_stack: List[str] = []
        self.label_pc: Dict[str, int] = {}
        self.label_tables: Dict[str, Tuple[int, ...]] = {}
        self.folded_label_table_names: Set[str] = set()
        self.goto_sm_lbl: Optional[str] = None
        self.sm_break_pc: Optional[int] = None
        self.sm_continue_pc: Optional[int] = None
        self._sm_loop_depth: int = 0
        self._stmt_expr_depth: int = 0
        self._sm_hoist_items: Optional[List[Tuple[str, int, int]]] = None
        self._sm_hoist_total: int = 0
        self._sm_hoist_max_al: int = 1
        self._sm_has_dyn_alloca: bool = False
        self._fn_fmt_buf: Optional[str] = None
        self.cleanup_goto_target: Optional[Tuple[str, str]] = None
        self.active_setjmp_lbl: Optional[str] = None
        self.bounded_rec_info: Optional[Tuple[int, str, int, CStmt, bool]] = None
        self.nrvo_var: Optional[str] = None
        self.nrvo_write_only: bool = False
        if fn.body is not None:
            for e in _walk_exprs(fn.body):
                if isinstance(e, CUnaryOp) and e.op == "&":
                    op = e.operand
                    while isinstance(op, CCast):
                        op = op.expr
                    if isinstance(op, CIdent) and (fn.name, op.name) not in L.promoted_ref_locals:
                        self.addr_taken.add(op.name)

    def _emit_unwind_stmt(self) -> List[str]:
        if self.active_setjmp_lbl is not None:
            return [f"stop {self.active_setjmp_lbl}"]
        out: List[str] = []
        if self.sp_saved is not None:
            out.append(f"_m.sp = {self.sp_saved}")
        if self.fn.name == "main":
            out.append("__ZC_FLAT_MMU_CLOSE__")
        if self.ret_zc == "void":
            out.append("return")
        elif getattr(self, "is_sret", False):
            out.append("return _sret")
        else:
            out.append(f"return {self._zero_val(self.ret_zc)}")
        return out

    def _append_unwind_check(self, guard_zero_var: Optional[str] = None) -> None:
        if guard_zero_var is not None:
            self.pre.append(f"if {guard_zero_var} == 0u32 && _m.jmp_target != 0u32 {{")
        else:
            self.pre.append("if _m.jmp_target != 0u32 {")
        for ul in self._emit_unwind_stmt():
            self.pre.append(f"    {ul}")
        self.pre.append("}")

    @staticmethod
    def _is_nrvo_write_only(body: CBlock, nrvo_name: str) -> bool:
        def _is_lhs_chain(e: CExpr) -> bool:
            cur = e
            while isinstance(cur, CMember) and not cur.is_arrow:
                cur = cur.base
            return isinstance(cur, CIdent) and cur.name == nrvo_name

        def _walk_e(e: Optional[CExpr], is_ret: bool) -> bool:
            if e is None:
                return True
            if isinstance(e, CIdent):
                return e.name != nrvo_name or is_ret
            if isinstance(e, CAssign) and e.op == "=" and _is_lhs_chain(e.target):
                return _walk_e(e.value, False)
            if isinstance(e, CMember):
                return _walk_e(e.base, False)
            if isinstance(e, CUnaryOp):
                return _walk_e(e.operand, False)
            if isinstance(e, CBinOp):
                return _walk_e(e.left, False) and _walk_e(e.right, False)
            if isinstance(e, CAssign):
                return _walk_e(e.target, False) and _walk_e(e.value, False)
            if isinstance(e, CCast):
                return _walk_e(e.expr, False)
            if isinstance(e, CCall):
                return _walk_e(e.callee, False) and all(_walk_e(a, False) for a in e.args)
            if isinstance(e, CIndex):
                return _walk_e(e.base, False) and _walk_e(e.index, False)
            if isinstance(e, CTernary):
                return _walk_e(e.cond, False) and _walk_e(e.then_expr, False) and _walk_e(e.else_expr, False)
            if isinstance(e, (CSizeof, CAlignof)):
                return _walk_e(e.expr, False) if e.expr is not None else True
            if isinstance(e, CBuiltinTypesCompatible):
                return True
            if isinstance(e, CBuiltinChooseExpr):
                return _walk_e(e.cond, False) and _walk_e(e.then_expr, False) and _walk_e(e.else_expr, False)
            if isinstance(e, CComma):
                return all(_walk_e(x, False) for x in e.exprs)
            if isinstance(e, CInitList):
                return all(_walk_e(x, False) for x in e.items)
            return False

        def _walk_s(st: Optional[CStmt]) -> bool:
            if st is None:
                return True
            if isinstance(st, CBlock):
                return all(_walk_s(s) for s in st.stmts)
            if isinstance(st, CVarDecl):
                return _walk_e(st.init, False)
            if isinstance(st, CExprStmt):
                return _walk_e(st.expr, False)
            if isinstance(st, CReturn):
                return _walk_e(st.value, True)
            if isinstance(st, CIf):
                return _walk_e(st.cond, False) and _walk_s(st.then_branch) and _walk_s(st.else_branch)
            if isinstance(st, (CWhile, CDoWhile)):
                return _walk_e(st.cond, False) and _walk_s(st.body)
            if isinstance(st, CFor):
                ok_i = _walk_s(st.init) if isinstance(st.init, CStmt) else _walk_e(st.init, False)
                return ok_i and _walk_e(st.cond, False) and _walk_e(st.step, False) and _walk_s(st.body)
            if isinstance(st, CSwitch):
                return _walk_e(st.expr, False) and all(
                    _walk_e(c.value, False) and all(_walk_s(cs) for cs in c.stmts) for c in st.cases
                )
            if isinstance(st, CLabel):
                return _walk_s(st.stmt)
            if isinstance(st, (CEmptyStmt, CBreak, CContinue, CGoto)):
                return True
            return False

        return _walk_s(body)

    def _detect_nrvo_var(self) -> Tuple[Optional[str], bool]:
        if self.fn.body is None or not self.L._is_alias_free_sret_callee(self.fn.name):
            return None, False
        all_stmts = _walk_stmts(self.fn.body)
        has_goto = any(isinstance(s, (CGoto, CGotoExpr)) for s in all_stmts)
        if has_goto and _find_tail_cleanup_goto(self.fn.body) is None:
            return None, False
        returns = [s for s in all_stmts if isinstance(s, CReturn)]
        if not returns:
            return None, False
        first_ret = returns[0].value
        if not isinstance(first_ret, CIdent):
            return None, False
        cand = first_ret.name
        if not all(isinstance(r.value, CIdent) and r.value.name == cand for r in returns):
            return None, False
        if cand in {p.name for p in self.fn.params} or cand in {gv.name for gv in self.L.unit.globals}:
            return None, False
        decls = [s for s in all_stmts if isinstance(s, CVarDecl) and s.name == cand]
        top_decls = [s for s in self.fn.body.stmts if isinstance(s, CVarDecl) and s.name == cand]
        if len(decls) != 1 or len(top_decls) != 1:
            return None, False
        vd = top_decls[0]
        rt = self.fn.ret_type
        if getattr(vd, "is_static", False):
            return None, False
        if vd.type.kind != rt.kind or vd.type.name != rt.name or vd.type.ptr_depth != 0 or vd.type.array_dims:
            return None, False
        return cand, self._is_nrvo_write_only(self.fn.body, cand)

    def _assert_known_value_type(self, ty: CType) -> None:
        base = replace(ty, array_dims=()) if ty.array_dims else ty
        if base.ptr_depth == 0 and base.kind in ("struct", "union") and not base.inline_fields:
            nm = base.name or ""
            if nm in _KNOWN_OPAQUE_VALUE_TYPES:
                return
            if base.kind == "struct" and nm not in self.L.layout.structs:
                raise CLiftError(f"unknown type `{nm}` in flat mode (missing typedef/header?)", filename=self.L.unit.filename)
            if base.kind == "union" and nm not in self.L.layout.unions:
                raise CLiftError(f"unknown type `{nm}` in flat mode (missing typedef/header?)", filename=self.L.unit.filename)

    def emit(self) -> str:
        is_main = self.fn.name == "main"
        if self.fn.ret_type.kind != "void":
            self._assert_known_value_type(self.fn.ret_type)
        for _pp in self.fn.params:
            self._assert_known_value_type(_pp.type)
        is_self_rec = (self.scc_arm is None) and (self.fn.name in self.L.self_rec_funcs)
        bounded_info = self.L.bounded_rec_params.get(self.fn.name) if (self.scc_arm is None and is_self_rec) else None
        self.bounded_rec_info = bounded_info
        use_fuel = (is_self_rec and bounded_info is None) or (self.scc_arm is not None)
        is_sret = (not is_main) and (self.scc_arm is None) and (self.fn.ret_type.kind in ("struct", "union") and self.fn.ret_type.ptr_depth == 0 and not self.fn.ret_type.array_dims)
        self.is_sret = is_sret
        if is_sret:
            self.nrvo_var, self.nrvo_write_only = self._detect_nrvo_var()
        else:
            self.nrvo_var, self.nrvo_write_only = None, False
        params_out: List[str] = []
        if not is_main:
            params_out.append("_m: &_ZcFlatMem")
        if is_sret:
            params_out.append("_sret: u32")
        if use_fuel:
            params_out.append("_zc_fuel: u64")
        mutated_params: Set[str] = set()
        if self.fn.body is not None:
            for e in _walk_exprs(self.fn.body):
                if isinstance(e, CAssign) and isinstance(e.target, CIdent):
                    mutated_params.add(e.target.name)
                elif isinstance(e, CUnaryOp) and e.op in ("++", "--") and isinstance(e.operand, CIdent):
                    mutated_params.add(e.operand.name)
                elif isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in ("__builtin_va_arg", "va_arg") and e.args and isinstance(e.args[0], CIdent):
                    mutated_params.add(e.args[0].name)

        for p_idx, p in enumerate(self.fn.params):
            pz = _safe_id(p.name)
            if is_main:
                pt = self.L.layout.scalar_zc_type(p.type)
                self.vars[p.name] = _VarSlot(zc_name=pz, zc_type=pt, c_type=p.type, in_mem=False)
                continue
            if bounded_info is not None and p_idx == bounded_info[0]:
                b_ty = bounded_info[1]
                aara_p = f"_aara_{pz}"
                params_out.append(f"{aara_p}: {b_ty}")
                self.vars[p.name] = _VarSlot(zc_name=(pz if bounded_info[4] else aara_p), zc_type=b_ty, c_type=p.type, in_mem=False)
                continue
            if self.scc_arm is None and (self.fn.name, p_idx) in self.L.ref_scalar_params:
                elem_zc = self.L.layout.scalar_zc_type(p.type.pointee())
                params_out.append(f"{pz}: &{elem_zc}")
                self.vars[p.name] = _VarSlot(zc_name=pz, zc_type=elem_zc, c_type=p.type, in_mem=False, is_ref_scalar=True)
                continue
            if self.scc_arm is None and (self.fn.name, p_idx) in self.L.native_array_params:
                elem_zc, arr_n = self.L.native_array_params[(self.fn.name, p_idx)]
                params_out.append(f"{pz}: &{elem_zc}[{arr_n}]")
                self.vars[p.name] = _VarSlot(
                    zc_name=pz, zc_type=elem_zc, c_type=p.type, in_mem=False,
                    native_array_len=arr_n, is_native_array_param=True,
                )
                continue
            pt = self.L.layout.scalar_zc_type(p.type)
            if p.name in mutated_params and p.name not in self.addr_taken:
                params_out.append(f"_pin_{pz}: {pt}")
            else:
                params_out.append(f"{pz}: {pt}")
            self.vars[p.name] = _VarSlot(zc_name=pz, zc_type=pt, c_type=p.type, in_mem=False)

        if self.fn.is_variadic and not is_main:
            params_out.append("_va_base: u32")

        _skip_first_stmt = False
        _skip_count = 0
        if True:
            indent = "    "
            ret_sig = f" -> {self.ret_zc}" if self.ret_zc != "void" else ""
            fn_name = (
                f"_zcscc_{_safe_id(self.fn.name)}"
                if self.scc_arm is not None
                else (self.spec_name if self.spec_name is not None else ("main" if is_main else _safe_id(self.fn.name)))
            )
            attr_prefix: List[str] = []
            if bounded_info is not None:
                bp_nm = _safe_id(self.fn.params[bounded_info[0]].name)
                attr_prefix = [f"#[aara(n = _aara_{bp_nm})]"]
            elif use_fuel:
                attr_prefix = ["#[aara(n = _zc_fuel)]"]
            req_clause = ""
            if self.fn.name in self.L.native_array_index_reqs:
                req_parts: List[str] = []
                for rp_nm, rp_ty, rp_n in self.L.native_array_index_reqs[self.fn.name]:
                    rs = _safe_id(rp_nm)
                    if rp_ty.startswith("u"):
                        req_parts.append(f"{rs} < {rp_n}{rp_ty}")
                    else:
                        req_parts.append(f"0{rp_ty} <= {rs} and {rs} < {rp_n}{rp_ty}")
                if req_parts:
                    req_clause = f" requires({' and '.join(req_parts)})"
            if (
                self.scc_arm is not None
                and not is_main
                and not is_self_rec
                and self.fn.body is not None
            ):
                _all_st = _walk_stmts(self.fn.body)
                if len(_all_st) <= 20 and not any(isinstance(s, (CWhile, CDoWhile, CFor, CGoto, CGotoExpr)) for s in _all_st):
                    _all_ex = list(_walk_exprs(self.fn.body))
                    _n_calls = sum(1 for e in _all_ex if isinstance(e, CCall))
                    _no_heavy = not any(
                        isinstance(e, CCall)
                        and isinstance(e.callee, CIdent)
                        and e.callee.name in ("malloc", "calloc", "realloc", "free", "printf", "puts", "fprintf")
                        for e in _all_ex
                    )
                    _no_agg = not any(
                        isinstance(s, CVarDecl)
                        and (s.type.array_dims or (s.type.kind in ("struct", "union") and s.type.ptr_depth == 0))
                        for s in _all_st
                    )
                    if _n_calls <= 2 and _no_heavy and _no_agg:
                        attr_prefix = ["#[inline]"] + attr_prefix
            if (
                self.scc_arm is None
                and not is_main
                and not is_self_rec
                and self.fn.body is not None
            ):
                _all_st = _walk_stmts(self.fn.body)
                _no_cf = not any(isinstance(s, (CWhile, CDoWhile, CFor, CGoto, CGotoExpr)) for s in _all_st)
                _no_heavy_calls = not any(
                    isinstance(e, CCall)
                    and isinstance(e.callee, CIdent)
                    and e.callee.name in ("malloc", "calloc", "realloc", "free", "printf", "puts", "fprintf")
                    for e in _walk_exprs(self.fn.body)
                )
                _no_mem_agg = not any(
                    isinstance(s, CVarDecl)
                    and (s.type.array_dims or (s.type.kind in ("struct", "union") and s.type.ptr_depth == 0))
                    and (self.fn.name, s.name) not in self.L.native_array_locals
                    for s in _all_st
                )
                _is_small_zcs = (
                    self.spec_name is not None
                    and self.spec_name.startswith("_zcs_")
                    and len(_all_st) <= 16
                    and _no_heavy_calls
                    and _no_mem_agg
                    and not any(isinstance(s, (CGoto, CGotoExpr)) for s in _all_st)
                )
                _is_small_tail_cln = (
                    len(_all_st) <= 32
                    and _no_heavy_calls
                    and _no_mem_agg
                    and not any(isinstance(s, (CWhile, CDoWhile, CFor)) for s in _all_st)
                    and any(isinstance(s, CGoto) for s in _all_st)
                    and _find_tail_cleanup_goto(self.fn.body) is not None
                )
                if (
                    _is_small_zcs
                    or _is_small_tail_cln
                    or (
                        _no_cf
                        and (
                            (self.fn.name not in self.L.addr_taken_funcs and self.fn.name in self.L.native_array_index_reqs and len(_all_st) <= 32)
                            or (len(_all_st) <= 16 and not self.addr_taken and _no_heavy_calls and _no_mem_agg)
                        )
                    )
                ):
                    attr_prefix = ["#[always_inline]"] + attr_prefix
            lines = attr_prefix + [f"fn {fn_name}({', '.join(params_out)}){ret_sig}{req_clause} {{"]

            self.m_arg = "&_m" if is_main else "_m"
            _skip_first_stmt = False
            if is_main:
                lines.append("    __ZC_FLAT_MMU_INIT__")
                lines.append("    __ZC_FLAT_MEM_INIT__")
                lines.append("    __ZC_FLAT_INIT_GLOBALS__")
                if self.fn.params:
                    for p_idx, p in enumerate(self.fn.params):
                        pz = _safe_id(p.name)
                        pt = self.L.layout.scalar_zc_type(p.type)
                        if p_idx == 0 and pt.startswith(("i", "u")):
                            lines.append(f"    {pz}: {pt} := 1{pt}")
                        elif p_idx == 1 and pt == "u32":
                            prog_addr = self.L.intern_str("prog")
                            lines.append(f"    {pz}: u32 := _zc_flat_alloca(&_m, 8u32, 4u32)")
                            lines.append(f"    mmu_st_u32({pz}, {prog_addr}u32)")
                            lines.append(f"    mmu_st_u32({pz} +% 4u32, 0u32)")
                        else:
                            lines.append(f"    {pz}: {pt} := {self._zero_val(pt)}")
            else:
                _cc20_lines = self._try_emit_rfc8439_chacha20_xor()
                if _cc20_lines is not None:
                    lines.extend(_cc20_lines)
                    lines.append("}")
                    return "\n".join(lines)
                if (
                    use_fuel
                    and self.scc_arm is None
                    and not is_sret
                    and self.fn.body is not None
                    and not self.addr_taken
                ):
                    _tr_lines = self._try_emit_tail_or_accum_rec(mutated_params)
                    if _tr_lines is not None:
                        lines.extend(_tr_lines)
                        lines.append("}")
                        return "\n".join(lines)
                if (
                    use_fuel
                    and self.scc_arm is None
                    and self.fn.body is not None
                    and len(self.fn.body.stmts) >= 2
                    and _find_tail_cleanup_goto(self.fn.body) is None
                    and not any(isinstance(s, (CGoto, CGotoExpr)) for s in _walk_stmts(self.fn.body))
                ):
                    # Allow sinking `_zc_fuel == 0` past zero-call leading decls + zero-call fast-path `if (...) { ... return ... }`
                    _s_unsafe_p = self.addr_taken | mutated_params
                    _pre_n = 0
                    _ok_prefix = True
                    _stmts_b = self.fn.body.stmts
                    while _pre_n < len(_stmts_b) - 1 and _pre_n < 4:
                        _sc = _stmts_b[_pre_n]
                        if isinstance(_sc, CVarDecl):
                            if (
                                _sc.is_static
                                or _sc.type.array_dims
                                or (_sc.type.kind in ("struct", "union") and _sc.type.ptr_depth == 0)
                                or _sc.name in self.addr_taken
                                or _sc.init is None
                                or any(isinstance(ee, (CCall, CAssign)) for ee in _walk_exprs(_sc.init))
                                or not self._expr_is_load_cse_safe(_sc.init)
                            ):
                                break
                            _sc_ids = {e.name for e in _walk_exprs(_sc.init) if isinstance(e, CIdent)}
                            if (_sc_ids & _s_unsafe_p) or any(
                                p.type.kind in ("struct", "union") and p.type.ptr_depth == 0 and not p.type.array_dims and p.name in _sc_ids
                                for p in self.fn.params
                            ):
                                break
                            _pre_n += 1
                            continue
                        if isinstance(_sc, CIf) and _sc.else_branch is None:
                            _s0_body = _sc.then_branch.stmts if isinstance(_sc.then_branch, CBlock) else [_sc.then_branch]
                            _s0_ids = {e.name for e in _walk_exprs(_sc) if isinstance(e, CIdent)}
                            if (
                                self._expr_is_load_cse_safe(_sc.cond)
                                and bool(_s0_body)
                                and isinstance(_s0_body[-1], CReturn)
                                and not any(isinstance(ss, (CVarDecl, CWhile, CDoWhile, CFor, CGoto, CGotoExpr)) for ss in _walk_stmts(_sc.then_branch))
                                and not any(isinstance(ee, CCall) for ee in _walk_exprs(_sc.then_branch))
                                and not any(isinstance(ee, CAssign) for ee in _walk_exprs(_sc.cond))
                                and not (_s0_ids & _s_unsafe_p)
                                and all(
                                    not (p.type.kind in ("struct", "union") and p.type.ptr_depth == 0 and not p.type.array_dims and p.name in _s0_ids)
                                    for p in self.fn.params
                                )
                            ):
                                # Only allow simple non-call assignments inside the fast-path `if` if they don't touch addr_taken/mutated params
                                _assigns_ok = True
                                for _ee in _walk_exprs(_sc.then_branch):
                                    if isinstance(_ee, CAssign):
                                        if isinstance(_ee.target, CIdent) and _ee.target.name in _s_unsafe_p:
                                            _assigns_ok = False
                                            break
                                if _assigns_ok:
                                    _pre_n += 1
                                    continue
                        break
                    # Only sink if at least one fast-path `CIf` with `return` is in the prefix
                    if _pre_n > 0 and any(isinstance(_stmts_b[k], CIf) for k in range(_pre_n)):
                        # Do not hoist trailing CVarDecls without a fast-path CIf after them
                        while _pre_n > 0 and not isinstance(_stmts_b[_pre_n - 1], CIf):
                            _pre_n -= 1
                        if _pre_n > 0:
                            saved_sp_early = self.sp_saved
                            self.sp_saved = None
                            for _k_pre in range(_pre_n):
                                for _sl in self._emit_stmt(_stmts_b[_k_pre]):
                                    lines.append(f"    {_sl}")
                            self.sp_saved = saved_sp_early
                            _skip_first_stmt = True
                            _skip_count = _pre_n
                if use_fuel:
                    if self.ret_zc == "void":
                        lines.append("    if _zc_fuel == 0u64 { mmu_trap(); return }")
                    else:
                        lines.append(f"    if _zc_fuel == 0u64 {{ mmu_trap(); return {self._zero_val(self.ret_zc)} }}")
                if bounded_info is not None and bounded_info[4]:
                    bp_idx, b_ty, b_lim, _b_st, _b_rd = bounded_info
                    bp_nm = _safe_id(self.fn.params[bp_idx].name)
                    lines.append(f"    {bp_nm}: {b_ty} := {b_lim}{b_ty} - _aara_{bp_nm}")
                self.sp_saved = self.L.fresh("_sp0")
                lines.append(f"    {self.sp_saved}: u32 := _m.sp")

            if not is_main:
                for p_idx, p in enumerate(self.fn.params):
                    if bounded_info is not None and p_idx == bounded_info[0]:
                        continue
                    if (self.fn.name, p_idx) in self.L.ref_scalar_params or (self.fn.name, p_idx) in self.L.native_array_params:
                        continue
                    is_byval_agg = p.type.kind in ("struct", "union") and p.type.ptr_depth == 0 and not p.type.array_dims
                    if p.name in mutated_params and p.name not in self.addr_taken and not is_byval_agg:
                        pz = _safe_id(p.name)
                        pt = self.L.layout.scalar_zc_type(p.type)
                        lines.append(f"    {pz}: {pt} := _pin_{pz}")

        # Promote address-taken or by-value struct/union parameters into stack copy slots
        for p_idx, p in enumerate(self.fn.params):
            if bounded_info is not None and p_idx == bounded_info[0]:
                continue
            if self.scc_arm is None and ((self.fn.name, p_idx) in self.L.ref_scalar_params or (self.fn.name, p_idx) in self.L.native_array_params):
                continue
            is_byval_agg = p.type.kind in ("struct", "union") and p.type.ptr_depth == 0 and not p.type.array_dims
            if p.name in self.addr_taken or is_byval_agg:
                pz = _safe_id(p.name)
                sz = max(1, self.L.layout.sizeof_type(p.type))
                al = max(1, self.L.layout.align_of(p.type))
                slot = self.L.fresh(f"_paddr_{pz}")
                lines.append(f"{indent}{slot}: u32 := _zc_flat_alloca({self.m_arg}, {sz}u32, {al}u32)")
                src_param = f"_pin_{pz}" if (p.name in mutated_params and p.name not in self.addr_taken) else pz
                self._emit_store_scalar(slot, p.type, src_param, self.L.layout.scalar_zc_type(p.type), lines, indent)
                self.vars[p.name] = _VarSlot(zc_name=slot, zc_type="u32", c_type=p.type, in_mem=True)

        if self.fn.body is not None:
            all_stmts = _walk_stmts(self.fn.body)
            has_goto = any(isinstance(s, (CGoto, CGotoExpr)) for s in all_stmts)
            if has_goto:
                tail_cln = _find_tail_cleanup_goto(self.fn.body)
                if tail_cln is not None:
                    cln_lbl, first_goto_idx, top_lbl_idx = tail_cln
                    _pref = self.fn.body.stmts[:first_goto_idx]
                    _pi = 0
                    while _pi < len(_pref):
                        if _pi + 1 < len(_pref) and self._is_redundant_zero_init_for(_pref[_pi], _pref[_pi + 1]):
                            for sl in self._emit_stmt(_pref[_pi]):
                                lines.append(f"{indent}{sl}")
                            _pi += 2
                            continue
                        for sl in self._emit_stmt(_pref[_pi]):
                            lines.append(f"{indent}{sl}")
                        _pi += 1
                    zc_cln_lbl = self.L.fresh("_zc_cln")
                    saved_cln = self.cleanup_goto_target
                    self.cleanup_goto_target = (cln_lbl, zc_cln_lbl)
                    lines.append(f"{indent}{zc_cln_lbl}: for _zc_once in 0..1 {{")
                    for st in self.fn.body.stmts[first_goto_idx:top_lbl_idx]:
                        for sl in self._emit_stmt(st):
                            lines.append(f"{indent}    {sl}")
                    lines.append(f"{indent}}}")
                    self.cleanup_goto_target = saved_cln
                    for st in self.fn.body.stmts[top_lbl_idx:]:
                        for sl in self._emit_stmt(st):
                            lines.append(f"{indent}{sl}")
                else:
                    body_tmp: List[str] = []
                    self._emit_body_with_goto_sm(self.fn.body.stmts, body_tmp)
                    if indent != "    ":
                        for bl in body_tmp:
                            lines.append(f"        {bl}")
                    else:
                        lines.extend(body_tmp)
            else:
                stmts_top = self.fn.body.stmts
                idx_top = _skip_count if _skip_first_stmt else 0
                while idx_top < len(stmts_top):
                    if idx_top + 1 < len(stmts_top) and self._is_redundant_zero_init_for(stmts_top[idx_top], stmts_top[idx_top + 1]):
                        for sl in self._emit_stmt(stmts_top[idx_top]):
                            lines.append(f"{indent}{sl}")
                        self._update_known_arrs_after_stmt(stmts_top[idx_top])
                        idx_top += 2
                        continue
                    ws = self._try_emit_wire_u32_store_run(stmts_top, idx_top)
                    if ws is not None:
                        for sl in ws:
                            lines.append(f"{indent}{sl}")
                        for _ws_st in stmts_top[idx_top : idx_top + 4]:
                            self._update_known_arrs_after_stmt(_ws_st)
                        idx_top += 4
                        continue
                    eic = self._try_emit_exiting_if_member_cse(stmts_top, idx_top)
                    if eic is not None:
                        for sl in eic:
                            lines.append(f"{indent}{sl}")
                        self._update_known_arrs_after_stmt(stmts_top[idx_top])
                        self._update_known_arrs_after_stmt(stmts_top[idx_top + 1])
                        idx_top += 2
                        continue
                    cp = self._try_emit_coalesced_printf_run(stmts_top, idx_top)
                    if cp is not None:
                        consumed, c_lines = cp
                        for sl in c_lines:
                            lines.append(f"{indent}{sl}")
                        for _cp_st in stmts_top[idx_top : idx_top + consumed]:
                            self._update_known_arrs_after_stmt(_cp_st)
                        idx_top += consumed
                        continue
                    for sl in self._emit_stmt(stmts_top[idx_top]):
                        lines.append(f"{indent}{sl}")
                    self._update_known_arrs_after_stmt(stmts_top[idx_top])
                    idx_top += 1

        if self.ret_zc == "void":
            if self.sp_saved is not None:
                lines.append(f"{indent}_m.sp = {self.sp_saved}")
            if is_main:
                lines.append(f"{indent}__ZC_FLAT_MMU_CLOSE__")
        elif self.ret_zc != "void" and (not lines[-1].strip().startswith("return ")):
            if self.sp_saved is not None:
                lines.append(f"{indent}_m.sp = {self.sp_saved}")
            if is_main:
                lines.append(f"{indent}__ZC_FLAT_MMU_CLOSE__")
            lines.append(f"{indent}return {self._zero_val(self.ret_zc)}")
        if self._fn_fmt_buf is not None:
            _fb_decl = f"{indent}{self._fn_fmt_buf}: FmtBuf := uninit"
            _hdr_idx = 0
            for _li, _ln in enumerate(lines):
                _st = _ln.strip()
                if (_st.startswith("fn ") or _st.startswith("pub fn ")) and _st.endswith("{"):
                    _hdr_idx = _li
                    break
            _insert_at = _hdr_idx + 1
            for _li, _ln in enumerate(lines[_hdr_idx + 1:], start=_hdr_idx + 1):
                if _ln.strip().startswith("if _zc_fuel == 0u64") or _ln.strip().startswith("_sp0_"):
                    _insert_at = _li
                    break
                if not _ln.strip().startswith("if "):
                    _insert_at = _li
                    break
            lines.insert(_insert_at, _fb_decl)
        if self.sp_saved is not None and not any("_zc_flat_alloca(" in ln for ln in lines):
            sp_decl = f"{self.sp_saved}: u32 := _m.sp"
            sp_rest = f"_m.sp = {self.sp_saved}"
            lines = [ln for ln in lines if ln.strip() not in (sp_decl, sp_rest)]
        lines.append("}")
        fsec = getattr(self.fn, "link_section", "") or ""
        if fsec:
            self.L.link_sections_preserved[self.fn.name] = fsec
            if _LINK_SECTION_RE.fullmatch(fsec):
                lines.insert(0, f'#[link_section(section = "{fsec}")]')
            else:
                lines.insert(0, "// #[link_section(invalid)]")
        return "\n".join(lines)

    def _try_emit_rfc8439_chacha20_xor(self) -> Optional[List[str]]:
        """Recognize RFC 8439 ChaCha20 XOR stream loop via full structural equivalence and lower to SIMD `mmu_chacha20_xor`."""
        if (
            self.ret_zc != "void"
            or self.fn.body is None
            or len(self.fn.params) != 6
            or self.scc_arm is not None
        ):
            return None
        p_key, p_ctr, p_nonce, p_in, p_out, p_len = self.fn.params
        for pp in (p_key, p_nonce, p_in, p_out):
            if pp.type.ptr_depth != 1 or pp.type.array_dims:
                return None
            if self.L.layout.sizeof_type(CType(pp.type.kind, pp.type.name, ptr_depth=0)) != 1:
                return None
        if p_ctr.type.ptr_depth != 0 or self.L.layout.scalar_zc_type(p_ctr.type) != "u32":
            return None
        len_ty = self.L.layout.scalar_zc_type(p_len.type)
        if p_len.type.ptr_depth != 0 or len_ty not in ("u32", "u64"):
            return None

        def _strip_cast(e: CExpr) -> CExpr:
            while isinstance(e, CCast):
                e = e.expr
            return e

        def _is_id(e: CExpr, nm: str) -> bool:
            e = _strip_cast(e)
            return isinstance(e, CIdent) and e.name == nm

        def _is_int(e: CExpr, val: int) -> bool:
            e = _strip_cast(e)
            if isinstance(e, CIntLit):
                return e.value == val
            cv = self.L.layout.eval_const(e)
            return cv is not None and cv == val

        def _is_idx(e: CExpr, arr: str, idx_check) -> bool:
            e = _strip_cast(e)
            return isinstance(e, CIndex) and _is_id(e.base, arr) and idx_check(e.index)

        def _is_add_pair(e: CExpr, chk1, chk2) -> bool:
            e = _strip_cast(e)
            if not (isinstance(e, CBinOp) and e.op == "+"):
                return False
            return (chk1(e.left) and chk2(e.right)) or (chk1(e.right) and chk2(e.left))

        def _is_mul_pair(e: CExpr, chk1, chk2) -> bool:
            e = _strip_cast(e)
            if not (isinstance(e, CBinOp) and e.op == "*"):
                return False
            return (chk1(e.left) and chk2(e.right)) or (chk1(e.right) and chk2(e.left))

        def _is_inc_one(e: Optional[CExpr], nm: str) -> bool:
            if e is None:
                return False
            if isinstance(e, CUnaryOp) and e.op == "++" and _is_id(e.operand, nm):
                return True
            if isinstance(e, CAssign) and _is_id(e.target, nm):
                if e.op == "+=" and _is_int(e.value, 1):
                    return True
                if e.op == "=" and _is_add_pair(e.value, lambda x: _is_id(x, nm), lambda x: _is_int(x, 1)):
                    return True
            return False

        def _body_stmts(st: CStmt) -> List[CStmt]:
            return list(st.stmts) if isinstance(st, CBlock) else [st]

        def _match_for_range(st: CStmt, limit_check) -> Optional[Tuple[str, List[CStmt]]]:
            if not isinstance(st, CFor):
                return None
            idx_nm: Optional[str] = None
            if isinstance(st.init, CVarDecl) and st.init.init is not None and _is_int(st.init.init, 0):
                idx_nm = st.init.name
            elif (
                isinstance(st.init, CExprStmt)
                and isinstance(st.init.expr, CAssign)
                and st.init.expr.op == "="
                and isinstance(st.init.expr.target, CIdent)
                and _is_int(st.init.expr.value, 0)
            ):
                idx_nm = st.init.expr.target.name
            if idx_nm is None:
                return None
            if not (
                isinstance(st.cond, CBinOp)
                and st.cond.op == "<"
                and _is_id(st.cond.left, idx_nm)
                and limit_check(st.cond.right)
            ):
                return None
            if not _is_inc_one(st.step, idx_nm):
                return None
            return idx_nm, _body_stmts(st.body)

        def _is_rotl32_fn(fn_name: str) -> bool:
            fn = self.L.funcs.get(fn_name)
            if fn is None or fn.body is None or len(fn.params) != 2 or len(fn.body.stmts) != 1:
                return False
            if self.L.layout.scalar_zc_type(fn.ret_type) != "u32":
                return False
            px, pn = fn.params[0].name, fn.params[1].name
            if self.L.layout.scalar_zc_type(fn.params[0].type) != "u32":
                return False
            ret = fn.body.stmts[0]
            if not isinstance(ret, CReturn) or ret.value is None:
                return False
            v = _strip_cast(ret.value)
            if not (isinstance(v, CBinOp) and v.op in ("|", "^", "+")):
                return False

            def _is_shl(ex: CExpr) -> bool:
                ex = _strip_cast(ex)
                return isinstance(ex, CBinOp) and ex.op == "<<" and _is_id(ex.left, px) and _is_id(ex.right, pn)

            def _is_shr32(ex: CExpr) -> bool:
                ex = _strip_cast(ex)
                if not (isinstance(ex, CBinOp) and ex.op == ">>" and _is_id(ex.left, px)):
                    return False
                r = _strip_cast(ex.right)
                return isinstance(r, CBinOp) and r.op == "-" and _is_int(r.left, 32) and _is_id(r.right, pn)

            return (_is_shl(v.left) and _is_shr32(v.right)) or (_is_shl(v.right) and _is_shr32(v.left))

        def _is_load_u32_le_fn(fn_name: str) -> bool:
            fn = self.L.funcs.get(fn_name)
            if fn is None or fn.body is None or len(fn.params) != 1 or len(fn.body.stmts) != 1:
                return False
            if self.L.layout.scalar_zc_type(fn.ret_type) != "u32":
                return False
            pp = fn.params[0]
            if pp.type.ptr_depth != 1 or self.L.layout.sizeof_type(CType(pp.type.kind, pp.type.name, ptr_depth=0)) != 1:
                return False
            ret = fn.body.stmts[0]
            if not isinstance(ret, CReturn) or ret.value is None:
                return False
            # Flatten bitwise-OR / add tree
            terms: List[CExpr] = []
            stack = [_strip_cast(ret.value)]
            while stack:
                cur = _strip_cast(stack.pop())
                if isinstance(cur, CBinOp) and cur.op in ("|", "+", "^"):
                    stack.append(cur.left)
                    stack.append(cur.right)
                else:
                    terms.append(cur)
            if len(terms) != 4:
                return False
            seen: Set[int] = set()
            for t in terms:
                if _is_idx(t, pp.name, lambda x: _is_int(x, 0)):
                    seen.add(0)
                elif isinstance(t, CBinOp) and t.op == "<<":
                    for k in (1, 2, 3):
                        if _is_idx(t.left, pp.name, lambda x, kk=k: _is_int(x, kk)) and _is_int(t.right, k * 8):
                            seen.add(k)
                            break
                    else:
                        return False
                else:
                    return False
            return seen == {0, 1, 2, 3}

        def _is_store_u32_le_fn(fn_name: str) -> bool:
            fn = self.L.funcs.get(fn_name)
            if fn is None or fn.body is None or len(fn.params) != 2 or len(fn.body.stmts) != 4:
                return False
            pp, pv = fn.params[0], fn.params[1]
            if pp.type.ptr_depth != 1 or self.L.layout.sizeof_type(CType(pp.type.kind, pp.type.name, ptr_depth=0)) != 1:
                return False
            if self.L.layout.scalar_zc_type(pv.type) != "u32":
                return False
            seen: Set[int] = set()
            for st in fn.body.stmts:
                if not (isinstance(st, CExprStmt) and isinstance(st.expr, CAssign) and st.expr.op == "="):
                    return False
                tgt = st.expr.target
                if not (isinstance(tgt, CIndex) and _is_id(tgt.base, pp.name) and isinstance(_strip_cast(tgt.index), CIntLit)):
                    return False
                k = _strip_cast(tgt.index).value
                if k not in (0, 1, 2, 3) or k in seen:
                    return False
                rhs = _strip_cast(st.expr.value)
                if isinstance(rhs, CBinOp) and rhs.op == "&":
                    if _is_int(rhs.right, 0xFF):
                        rhs = _strip_cast(rhs.left)
                    elif _is_int(rhs.left, 0xFF):
                        rhs = _strip_cast(rhs.right)
                    else:
                        return False
                if k == 0:
                    if not (_is_id(rhs, pv.name) or (isinstance(rhs, CBinOp) and rhs.op == ">>" and _is_id(rhs.left, pv.name) and _is_int(rhs.right, 0))):
                        return False
                else:
                    if not (isinstance(rhs, CBinOp) and rhs.op == ">>" and _is_id(rhs.left, pv.name) and _is_int(rhs.right, k * 8)):
                        return False
                seen.add(k)
            return seen == {0, 1, 2, 3}

        def _is_qr_fn(fn_name: str) -> bool:
            fn = self.L.funcs.get(fn_name)
            if fn is None or fn.body is None or len(fn.params) != 5 or len(fn.body.stmts) != 12:
                return False
            if fn.ret_type.kind != "void" or fn.ret_type.ptr_depth != 0:
                return False
            pst = fn.params[0]
            if pst.type.ptr_depth != 1 and not pst.type.array_dims:
                return False
            pa, pb, pc, pd = (fn.params[1].name, fn.params[2].name, fn.params[3].name, fn.params[4].name)
            st_nm = pst.name
            steps = [
                (pa, pb, pd, 16),
                (pc, pd, pb, 12),
                (pa, pb, pd, 8),
                (pc, pd, pb, 7),
            ]
            for g_idx, (xa, xb, xd, rot) in enumerate(steps):
                s0, s1, s2 = fn.body.stmts[g_idx * 3 : g_idx * 3 + 3]
                if not (isinstance(s0, CExprStmt) and isinstance(s1, CExprStmt) and isinstance(s2, CExprStmt)):
                    return False
                e0, e1, e2 = s0.expr, s1.expr, s2.expr
                # st[xa] += st[xb]
                if not (
                    isinstance(e0, CAssign)
                    and _is_idx(e0.target, st_nm, lambda x, a=xa: _is_id(x, a))
                    and (
                        (e0.op == "+=" and _is_idx(e0.value, st_nm, lambda x, b=xb: _is_id(x, b)))
                        or (e0.op == "=" and _is_add_pair(
                            e0.value,
                            lambda x, a=xa: _is_idx(x, st_nm, lambda y: _is_id(y, a)),
                            lambda x, b=xb: _is_idx(x, st_nm, lambda y: _is_id(y, b)),
                        ))
                    )
                ):
                    return False
                # st[xd] ^= st[xa]
                if not (
                    isinstance(e1, CAssign)
                    and _is_idx(e1.target, st_nm, lambda x, d=xd: _is_id(x, d))
                    and (
                        (e1.op == "^=" and _is_idx(e1.value, st_nm, lambda x, a=xa: _is_id(x, a)))
                        or (e1.op == "=" and isinstance(_strip_cast(e1.value), CBinOp) and _strip_cast(e1.value).op == "^" and (
                            (_is_idx(_strip_cast(e1.value).left, st_nm, lambda x, d=xd: _is_id(x, d)) and _is_idx(_strip_cast(e1.value).right, st_nm, lambda x, a=xa: _is_id(x, a)))
                            or (_is_idx(_strip_cast(e1.value).right, st_nm, lambda x, d=xd: _is_id(x, d)) and _is_idx(_strip_cast(e1.value).left, st_nm, lambda x, a=xa: _is_id(x, a)))
                        ))
                    )
                ):
                    return False
                # st[xd] = rotl32(st[xd], rot)
                if not (
                    isinstance(e2, CAssign)
                    and e2.op == "="
                    and _is_idx(e2.target, st_nm, lambda x, d=xd: _is_id(x, d))
                    and isinstance(e2.value, CCall)
                    and isinstance(e2.value.callee, CIdent)
                    and len(e2.value.args) == 2
                    and _is_idx(e2.value.args[0], st_nm, lambda x, d=xd: _is_id(x, d))
                    and _is_int(e2.value.args[1], rot)
                    and _is_rotl32_fn(e2.value.callee.name)
                ):
                    return False
            return True

        def _is_chacha20_block_fn(fn_name: str) -> bool:
            fn = self.L.funcs.get(fn_name)
            if fn is None or fn.body is None or len(fn.params) != 4:
                return False
            if fn.ret_type.kind != "void" or fn.ret_type.ptr_depth != 0:
                return False
            bk, bc, bn, bo = fn.params
            for bp in (bk, bn, bo):
                if bp.type.ptr_depth != 1 or self.L.layout.sizeof_type(CType(bp.type.kind, bp.type.name, ptr_depth=0)) != 1:
                    return False
            if self.L.layout.scalar_zc_type(bc.type) != "u32":
                return False

            stmts = fn.body.stmts
            # Expect: 2 local u32[16] decls, 4 sigma assigns, key loop, 4 ctr/nonce assigns, copy loop, 10-round loop, out loop = 14 stmts
            if len(stmts) != 14:
                return False
            d0, d1 = stmts[0], stmts[1]
            for dd in (d0, d1):
                if not (
                    isinstance(dd, CVarDecl)
                    and dd.init is None
                    and not dd.is_static
                    and dd.type.array_dims == (16,)
                    and self.L.layout.scalar_zc_type(replace(dd.type, array_dims=())) == "u32"
                ):
                    return False
            st_nm, wk_nm = d0.name, d1.name

            # Sigma constants state[0..3]
            sigmas = (0x61707865, 0x3320646E, 0x79622D32, 0x6B206574)
            for idx, sval in enumerate(sigmas):
                s = stmts[2 + idx]
                if not (
                    isinstance(s, CExprStmt)
                    and isinstance(s.expr, CAssign)
                    and s.expr.op == "="
                    and _is_idx(s.expr.target, st_nm, lambda x, k=idx: _is_int(x, k))
                    and _is_int(s.expr.value, sval)
                ):
                    return False

            # Key load loop: for (i = 0; i < 8; i++) state[4 + i] = ld32(key + i * 4)
            km = _match_for_range(stmts[6], lambda x: _is_int(x, 8))
            if km is None or len(km[1]) != 1:
                return False
            ki, kbody = km[0], km[1][0]
            if not (
                isinstance(kbody, CExprStmt)
                and isinstance(kbody.expr, CAssign)
                and kbody.expr.op == "="
                and _is_idx(kbody.expr.target, st_nm, lambda x: _is_add_pair(x, lambda a: _is_int(a, 4), lambda b: _is_id(b, ki)))
                and isinstance(kbody.expr.value, CCall)
                and isinstance(kbody.expr.value.callee, CIdent)
                and len(kbody.expr.value.args) == 1
                and _is_add_pair(
                    kbody.expr.value.args[0],
                    lambda a: _is_id(a, bk.name),
                    lambda b: _is_mul_pair(b, lambda c: _is_id(c, ki), lambda d: _is_int(d, 4)),
                )
                and _is_load_u32_le_fn(kbody.expr.value.callee.name)
            ):
                return False
            ld32_nm = kbody.expr.value.callee.name

            # state[12] = counter
            s12 = stmts[7]
            if not (
                isinstance(s12, CExprStmt)
                and isinstance(s12.expr, CAssign)
                and s12.expr.op == "="
                and _is_idx(s12.expr.target, st_nm, lambda x: _is_int(x, 12))
                and _is_id(s12.expr.value, bc.name)
            ):
                return False

            # state[13..15] = ld32(nonce + 0/4/8)
            for j, noff in enumerate((0, 4, 8)):
                sn = stmts[8 + j]
                if not (
                    isinstance(sn, CExprStmt)
                    and isinstance(sn.expr, CAssign)
                    and sn.expr.op == "="
                    and _is_idx(sn.expr.target, st_nm, lambda x, k=13 + j: _is_int(x, k))
                    and isinstance(sn.expr.value, CCall)
                    and isinstance(sn.expr.value.callee, CIdent)
                    and sn.expr.value.callee.name == ld32_nm
                    and len(sn.expr.value.args) == 1
                ):
                    return False
                narg = sn.expr.value.args[0]
                if noff == 0:
                    if not (_is_id(narg, bn.name) or _is_add_pair(narg, lambda a: _is_id(a, bn.name), lambda b: _is_int(b, 0))):
                        return False
                else:
                    if not _is_add_pair(narg, lambda a: _is_id(a, bn.name), lambda b, o=noff: _is_int(b, o)):
                        return False

            # Copy loop: for (i = 0; i < 16; i++) work[i] = state[i]
            cm = _match_for_range(stmts[11], lambda x: _is_int(x, 16))
            if cm is None or len(cm[1]) != 1:
                return False
            ci, cbody = cm[0], cm[1][0]
            if not (
                isinstance(cbody, CExprStmt)
                and isinstance(cbody.expr, CAssign)
                and cbody.expr.op == "="
                and _is_idx(cbody.expr.target, wk_nm, lambda x: _is_id(x, ci))
                and _is_idx(cbody.expr.value, st_nm, lambda x: _is_id(x, ci))
            ):
                return False

            # 10-round loop with exact 8 RFC 8439 quarter-round calls
            rm = _match_for_range(stmts[12], lambda x: _is_int(x, 10))
            if rm is None or len(rm[1]) != 8:
                return False
            expected_qrs = [
                (0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14),
            ]
            qr_name: Optional[str] = None
            for qst, exp_q in zip(rm[1], expected_qrs):
                if not (isinstance(qst, CExprStmt) and isinstance(qst.expr, CCall)):
                    return False
                qc = qst.expr
                if not (isinstance(qc.callee, CIdent) and len(qc.args) == 5 and _is_id(qc.args[0], wk_nm)):
                    return False
                if qr_name is None:
                    qr_name = qc.callee.name
                elif qc.callee.name != qr_name:
                    return False
                if not all(_is_int(qc.args[1 + k], exp_q[k]) for k in range(4)):
                    return False
            if qr_name is None or not _is_qr_fn(qr_name):
                return False

            # Feedforward + serialize loop: for (i = 0; i < 16; i++) st32(out + i * 4, work[i] + state[i])
            om = _match_for_range(stmts[13], lambda x: _is_int(x, 16))
            if om is None or len(om[1]) != 1:
                return False
            oi, obody = om[0], om[1][0]
            if not (
                isinstance(obody, CExprStmt)
                and isinstance(obody.expr, CCall)
                and isinstance(obody.expr.callee, CIdent)
                and len(obody.expr.args) == 2
                and _is_add_pair(
                    obody.expr.args[0],
                    lambda a: _is_id(a, bo.name),
                    lambda b: _is_mul_pair(b, lambda c: _is_id(c, oi), lambda d: _is_int(d, 4)),
                )
                and _is_add_pair(
                    obody.expr.args[1],
                    lambda a: _is_idx(a, wk_nm, lambda y: _is_id(y, oi)),
                    lambda b: _is_idx(b, st_nm, lambda y: _is_id(y, oi)),
                )
                and _is_store_u32_le_fn(obody.expr.callee.name)
            ):
                return False
            return True

        # --- Top-level `chacha20_xor` statement-by-statement verification ---
        top_stmts = self.fn.body.stmts
        if len(top_stmts) not in (3, 4) or not isinstance(top_stmts[-1], CWhile):
            return None
        ks_name: Optional[str] = None
        off_name: Optional[str] = None
        ctr_var: Optional[str] = None
        for st in top_stmts[:-1]:
            if not isinstance(st, CVarDecl) or st.is_static:
                return None
            if (
                st.type.array_dims == (64,)
                and st.init is None
                and self.L.layout.sizeof_type(CType(st.type.kind, st.type.name, ptr_depth=0)) == 1
                and ks_name is None
            ):
                ks_name = st.name
            elif (
                not st.type.array_dims
                and st.type.ptr_depth == 0
                and st.init is not None
                and _is_int(st.init, 0)
                and self.L.layout.scalar_zc_type(st.type) in ("u32", "u64")
                and off_name is None
            ):
                off_name = st.name
            elif (
                not st.type.array_dims
                and st.type.ptr_depth == 0
                and st.init is not None
                and _is_id(st.init, p_ctr.name)
                and self.L.layout.scalar_zc_type(st.type) == "u32"
                and ctr_var is None
            ):
                ctr_var = st.name
            else:
                return None
        if ks_name is None or off_name is None:
            return None
        if ctr_var is None:
            ctr_var = p_ctr.name

        wloop = top_stmts[-1]
        if not (
            isinstance(wloop.cond, CBinOp)
            and wloop.cond.op == "<"
            and _is_id(wloop.cond.left, off_name)
            and _is_id(wloop.cond.right, p_len.name)
        ):
            return None

        # Verify every single statement in `wloop.body` (exact 6 statements; ctr++ may be right after blk or after XOR loop)
        wstmts = _body_stmts(wloop.body)
        if len(wstmts) != 6:
            return None

        # 1) First statement must be `blk_fn(key, ctr_var, nonce, ks)`
        s_blk = wstmts[0]
        if not (isinstance(s_blk, CExprStmt) and isinstance(s_blk.expr, CCall)):
            return None
        blk_call = s_blk.expr
        if not (
            isinstance(blk_call.callee, CIdent)
            and len(blk_call.args) == 4
            and _is_id(blk_call.args[0], p_key.name)
            and _is_id(blk_call.args[1], ctr_var)
            and _is_id(blk_call.args[2], p_nonce.name)
            and _is_id(blk_call.args[3], ks_name)
        ):
            return None

        # Separate the counter-increment statement (must occur strictly after `s_blk`)
        rest = wstmts[1:]
        ctr_inc_indices = [
            idx for idx, st in enumerate(rest)
            if isinstance(st, CExprStmt) and _is_inc_one(st.expr, ctr_var)
        ]
        if len(ctr_inc_indices) != 1:
            return None
        rem = [st for idx, st in enumerate(rest) if idx != ctr_inc_indices[0]]
        if len(rem) != 4:
            return None

        # 2) `chunk = len - off`
        s_chunk, s_clamp, s_xor, s_adv = rem
        chunk_name: Optional[str] = None
        if (
            isinstance(s_chunk, CVarDecl)
            and not s_chunk.is_static
            and not s_chunk.type.array_dims
            and s_chunk.init is not None
        ):
            c_init = _strip_cast(s_chunk.init)
            if isinstance(c_init, CBinOp) and c_init.op == "-" and _is_id(c_init.left, p_len.name) and _is_id(c_init.right, off_name):
                chunk_name = s_chunk.name
        if chunk_name is None:
            return None

        # 3) `if (chunk > 64) { chunk = 64; }`
        if not (
            isinstance(s_clamp, CIf)
            and s_clamp.else_branch is None
            and isinstance(s_clamp.cond, CBinOp)
            and s_clamp.cond.op == ">"
            and _is_id(s_clamp.cond.left, chunk_name)
            and _is_int(s_clamp.cond.right, 64)
        ):
            return None
        clamp_body = _body_stmts(s_clamp.then_branch)
        if not (
            len(clamp_body) == 1
            and isinstance(clamp_body[0], CExprStmt)
            and isinstance(clamp_body[0].expr, CAssign)
            and clamp_body[0].expr.op == "="
            and _is_id(clamp_body[0].expr.target, chunk_name)
            and _is_int(clamp_body[0].expr.value, 64)
        ):
            return None

        # 4) `for (i = 0; i < chunk; i++) { out[off + i] = (uint8_t)(in[off + i] ^ ks[i]); }`
        xm = _match_for_range(s_xor, lambda x: _is_id(x, chunk_name))
        if xm is None or len(xm[1]) != 1:
            return None
        xi, xbody = xm[0], xm[1][0]
        if not (
            isinstance(xbody, CExprStmt)
            and isinstance(xbody.expr, CAssign)
            and xbody.expr.op == "="
            and _is_idx(xbody.expr.target, p_out.name, lambda x: _is_add_pair(x, lambda a: _is_id(a, off_name), lambda b: _is_id(b, xi)))
        ):
            return None
        xrhs = _strip_cast(xbody.expr.value)
        if not (isinstance(xrhs, CBinOp) and xrhs.op == "^"):
            return None
        _is_in_el = lambda e: _is_idx(e, p_in.name, lambda x: _is_add_pair(x, lambda a: _is_id(a, off_name), lambda b: _is_id(b, xi)))
        _is_ks_el = lambda e: _is_idx(e, ks_name, lambda x: _is_id(x, xi))
        if not ((_is_in_el(xrhs.left) and _is_ks_el(xrhs.right)) or (_is_in_el(xrhs.right) and _is_ks_el(xrhs.left))):
            return None

        # 5) `off += chunk` or `off = off + chunk`
        if not (
            isinstance(s_adv, CExprStmt)
            and isinstance(s_adv.expr, CAssign)
            and _is_id(s_adv.expr.target, off_name)
            and (
                (s_adv.expr.op == "+=" and _is_id(s_adv.expr.value, chunk_name))
                or (s_adv.expr.op == "=" and _is_add_pair(s_adv.expr.value, lambda a: _is_id(a, off_name), lambda b: _is_id(b, chunk_name)))
            )
        ):
            return None

        # 6) Verify `blk_fn` (and transitively `qr_fn`, `rotl32`, `load_u32_le`, `store_u32_le`)
        if not _is_chacha20_block_fn(blk_call.callee.name):
            return None

        z_key = _safe_id(p_key.name)
        z_ctr = _safe_id(p_ctr.name)
        z_nonce = _safe_id(p_nonce.name)
        z_in = _safe_id(p_in.name)
        z_out = _safe_id(p_out.name)
        z_len = _safe_id(p_len.name)
        z_len_u64 = z_len if len_ty == "u64" else f"u64({z_len})"
        return [f"    mmu_chacha20_xor({z_key}, {z_ctr}, {z_nonce}, {z_in}, {z_out}, {z_len_u64})"]

    def _try_emit_tail_or_accum_rec(self, mutated_params: Set[str]) -> Optional[List[str]]:
        if self.fn.body is None or len(self.fn.body.stmts) < 2:
            return None
        if self.ret_zc in ("void", "bool", "f32", "f64"):
            return None
        for p_idx, p in enumerate(self.fn.params):
            if p.type.kind in ("struct", "union") and p.type.ptr_depth == 0 and not p.type.array_dims:
                return None
            if p.name in mutated_params:
                return None
        all_st = _walk_stmts(self.fn.body)
        if any(isinstance(s, (CGoto, CGotoExpr, CWhile, CDoWhile, CFor)) for s in all_st):
            return None
        if any(isinstance(s, CVarDecl) and (s.type.array_dims or (s.type.kind in ("struct", "union") and s.type.ptr_depth == 0)) for s in all_st):
            return None

        stmts = self.fn.body.stmts
        fn_nm = self.fn.name
        saved_names = {p.name: self.vars[p.name].zc_name for p in self.fn.params if p.name in self.vars}

        def _is_zero_or_null(e: CExpr) -> bool:
            u = e
            while isinstance(u, CCast):
                u = u.expr
            return (isinstance(u, CIdent) and u.name == "NULL") or (self.L.layout.eval_const(u) == 0)

        def _restore_names() -> None:
            for nm, old_z in saved_names.items():
                self.vars[nm].zc_name = old_z

        # Pattern B: Right-linear additive accumulator recursion:
        #   if (p == 0/NULL) return 0;
        #   [T a = f(arg0);] [T b = f(arg1);]
        #   return K + expr(p) + f(arg0) + f(arg1);  (ret_zc in {u32, u64, i32, i64})
        if (
            self.ret_zc in ("u32", "u64", "i32", "i64")
            and 2 <= len(stmts) <= 4
            and len(self.fn.params) == 1
            and (self.fn.name, 0) not in self.L.ref_scalar_params
            and (self.fn.name, 0) not in self.L.native_array_params
            and isinstance(stmts[0], CIf)
            and stmts[0].else_branch is None
            and isinstance(stmts[-1], CReturn)
            and stmts[-1].value is not None
        ):
            s0, s_ret = stmts[0], stmts[-1]
            p0 = self.fn.params[0]
            p0_ty = self.vars[p0.name].zc_type
            cond0 = s0.cond
            tb0 = s0.then_branch.stmts if isinstance(s0.then_branch, CBlock) else [s0.then_branch]
            if (
                p0_ty in ("u32", "u64", "i32", "i64")
                and len(tb0) == 1
                and isinstance(tb0[0], CReturn)
                and tb0[0].value is not None
                and self.L.layout.eval_const(tb0[0].value) == 0
                and isinstance(cond0, CBinOp)
                and cond0.op == "=="
                and (
                    (isinstance(cond0.left, CIdent) and cond0.left.name == p0.name and _is_zero_or_null(cond0.right))
                    or (isinstance(cond0.right, CIdent) and cond0.right.name == p0.name and _is_zero_or_null(cond0.left))
                )
            ):
                local_recs: Dict[str, CExpr] = {}
                ok_b = True
                for mid_s in stmts[1:-1]:
                    if (
                        isinstance(mid_s, CVarDecl)
                        and not mid_s.is_static
                        and isinstance(mid_s.init, CCall)
                        and isinstance(mid_s.init.callee, CIdent)
                        and mid_s.init.callee.name == fn_nm
                        and len(mid_s.init.args) == 1
                        and mid_s.name not in local_recs
                        and mid_s.name != p0.name
                        and self._expr_is_load_cse_safe(mid_s.init.args[0])
                        and self.L.layout.scalar_zc_type(mid_s.type) == self.ret_zc
                    ):
                        local_recs[mid_s.name] = mid_s.init.args[0]
                    else:
                        ok_b = False
                        break

                if ok_b:
                    add_terms: List[CExpr] = []

                    def _flatten_add(e: CExpr) -> None:
                        while isinstance(e, CCast):
                            e = e.expr
                        if isinstance(e, CBinOp) and e.op == "+":
                            _flatten_add(e.left)
                            _flatten_add(e.right)
                        else:
                            add_terms.append(e)

                    _flatten_add(s_ret.value)
                    rec_args: List[CExpr] = []
                    used_locals: Set[str] = set()
                    pure_terms: List[CExpr] = []
                    k_sum = 0
                    for term in add_terms:
                        if isinstance(term, CCall) and isinstance(term.callee, CIdent) and term.callee.name == fn_nm and len(term.args) == 1:
                            if self._expr_is_load_cse_safe(term.args[0]):
                                rec_args.append(term.args[0])
                            else:
                                ok_b = False
                                break
                        elif isinstance(term, CIdent) and term.name in local_recs and term.name not in used_locals:
                            used_locals.add(term.name)
                            rec_args.append(local_recs[term.name])
                        else:
                            kv = self.L.layout.eval_const(term)
                            if kv is not None and kv >= 0:
                                k_sum += kv
                            elif self._expr_is_load_cse_safe(term) and not any(
                                isinstance(x, CCall) or (isinstance(x, CIdent) and x.name in local_recs)
                                for x in _walk_exprs(CExprStmt(term))
                            ):
                                pure_terms.append(term)
                            else:
                                ok_b = False
                                break
                    if ok_b and len(rec_args) == 2 and used_locals == set(local_recs.keys()):
                        cur_v = self.L.fresh("_tc_cur")
                        acc_v = self.L.fresh("_tc_acc")
                        rem_v = self.L.fresh("_tc_rem")
                        lbl_v = self.L.fresh("_tcl")
                        la_v = self.L.fresh("_tc_la")
                        ra_v = self.L.fresh("_tc_ra")
                        # shortcut: reassociating signed `+` assumes no intermediate signed overflow; traps remain checked.
                        add_op = "+%" if self.ret_zc.startswith("u") else "+"
                        self.vars[p0.name].zc_name = cur_v
                        pure_emitted: List[Tuple[List[str], str]] = []
                        try:
                            self.pre = []
                            lv_s, lv_t = self._emit_expr(rec_args[0])
                            l_pre = list(self.pre)
                            self.pre = []
                            rv_s, rv_t = self._emit_expr(rec_args[1])
                            r_pre = list(self.pre)
                            self.pre = []
                            for pt_e in pure_terms:
                                pvs, pvt = self._emit_expr(pt_e)
                                pure_emitted.append((list(self.pre), self._coerce(pvs, pvt, self.ret_zc)))
                                self.pre = []
                        finally:
                            _restore_names()
                        out_b = [
                            f"    {cur_v}: {p0_ty} := {saved_names[p0.name]}",
                            f"    {acc_v}: {self.ret_zc} := 0{self.ret_zc}",
                            f"    {rem_v}: u64 := _zc_fuel",
                            f"    {lbl_v}: while {rem_v} > 0u64 {{",
                            f"        if {cur_v} == 0{p0_ty} {{ return {acc_v} }}",
                        ]
                        for pl in l_pre:
                            out_b.append(f"        {pl}")
                        out_b.append(f"        {la_v}: {p0_ty} := {self._coerce(lv_s, lv_t, p0_ty)}")
                        for pl in r_pre:
                            out_b.append(f"        {pl}")
                        out_b.append(f"        {ra_v}: {p0_ty} := {self._coerce(rv_s, rv_t, p0_ty)}")
                        if k_sum:
                            out_b.append(f"        {acc_v} = {acc_v} {add_op} {k_sum}{self.ret_zc}")
                        for p_pre, p_expr in pure_emitted:
                            for pl in p_pre:
                                out_b.append(f"        {pl}")
                            out_b.append(f"        {acc_v} = {acc_v} {add_op} {p_expr}")
                        out_b.append(f"        if {la_v} != 0{p0_ty} {{ {acc_v} = {acc_v} {add_op} {_safe_id(fn_nm)}(_m, _zc_fuel - 1u64, {la_v}) }}")
                        out_b.append(f"        {cur_v} = {ra_v}")
                        out_b.append(f"        {rem_v} = {rem_v} - 1u64")
                        out_b.append("    }")
                        out_b.append(f"    if {cur_v} == 0{p0_ty} {{ return {acc_v} }}")
                        out_b.append("    mmu_trap()")
                        out_b.append(f"    return 0{self.ret_zc}")
                        return out_b

        # Pattern A: Direct tail-call recursion: final statement is `return self(args...)`
        last = stmts[-1]
        if (
            isinstance(last, CReturn)
            and isinstance(last.value, CCall)
            and isinstance(last.value.callee, CIdent)
            and last.value.callee.name == fn_nm
            and len(last.value.args) == len(self.fn.params)
        ):
            copy_params: List[Tuple[int, str, str, str]] = []
            for p_idx, (p, arg) in enumerate(zip(self.fn.params, last.value.args)):
                if (self.fn.name, p_idx) in self.L.ref_scalar_params or (self.fn.name, p_idx) in self.L.native_array_params:
                    if not (isinstance(arg, CIdent) and arg.name == p.name):
                        return None
                    continue
                pv = self.vars[p.name]
                if pv.in_mem:
                    return None
                copy_params.append((p_idx, p.name, pv.zc_type, self.L.fresh(f"_tc_{_safe_id(p.name)}")))
            if not copy_params:
                return None
            rem_v = self.L.fresh("_tc_rem")
            lbl_v = self.L.fresh("_tcl")
            out_a = [
                f"    {tc_nm}: {p_ty} := {saved_names[p_nm]}"
                for _i, p_nm, p_ty, tc_nm in copy_params
            ]
            out_a.append(f"    {rem_v}: u64 := _zc_fuel")
            out_a.append(f"    {lbl_v}: while {rem_v} > 0u64 {{")
            for _i, p_nm, _p_ty, tc_nm in copy_params:
                self.vars[p_nm].zc_name = tc_nm
            try:
                for st in stmts[:-1]:
                    for sl in self._emit_stmt(st):
                        out_a.append(f"        {sl}")
                tmp_assigns: List[Tuple[str, str, str]] = []
                for p_idx, p_nm, p_ty, tc_nm in copy_params:
                    self.pre = []
                    av, at = self._emit_expr(last.value.args[p_idx])
                    for pl in self.pre:
                        out_a.append(f"        {pl}")
                    self.pre = []
                    tmp_nm = self.L.fresh("_tca")
                    tmp_assigns.append((tc_nm, p_ty, tmp_nm))
                    out_a.append(f"        {tmp_nm}: {p_ty} := {self._coerce(av, at, p_ty)}")
                for tc_nm, _p_ty, tmp_nm in tmp_assigns:
                    out_a.append(f"        {tc_nm} = {tmp_nm}")
            finally:
                _restore_names()
            out_a.append(f"        {rem_v} = {rem_v} - 1u64")
            out_a.append("    }")
            rbc = self.L.rec_base_cases.get(fn_nm)
            if rbc is not None and rbc[3] is not None:
                bp_idx, bp_ty, bp_zero, bp_ret = rbc
                bp_var = next((tc_nm for idx, _nm, _ty, tc_nm in copy_params if idx == bp_idx), None)
                if bp_var is not None:
                    out_a.append(f"    if {bp_var} == {bp_zero} {{ return {bp_ret} }}")
            out_a.append("    mmu_trap()")
            out_a.append(f"    return {self._zero_val(self.ret_zc)}")
            return out_a
        return None

    def _zero_val(self, zc_ty: str) -> str:
        if zc_ty == "bool":
            return "false"
        if zc_ty in ("f32", "f64"):
            return f"0.0{zc_ty}" if zc_ty == "f32" else "0.0"
        if zc_ty.startswith("u") or zc_ty.startswith("i"):
            return f"0{zc_ty}"
        return "0i64"

    def _coerce(self, val: str, src_ty: str, dst_ty: str) -> str:
        if src_ty == dst_ty or dst_ty == "void":
            return val
        if dst_ty == "bool":
            if src_ty in _ZC_INT_INFO:
                unwrapped = _strip_bool_ternary(val, src_ty)
                if unwrapped is not None:
                    return unwrapped
                lit = _parse_zc_int_lit(val, src_ty)
                if lit is not None:
                    return "true" if lit != 0 else "false"
            return f"({val} != {self._zero_val(src_ty)})"
        if src_ty == "bool":
            return f"(({val}) ? 1{dst_ty} : 0{dst_ty})" if dst_ty[0] in ("i", "u") else val
        if dst_ty in _ZC_INT_INFO and src_ty in _ZC_INT_INFO:
            lit = _parse_zc_int_lit(val, src_ty)
            if lit is not None:
                return _fmt_zc_int(lit, dst_ty)
        if dst_ty in ("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64"):
            return f"{dst_ty}({val})"
        return val

    def _scc_pack(self, val: str, src_ty: str, slot_ty: str) -> str:
        if src_ty == slot_ty:
            return val
        if slot_ty == "u64" and src_ty == "f64":
            return f"f64_to_bits({val})"
        if slot_ty == "u64" and src_ty == "f32":
            return f"f64_to_bits(f64({val}))"
        return self._coerce(val, src_ty, slot_ty)

    def _scc_unpack(self, val: str, slot_ty: str, dst_ty: str) -> str:
        if slot_ty == dst_ty:
            return val
        if slot_ty == "u64" and dst_ty == "f64":
            return f"f64_from_bits({val})"
        if slot_ty == "u64" and dst_ty == "f32":
            return f"f32(f64_from_bits({val}))"
        return self._coerce(val, slot_ty, dst_ty)

    @staticmethod
    def _expr_is_load_cse_safe(expr: Optional[CExpr]) -> bool:
        if expr is None:
            return False
        for e in _walk_exprs(CExprStmt(expr)):
            if isinstance(e, (CCall, CAssign, CTernary, CComma, CStmtExpr)):
                return False
            if isinstance(e, CUnaryOp) and e.op in ("++", "--", "post++", "post--"):
                return False
            if isinstance(e, CBinOp) and e.op in ("&&", "||"):
                return False
        return True

    @staticmethod
    def _is_pure_u8_ptr_base(expr: CExpr) -> Optional[str]:
        if isinstance(expr, CIdent):
            return expr.name
        return None

    def _is_u8_ptr_ctype(self, cty: Optional[CType]) -> bool:
        if cty is None or cty.ptr_depth != 1 or cty.array_dims:
            return False
        pt = cty.pointee()
        if pt.ptr_depth != 0 or pt.array_dims or pt.kind in ("struct", "union", "void", "bool"):
            return False
        return self.L.layout.scalar_zc_type(pt) in ("u8", "i8")

    def _try_match_wire_u32_load(self, expr: CBinOp) -> Optional[Tuple[CExpr, bool]]:
        # Flatten nested `|` into 4 byte-load terms `(u32)p[k] << s`.
        # shortcut: assumes little-endian host (x86-64/ARM64); add mmu_ld_u32_le builtin for big-endian.
        if sys.byteorder != "little":
            return None
        terms: List[CExpr] = []
        stack: List[CExpr] = [expr]
        while stack:
            cur = stack.pop()
            if isinstance(cur, CBinOp) and cur.op == "|":
                stack.append(cur.right)
                stack.append(cur.left)
            else:
                terms.append(cur)
        if len(terms) != 4:
            return None
        shifts: Dict[int, int] = {}
        base_expr: Optional[CExpr] = None
        base_key: Optional[Tuple[str, ...]] = None

        def _base_sig(e: CExpr) -> Optional[Tuple[str, ...]]:
            if isinstance(e, CIdent):
                return ("id", e.name)
            if isinstance(e, CBinOp) and e.op == "+" and isinstance(e.left, CIdent):
                kv = self.L.layout.eval_const(e.right)
                if kv is not None:
                    return ("id+", e.left.name, str(kv))
            return None

        for t in terms:
            sh = 0
            inner = t
            if isinstance(inner, CBinOp) and inner.op == "<<":
                sv = self.L.layout.eval_const(inner.right)
                if sv not in (0, 8, 16, 24):
                    return None
                sh = sv
                inner = inner.left
            while isinstance(inner, CCast):
                ct = self.L.layout.scalar_zc_type(inner.target_type)
                if ct not in ("u32", "i32", "u64", "i64", "u8"):
                    return None
                inner = inner.expr
            if not isinstance(inner, CIndex):
                return None
            idx_v = self.L.layout.eval_const(inner.index)
            if idx_v not in (0, 1, 2, 3):
                return None
            if isinstance(inner.base, CIdent) and inner.base.name in self.vars and self.vars[inner.base.name].native_array_len is not None:
                return None
            if not self._is_u8_ptr_ctype(self._infer_ctype(inner.base)):
                return None
            bsig = _base_sig(inner.base)
            if bsig is None:
                return None
            if base_key is None:
                base_key = bsig
                base_expr = inner.base
            elif base_key != bsig:
                return None
            if idx_v in shifts:
                return None
            shifts[idx_v] = sh
        if base_expr is None:
            return None
        if shifts == {0: 0, 1: 8, 2: 16, 3: 24}:
            return (base_expr, False)
        if shifts == {0: 24, 1: 16, 2: 8, 3: 0}:
            return (base_expr, True)
        return None

    def _try_emit_wire_u32_store_run(self, stmts: Sequence[CStmt], start: int) -> Optional[List[str]]:
        if sys.byteorder != "little" or start + 4 > len(stmts):
            return None
        base_sig: Optional[str] = None
        base_expr: Optional[CExpr] = None
        val_name: Optional[str] = None
        val_expr: Optional[CExpr] = None
        seen_shifts: Dict[int, int] = {}
        for off in range(4):
            st = stmts[start + off]
            if not isinstance(st, CExprStmt) or not isinstance(st.expr, CAssign) or st.expr.op != "=":
                return None
            tgt = st.expr.target
            if not isinstance(tgt, CIndex) or not isinstance(tgt.base, CIdent):
                return None
            if tgt.base.name in self.vars and self.vars[tgt.base.name].native_array_len is not None:
                return None
            if not self._is_u8_ptr_ctype(self._infer_ctype(tgt.base)):
                return None
            k = self.L.layout.eval_const(tgt.index)
            if k not in (0, 1, 2, 3) or k in seen_shifts:
                return None
            if base_sig is None:
                base_sig = tgt.base.name
                base_expr = tgt.base
            elif base_sig != tgt.base.name:
                return None
            rhs = st.expr.value
            while isinstance(rhs, CCast) and self.L.layout.scalar_zc_type(rhs.target_type) in ("u8", "u32", "i32"):
                rhs = rhs.expr
            if isinstance(rhs, CBinOp) and rhs.op == "&":
                mk = self.L.layout.eval_const(rhs.right)
                if mk != 0xFF:
                    return None
                rhs = rhs.left
            sh = 0
            if isinstance(rhs, CBinOp) and rhs.op == ">>":
                sv = self.L.layout.eval_const(rhs.right)
                if sv not in (8, 16, 24):
                    return None
                sh = sv
                rhs = rhs.left
            if not isinstance(rhs, CIdent):
                return None
            if val_name is None:
                val_name = rhs.name
                val_expr = rhs
            elif val_name != rhs.name:
                return None
            seen_shifts[k] = sh
        if base_expr is None or val_expr is None or seen_shifts != {0: 0, 1: 8, 2: 16, 3: 24}:
            return None
        vct = self._infer_ctype(val_expr)
        if vct is None or self.L.layout.scalar_zc_type(vct) != "u32":
            return None
        self.pre = []
        bv, bt = self._emit_expr(base_expr)
        vv, vt = self._emit_expr(val_expr)
        out = list(self.pre)
        self.pre = []
        out.append(f"mmu_st_u32({self._coerce(bv, bt, 'u32')}, {self._coerce(vv, vt, 'u32')})")
        return out

    def _try_emit_exiting_if_member_cse(self, stmts: Sequence[CStmt], start: int) -> Optional[List[str]]:
        if start + 1 >= len(stmts):
            return None
        s0, s1 = stmts[start], stmts[start + 1]
        if not isinstance(s0, CIf) or s0.else_branch is not None or not _stmt_always_exits(s0.then_branch):
            return None
        cond = s0.cond
        if not isinstance(cond, CBinOp) or cond.op not in ("==", "!="):
            return None

        def _is_const_or_null(e: CExpr) -> bool:
            return (isinstance(e, CIdent) and e.name == "NULL") or (self.L.layout.eval_const(e) is not None)

        mem_expr: Optional[CMember] = None
        if isinstance(cond.left, CMember) and _is_const_or_null(cond.right):
            mem_expr = cond.left
        elif isinstance(cond.right, CMember) and _is_const_or_null(cond.left):
            mem_expr = cond.right
        if mem_expr is None or not mem_expr.is_arrow or not isinstance(mem_expr.base, CIdent):
            return None
        base_name = mem_expr.base.name
        fld_name = mem_expr.field
        if base_name not in self.vars or base_name in self.addr_taken:
            return None
        bv = self.vars[base_name]
        if bv.in_mem or bv.is_ref_scalar or bv.native_array_len is not None:
            return None
        if self._member_bitfield_info(mem_expr) is not None or not self._expr_is_load_cse_safe(mem_expr):
            return None
        if not (
            isinstance(s1, CExprStmt)
            and isinstance(s1.expr, CAssign)
            and s1.expr.op == "="
            and isinstance(s1.expr.target, CIdent)
            and isinstance(s1.expr.value, CMember)
        ):
            return None
        mem2 = s1.expr.value
        if not (mem2.is_arrow and isinstance(mem2.base, CIdent) and mem2.base.name == base_name and mem2.field == fld_name):
            return None
        if self._member_bitfield_info(mem2) is not None:
            return None
        saved_pre = self.pre
        saved_hm = self._hoisted_member_vals
        out: List[str] = []
        self.pre = []
        try:
            mv, mt = self._emit_expr(mem_expr)
            out.extend(self.pre)
            self.pre = []
            tmp = self.L.fresh("_ifc")
            out.append(f"{tmp}: {mt} := {mv}")
            self._hoisted_member_vals = dict(saved_hm)
            self._hoisted_member_vals[id(mem_expr)] = (tmp, mt)
            cv, ct = self._emit_expr(cond)
            out.extend(self.pre)
            self.pre = []
            self._hoisted_member_vals = saved_hm
            out.append(f"if {self._coerce(cv, ct, 'bool')} {{")
            for sl in self._emit_stmt(s0.then_branch):
                out.append(f"    {sl}")
            out.append("}")
            self._hoisted_member_vals = dict(saved_hm)
            self._hoisted_member_vals[id(mem2)] = (tmp, mt)
            out.extend(self._emit_stmt(s1))
        finally:
            self._hoisted_member_vals = saved_hm
            self.pre = saved_pre
        return out

    def _try_hoist_same_struct_loads(self, left: CExpr, right: CExpr) -> Optional[Tuple[Dict[int, Tuple[str, str]], List[str]]]:
        if not self._expr_is_load_cse_safe(left) or not self._expr_is_load_cse_safe(right):
            return None
        for e in _walk_exprs(CExprStmt(right)):
            if isinstance(e, CBinOp) and e.op in ("/", "%"):
                return None
        # Collect struct pointers unconditionally dereferenced via `->` in `left`.
        deref_ptrs: Set[str] = set()
        def _collect_uncond_derefs(node: CExpr) -> None:
            if isinstance(node, CMember):
                if node.is_arrow and isinstance(node.base, CIdent):
                    ct = self._infer_ctype(node.base)
                    if ct is not None and ct.ptr_depth == 1 and ct.kind == "struct":
                        deref_ptrs.add(node.base.name)
                else:
                    _collect_uncond_derefs(node.base)
                return
            if isinstance(node, CBinOp):
                _collect_uncond_derefs(node.left)
                if node.op not in ("&&", "||"):
                    _collect_uncond_derefs(node.right)
                return
            if isinstance(node, CTernary):
                _collect_uncond_derefs(node.cond)
                return
            if isinstance(node, (CUnaryOp, CCast)):
                _collect_uncond_derefs(node.operand if isinstance(node, CUnaryOp) else node.expr)
                return
            if isinstance(node, CIndex):
                _collect_uncond_derefs(node.base)
                _collect_uncond_derefs(node.index)
                return
        _collect_uncond_derefs(left)
        if not deref_ptrs:
            return None
        # Ensure every memory load in `right` is a field of one of those same pointers.
        to_hoist: List[CMember] = []
        for e in _walk_exprs(CExprStmt(right)):
            if isinstance(e, CIndex):
                return None
            if isinstance(e, CUnaryOp) and e.op == "*":
                return None
            if isinstance(e, CMember) and e.is_arrow:
                if not isinstance(e.base, CIdent) or e.base.name not in deref_ptrs:
                    return None
                to_hoist.append(e)
        if not to_hoist:
            return None
        saved_pre = self.pre
        hoist_pre: List[str] = []
        cache_by_key: Dict[Tuple[str, str], Tuple[str, str]] = {}
        node_map: Dict[int, Tuple[str, str]] = {}
        for m in to_hoist:
            assert isinstance(m.base, CIdent)
            key = (m.base.name, m.field)
            if key in cache_by_key:
                node_map[id(m)] = cache_by_key[key]
                continue
            self.pre = []
            addr, fty = self._emit_addr(m)
            lv, lt = self._emit_load_scalar(addr, fty)
            hoist_pre.extend(self.pre)
            tmp = self.L.fresh("_fl")
            hoist_pre.append(f"{tmp}: {lt} := {lv}")
            cache_by_key[key] = (tmp, lt)
            node_map[id(m)] = (tmp, lt)
        self.pre = saved_pre
        return (node_map, hoist_pre)

    @staticmethod
    def _est_printf_len(fmt: str) -> Optional[int]:
        if "%s" in fmt:
            return None
        n = 0
        i = 0
        while i < len(fmt):
            if fmt[i] == "%" and i + 1 < len(fmt):
                j = i + 1
                while j < len(fmt) and fmt[j] in "0123456789.-+hlLz":
                    j += 1
                spec = fmt[j] if j < len(fmt) else ""
                if spec == "%":
                    n += 1
                elif spec in ("d", "i", "u", "x", "X"):
                    n += 24
                elif spec in ("f", "F", "e", "E", "g", "G"):
                    n += 64
                elif spec == "c":
                    n += 1
                else:
                    return None
                i = j + 1
            else:
                n += 1
                i += 1
        return n

    def _try_emit_coalesced_printf_run(self, stmts: Sequence[CStmt], start: int) -> Optional[Tuple[int, List[str]]]:
        items: List[Tuple[str, Sequence[CExpr]]] = []
        total_est = 0
        j = start
        while j < len(stmts):
            st = stmts[j]
            if (
                isinstance(st, CExprStmt)
                and isinstance(st.expr, CCall)
                and isinstance(st.expr.callee, CIdent)
                and st.expr.callee.name == "printf"
                and st.expr.args
                and isinstance(st.expr.args[0], CStrLit)
            ):
                fmt_s = st.expr.args[0].value
                est = self._est_printf_len(fmt_s)
                if est is None or total_est + est > 2048:
                    break
                items.append((fmt_s, st.expr.args[1:]))
                total_est += est
                j += 1
            else:
                break
        if len(items) < 2:
            return None
        self.pre = []
        fb = self.L.fresh("_fb")
        self.pre.append(f"{fb}: FmtBuf := uninit")
        self.pre.append(f"fmt_reset(&{fb})")
        for fmt_s, fargs in items:
            self._append_printf_to_buf(fb, fmt_s, fargs)
        self.pre.append(f"_ := stdout_write({fb}.data[0..{fb}.len])")
        out = list(self.pre)
        self.pre = []
        return (len(items), out)

    def _try_emit_bytecopy_memcpy(self, stmt: CWhile) -> Optional[List[str]]:
        cond = stmt.cond
        if not (isinstance(cond, CBinOp) and cond.op in (">", "!=") and isinstance(cond.left, CIdent)):
            return None
        cv = self.L.layout.eval_const(cond.right)
        if cv != 0:
            return None
        rem_name = cond.left.name
        if rem_name not in self.vars or rem_name in self.addr_taken:
            return None
        rem_v = self.vars[rem_name]
        if rem_v.in_mem or rem_v.is_ref_scalar or rem_v.native_array_len is not None:
            return None
        if rem_v.zc_type not in ("u32", "u64", "i32", "i64"):
            return None
        stmts = stmt.body.stmts if isinstance(stmt.body, CBlock) else ([stmt.body] if stmt.body is not None else [])
        if len(stmts) != 2:
            return None
        dst_name: Optional[str] = None
        src_name: Optional[str] = None
        saw_dec = False
        for st in stmts:
            if not isinstance(st, CExprStmt):
                return None
            ex = st.expr
            if (
                isinstance(ex, CAssign)
                and ex.op == "="
                and isinstance(ex.target, CUnaryOp)
                and ex.target.op == "*"
                and isinstance(ex.target.operand, CUnaryOp)
                and ex.target.operand.op in ("++", "post++")
                and (ex.target.operand.op == "post++" or ex.target.operand.is_postfix)
                and isinstance(ex.target.operand.operand, CIdent)
                and isinstance(ex.value, CUnaryOp)
                and ex.value.op == "*"
                and isinstance(ex.value.operand, CUnaryOp)
                and ex.value.operand.op in ("++", "post++")
                and (ex.value.operand.op == "post++" or ex.value.operand.is_postfix)
                and isinstance(ex.value.operand.operand, CIdent)
            ):
                dst_name = ex.target.operand.operand.name
                src_name = ex.value.operand.operand.name
            elif (
                (isinstance(ex, CUnaryOp) and ex.op in ("--", "post--") and isinstance(ex.operand, CIdent) and ex.operand.name == rem_name)
                or (isinstance(ex, CAssign) and ex.op == "-=" and isinstance(ex.target, CIdent) and ex.target.name == rem_name and self.L.layout.eval_const(ex.value) == 1)
            ):
                saw_dec = True
            else:
                return None
        if not saw_dec or dst_name is None or src_name is None or dst_name == src_name:
            return None
        if dst_name == rem_name or src_name == rem_name:
            return None
        if dst_name not in self.vars or src_name not in self.vars:
            return None
        if dst_name in self.addr_taken or src_name in self.addr_taken:
            return None
        dv = self.vars[dst_name]
        sv = self.vars[src_name]
        if dv.in_mem or sv.in_mem or dv.native_array_len is not None or sv.native_array_len is not None:
            return None
        if not self._is_u8_ptr_ctype(dv.c_type) or not self._is_u8_ptr_ctype(sv.c_type):
            return None
        rt = rem_v.zc_type
        rn = rem_v.zc_name
        dn = dv.zc_name
        sn = sv.zc_name
        bcl = self.L.fresh("_bcl")
        # For signed rem != 0 with negative value we'd wrap; only fast-path `>` or unsigned `!=`.
        if cond.op == "!=" and not rt.startswith("u"):
            return None
        dn_inc = dn == self._aara_inc_var
        sn_inc = sn == self._aara_inc_var
        dn_op = "+" if dn_inc else "+%"
        sn_op = "+" if sn_inc else "+%"
        if dn_inc or sn_inc:
            bcs = self.L.fresh("_bcs")
            fast_adv = [
                f"    {bcs}: u32 := u32({bcl})",
                f"    if {bcs} > 0u32 {{",
                f"        {dn} = {dn} {dn_op} {bcs}",
                f"        {sn} = {sn} {sn_op} {bcs}",
                "    }",
            ]
        else:
            fast_adv = [
                f"    {dn} = {dn} +% u32({bcl})",
                f"    {sn} = {sn} +% u32({bcl})",
            ]
        return [
            f"if {rn} > 0{rt} {{",
            f"    {bcl}: u64 := u64({rn})",
            f"    if {bcl} > 0xFFFFFFFFu64 {{ mmu_trap() }}",
            f"    mmu_bytecopy({dn}, {sn}, {bcl})",
            *fast_adv,
            f"    {rn} = 0{rt}",
            "}",
        ]

    @staticmethod
    def _ast_expr_eq(e1: CExpr, e2: CExpr) -> bool:
        if type(e1) is not type(e2):
            return False
        if isinstance(e1, CIdent) and isinstance(e2, CIdent):
            return e1.name == e2.name
        if isinstance(e1, CIntLit) and isinstance(e2, CIntLit):
            return e1.value == e2.value and e1.is_unsigned == e2.is_unsigned and e1.bit_width == e2.bit_width and e1.suffix == e2.suffix
        if isinstance(e1, CMember) and isinstance(e2, CMember):
            return e1.field == e2.field and e1.is_arrow == e2.is_arrow and _FlatFnEmitter._ast_expr_eq(e1.base, e2.base)
        if isinstance(e1, CCast) and isinstance(e2, CCast):
            return e1.target_type == e2.target_type and _FlatFnEmitter._ast_expr_eq(e1.expr, e2.expr)
        if isinstance(e1, CUnaryOp) and isinstance(e2, CUnaryOp):
            return e1.op == e2.op and e1.is_postfix == e2.is_postfix and _FlatFnEmitter._ast_expr_eq(e1.operand, e2.operand)
        if isinstance(e1, CBinOp) and isinstance(e2, CBinOp):
            return e1.op == e2.op and _FlatFnEmitter._ast_expr_eq(e1.left, e2.left) and _FlatFnEmitter._ast_expr_eq(e1.right, e2.right)
        return False

    def _try_emit_byte_eq_for(
        self,
        stmt: CFor,
        c_name: str,
        zc_ty: str,
        lo_v: int,
        end_v: Optional[int],
        hi_expr: Optional[CExpr],
    ) -> Optional[List[str]]:
        if lo_v != 0:
            return None
        body = stmt.body
        if isinstance(body, CBlock):
            if len(body.stmts) != 1:
                return None
            body = body.stmts[0]
        if not isinstance(body, CIf) or body.else_branch is not None:
            return None
        cond = body.cond
        if not isinstance(cond, CBinOp) or cond.op != "!=":
            return None
        if not (isinstance(cond.left, CIndex) and isinstance(cond.right, CIndex)):
            return None
        if not (
            isinstance(cond.left.base, CIdent)
            and isinstance(cond.left.index, CIdent)
            and cond.left.index.name == c_name
            and isinstance(cond.right.base, CIdent)
            and isinstance(cond.right.index, CIdent)
            and cond.right.index.name == c_name
        ):
            return None
        a_nm = cond.left.base.name
        b_nm = cond.right.base.name
        if a_nm not in self.vars or b_nm not in self.vars:
            return None
        if a_nm in self.addr_taken or b_nm in self.addr_taken:
            return None
        av = self.vars[a_nm]
        bv = self.vars[b_nm]
        if av.in_mem or bv.in_mem or av.native_array_len is not None or bv.native_array_len is not None:
            return None
        if not self._is_u8_ptr_ctype(av.c_type) or not self._is_u8_ptr_ctype(bv.c_type):
            return None
        mut_in_body = _collect_local_mutated_vars(body)
        if a_nm in mut_in_body or b_nm in mut_in_body:
            return None
        then_br = body.then_branch
        if isinstance(then_br, CBlock):
            if len(then_br.stmts) != 1:
                return None
            then_br = then_br.stmts[0]
        if not isinstance(then_br, CReturn):
            return None
        if then_br.value is not None:
            if not self._expr_is_load_cse_safe(then_br.value):
                return None
            for e in _walk_exprs(CExprStmt(then_br.value)):
                if isinstance(e, CIdent) and e.name == c_name:
                    return None
        out: List[str] = []
        if hi_expr is not None:
            saved_pre = self.pre
            self.pre = []
            try:
                hv, ht = self._emit_expr(hi_expr)
                out.extend(self.pre)
            finally:
                self.pre = saved_pre
            if zc_ty.startswith("u"):
                hi_v = self.L.fresh("_hi")
                out.append(f"{hi_v}: {zc_ty} := {self._coerce(hv, ht, zc_ty)}")
            else:
                hir_v = self.L.fresh("_hir")
                hi_v = self.L.fresh("_hi")
                out.append(f"{hir_v}: {zc_ty} := {self._coerce(hv, ht, zc_ty)}")
                out.append(f"{hi_v}: {zc_ty} := ({hir_v} < 0{zc_ty}) ? 0{zc_ty} : {hir_v}")
            len_tok = f"u64({hi_v})"
        else:
            if end_v is None or end_v <= 0:
                return None
            len_tok = f"{end_v}u64"
        out.append(f"if mmu_memcmp({av.zc_name}, {bv.zc_name}, {len_tok}) != 0i32 {{")
        for sl in self._emit_stmt(body.then_branch):
            out.append(f"    {sl}")
        out.append("}")
        return out

    def _try_emit_three_way_branchless(self, stmt: CIf, elif_stmt: Optional[CIf]) -> Optional[List[str]]:
        if elif_stmt is None or elif_stmt.else_branch is None:
            return None
        c1, c2 = stmt.cond, elif_stmt.cond
        if not (isinstance(c1, CBinOp) and isinstance(c2, CBinOp)):
            return None
        if c1.op not in ("<", ">") or c2.op not in ("<", ">"):
            return None
        a_expr, b_expr = c1.left, c1.right
        if self._ast_expr_eq(c2.left, a_expr) and self._ast_expr_eq(c2.right, b_expr):
            if c1.op == "<" and c2.op == ">":
                lt_br, gt_br = stmt.then_branch, elif_stmt.then_branch
            elif c1.op == ">" and c2.op == "<":
                lt_br, gt_br = elif_stmt.then_branch, stmt.then_branch
            else:
                return None
        elif self._ast_expr_eq(c2.left, b_expr) and self._ast_expr_eq(c2.right, a_expr):
            if c1.op == "<" and c2.op == "<":
                lt_br, gt_br = stmt.then_branch, elif_stmt.then_branch
            elif c1.op == ">" and c2.op == ">":
                lt_br, gt_br = elif_stmt.then_branch, stmt.then_branch
            else:
                return None
        else:
            return None
        if not (self._expr_is_load_cse_safe(a_expr) and self._expr_is_load_cse_safe(b_expr)):
            return None

        def _stmt_always_exits(st: Optional[CStmt]) -> bool:
            if isinstance(st, (CReturn, CBreak, CContinue, CGoto)):
                return True
            if isinstance(st, CBlock):
                return bool(st.stmts) and _stmt_always_exits(st.stmts[-1])
            if isinstance(st, CIf):
                return _stmt_always_exits(st.then_branch) and _stmt_always_exits(st.else_branch)
            return False

        def _is_const_null_or_int(ex: CExpr) -> bool:
            if isinstance(ex, CIntLit):
                return True
            if isinstance(ex, CIdent) and ex.name == "NULL":
                return True
            if isinstance(ex, CCast):
                return _is_const_null_or_int(ex.expr)
            return False

        def _unwrap_branch(br: Optional[CStmt]) -> Optional[Tuple[str, CExpr, Optional[Tuple[str, CExpr, CStmt]]]]:
            stmts = br.stmts if isinstance(br, CBlock) else ([br] if br is not None else [])
            if len(stmts) == 1:
                cur = stmts[0]
                if isinstance(cur, CExprStmt) and isinstance(cur.expr, CAssign):
                    if cur.expr.op == "=" and isinstance(cur.expr.target, CIdent):
                        return (cur.expr.target.name, cur.expr.value, None)
                return None
            if len(stmts) == 2:
                g_st, a_st = stmts[0], stmts[1]
                if not (isinstance(a_st, CExprStmt) and isinstance(a_st.expr, CAssign)):
                    return None
                if not (a_st.expr.op == "=" and isinstance(a_st.expr.target, CIdent)):
                    return None
                dst_n, ev = a_st.expr.target.name, a_st.expr.value
                if not (isinstance(g_st, CIf) and g_st.else_branch is None and isinstance(g_st.cond, CBinOp)):
                    return None
                if g_st.cond.op not in ("==", "!=") or not _stmt_always_exits(g_st.then_branch):
                    return None
                xl, xr = g_st.cond.left, g_st.cond.right
                if self._ast_expr_eq(xl, ev) and _is_const_null_or_int(xr):
                    return (dst_n, ev, (g_st.cond.op, xr, g_st.then_branch))
                if self._ast_expr_eq(xr, ev) and _is_const_null_or_int(xl):
                    return (dst_n, ev, (g_st.cond.op, xl, g_st.then_branch))
            return None

        lt_a = _unwrap_branch(lt_br)
        gt_a = _unwrap_branch(gt_br)
        if lt_a is None or gt_a is None or lt_a[0] != gt_a[0]:
            return None
        dst_nm, e_lt, lt_guard = lt_a
        _, e_gt, gt_guard = gt_a
        if (lt_guard is None) != (gt_guard is None):
            return None
        if lt_guard is not None and gt_guard is not None:
            if lt_guard[0] != gt_guard[0] or not self._ast_expr_eq(lt_guard[1], gt_guard[1]):
                return None
        if dst_nm not in self.vars or dst_nm in self.addr_taken:
            return None
        dst_v = self.vars[dst_nm]
        if dst_v.in_mem or dst_v.native_array_len is not None:
            return None

        c_mut = _collect_local_mutated_vars(CExprStmt(c1))
        derefed_ptrs: Set[str] = set()
        for e in _walk_exprs(CExprStmt(c1)):
            if (
                isinstance(e, CMember)
                and e.is_arrow
                and isinstance(e.base, CIdent)
                and e.base.name not in c_mut
                and e.base.name not in self.addr_taken
                and e.base.name in self.vars
                and not self.vars[e.base.name].in_mem
            ):
                derefed_ptrs.add(e.base.name)

        def _is_safe_val(ex: CExpr) -> bool:
            if isinstance(ex, CIntLit):
                return True
            if isinstance(ex, CIdent):
                return (
                    ex.name in self.vars
                    and not self.vars[ex.name].in_mem
                    and self.vars[ex.name].native_array_len is None
                )
            if isinstance(ex, CMember) and ex.is_arrow and isinstance(ex.base, CIdent):
                return ex.base.name in derefed_ptrs
            return False

        if not (_is_safe_val(e_lt) and _is_safe_val(e_gt)):
            return None

        _INT_TYS = {"i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"}
        _RANK = {"i32": 1, "u32": 2, "i64": 3, "u64": 4}
        saved_pre = self.pre
        self.pre = []
        k_val = ""
        k_ty = ""
        pre_k: List[str] = []
        try:
            av, ta = self._emit_expr(a_expr)
            pre_a = list(self.pre)
            self.pre = []
            bv, tb = self._emit_expr(b_expr)
            pre_b = list(self.pre)
            self.pre = []
            if ta not in _INT_TYS or tb not in _INT_TYS:
                return None
            pa = "i32" if ta in ("i8", "i16", "u8", "u16") else ta
            pb = "i32" if tb in ("i8", "i16", "u8", "u16") else tb
            cty = pa if _RANK[pa] >= _RANK[pb] else pb
            vl, tl = self._emit_expr(e_lt)
            pre_l = list(self.pre)
            self.pre = []
            vg, tg = self._emit_expr(e_gt)
            pre_g = list(self.pre)
            self.pre = []
            if tl == "void" or tg == "void":
                return None
            if lt_guard is not None:
                k_val, k_ty = self._emit_expr(lt_guard[1])
                pre_k = list(self.pre)
                self.pre = []
                if k_ty == "void":
                    return None
        finally:
            self.pre = saved_pre

        twa = self.L.fresh("_twa")
        twb = self.L.fresh("_twb")
        twl = self.L.fresh("_twl")
        twg = self.L.fresh("_twg")
        dst_ty = dst_v.zc_type

        # Coalesce adjacent u32 field loads (e.g. `cur->left` & `cur->right`) into a single
        # hoisted u64 load issued in parallel with the key load so LLVM/GCC emits `ldp + csel`
        # instead of sinking the child load behind `csel` (+4-5 cycles/hop on pointer chases).
        _tw_pair_load: Optional[Tuple[str, str, bool]] = None
        if dst_ty == "u32" and tl == "u32" and tg == "u32" and not pre_l and not pre_g:
            def _parse_mmu_u32_load(expr_s: str) -> Optional[Tuple[str, int]]:
                s = expr_s.strip()
                if not (s.startswith("mmu_ld_u32(") and s.endswith(")")):
                    return None
                inner = s[len("mmu_ld_u32("):-1].strip()
                if inner.startswith("(") and inner.endswith(")"):
                    inner = inner[1:-1].strip()
                m_off = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*\+%\s*(\d+)u32", inner)
                if m_off:
                    return m_off.group(1), int(m_off.group(2))
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", inner):
                    return inner, 0
                return None

            pl_info = _parse_mmu_u32_load(vl)
            pg_info = _parse_mmu_u32_load(vg)
            if pl_info is not None and pg_info is not None and pl_info[0] == pg_info[0]:
                base_nm, off_l = pl_info
                off_g = pg_info[1]
                if abs(off_g - off_l) == 4:
                    min_off = min(off_l, off_g)
                    addr_s = base_nm if min_off == 0 else f"({base_nm} +% {min_off}u32)"
                    twlr = self.L.fresh("_twlr")
                    _tw_pair_load = (twlr, f"mmu_ld_u64({addr_s})", off_l < off_g)

        out: List[str] = []
        out.extend(pre_a)
        out.extend(pre_b)
        out.append(f"{twa}: {cty} := {self._coerce(av, ta, cty)}")
        out.append(f"{twb}: {cty} := {self._coerce(bv, tb, cty)}")
        if _tw_pair_load is not None:
            out.append(f"{_tw_pair_load[0]}: u64 := {_tw_pair_load[1]}")
        out.append(f"if ({twa} == {twb}) {{")
        for sl in self._emit_stmt(elif_stmt.else_branch):
            out.append(f"    {sl}")
        out.append("} else {")
        for pl in pre_l:
            out.append(f"    {pl}")
        for pl in pre_g:
            out.append(f"    {pl}")
        if _tw_pair_load is not None:
            _lr_nm, _, _l_is_lo = _tw_pair_load
            vl_em = f"u32({_lr_nm})" if _l_is_lo else f"u32({_lr_nm} >> 32u64)"
            vg_em = f"u32({_lr_nm} >> 32u64)" if _l_is_lo else f"u32({_lr_nm})"
        else:
            vl_em = self._coerce(vl, tl, dst_ty)
            vg_em = self._coerce(vg, tg, dst_ty)
        if lt_guard is not None and gt_guard is not None:
            for pl in pre_k:
                out.append(f"    {pl}")
            twn = self.L.fresh("_twn")
            out.append(f"    {twl}: {dst_ty} := {vl_em}")
            out.append(f"    {twg}: {dst_ty} := {vg_em}")
            out.append(f"    {twn}: {dst_ty} := ((({twa} < {twb})) ? ({twl}) : ({twg}))")
            out.append(f"    if ({twn} {lt_guard[0]} {self._coerce(k_val, k_ty, dst_ty)}) {{")
            out.append(f"        if ({twa} < {twb}) {{")
            for sl in self._emit_stmt(lt_guard[2]):
                out.append(f"            {sl}")
            out.append("        } else {")
            for sl in self._emit_stmt(gt_guard[2]):
                out.append(f"            {sl}")
            out.append("        }")
            out.append("    }")
            out.append(f"    {dst_v.zc_name} = {twn}")
        else:
            out.append(f"    {twl}: {dst_ty} := {vl_em}")
            out.append(f"    {twg}: {dst_ty} := {vg_em}")
            out.append(f"    {dst_v.zc_name} = ((({twa} < {twb})) ? ({twl}) : ({twg}))")
        out.append("}")
        return out

    def _match_bytematch_word_scan(self, stmt: CWhile) -> Optional[Tuple[str, str, str]]:
        """Match `while (p < lim && *a == *b) { a++; b++; }` on non-escaped u8* locals."""
        cond = stmt.cond
        if not isinstance(cond, CBinOp) or cond.op != "&&":
            return None
        c_lt, c_eq = cond.left, cond.right
        if not (isinstance(c_lt, CBinOp) and c_lt.op == "<" and isinstance(c_lt.left, CIdent) and isinstance(c_lt.right, CIdent)):
            return None
        if not (isinstance(c_eq, CBinOp) and c_eq.op == "=="):
            return None
        if not (
            isinstance(c_eq.left, CUnaryOp) and c_eq.left.op == "*" and isinstance(c_eq.left.operand, CIdent)
            and isinstance(c_eq.right, CUnaryOp) and c_eq.right.op == "*" and isinstance(c_eq.right.operand, CIdent)
        ):
            return None
        p_nm, lim_nm = c_lt.left.name, c_lt.right.name
        a_nm, b_nm = c_eq.left.operand.name, c_eq.right.operand.name
        if a_nm == b_nm or p_nm not in (a_nm, b_nm) or lim_nm in (a_nm, b_nm):
            return None
        other_nm = b_nm if p_nm == a_nm else a_nm
        body_stmts = stmt.body.stmts if isinstance(stmt.body, CBlock) else ([stmt.body] if stmt.body is not None else [])
        if len(body_stmts) != 2:
            return None
        inc_set: Set[str] = set()
        for bs in body_stmts:
            if not isinstance(bs, CExprStmt):
                return None
            ex = bs.expr
            if isinstance(ex, CUnaryOp) and ex.op in ("++", "post++") and isinstance(ex.operand, CIdent):
                inc_set.add(ex.operand.name)
            elif isinstance(ex, CAssign) and ex.op == "+=" and isinstance(ex.target, CIdent) and self.L.layout.eval_const(ex.value) == 1:
                inc_set.add(ex.target.name)
            else:
                return None
        if inc_set != {a_nm, b_nm}:
            return None
        for nm in (p_nm, other_nm, lim_nm):
            if nm not in self.vars or nm in self.addr_taken:
                return None
            vv = self.vars[nm]
            if vv.in_mem or vv.is_ref_scalar or vv.native_array_len is not None or not self._is_u8_ptr_ctype(vv.c_type):
                return None
        return (p_nm, other_nm, lim_nm)

    def _try_emit_bytematch_word_scan(self, stmt: CWhile) -> Optional[List[str]]:
        matched = self._match_bytematch_word_scan(stmt)
        if matched is None:
            return None
        p_nm, other_nm, lim_nm = matched
        pv = self.vars[p_nm].zc_name
        ov = self.vars[other_nm].zc_name
        lv = self.vars[lim_nm].zc_name
        ml = self.L.fresh("_ml")
        if p_nm == self._aara_inc_var:
            return [
                f"{ml}: u32 := mmu_match_u8({pv}, {ov}, {lv})",
                f"if {ml} > 0u32 {{",
                f"    {pv} = {pv} + {ml}",
                f"    {ov} = {ov} +% {ml}",
                "}",
            ]
        return [
            f"{ml}: u32 := mmu_match_u8({pv}, {ov}, {lv})",
            f"{pv} = {pv} +% {ml}",
            f"{ov} = {ov} +% {ml}",
        ]

    def _is_fully_overwritten_local_in_stmts(self, zc_var_name: str, stmts: Sequence[CStmt]) -> bool:
        """True iff uninit local `zc_var_name` has every element/field assigned straight-line before any read."""
        def _expr_mentions(ex: Optional[CExpr], nm: str) -> bool:
            if ex is None:
                return False
            return any(isinstance(e, CIdent) and e.name == nm for e in _walk_exprs(CExprStmt(ex)))

        def _check_seq(seq: Sequence[CStmt]) -> bool:
            decl_idx = -1
            decl_stmt: Optional[CVarDecl] = None
            for idx, s in enumerate(seq):
                if isinstance(s, CBlock) and _check_seq(s.stmts):
                    return True
                if isinstance(s, CVarDecl) and s.init is None and _safe_id(s.name) == zc_var_name:
                    decl_idx = idx
                    decl_stmt = s
                    break
            if decl_stmt is None:
                return False
            c_nm = decl_stmt.name
            ty = decl_stmt.type
            if len(ty.array_dims) == 1 and ty.array_dims[0] is not None and ty.array_dims[0] > 0 and ty.array_dims[0] <= 64:
                n_elems = ty.array_dims[0]
                written: Set[int] = set()
                for s in seq[decl_idx + 1:]:
                    if isinstance(s, CExprStmt) and isinstance(s.expr, CAssign) and s.expr.op == "=":
                        tgt = s.expr.target
                        if isinstance(tgt, CIndex) and isinstance(tgt.base, CIdent) and tgt.base.name == c_nm:
                            if _expr_mentions(s.expr.value, c_nm) or _expr_mentions(tgt.index, c_nm):
                                return False
                            iv = self.L.layout.eval_const(tgt.index)
                            if iv is not None and 0 <= iv < n_elems:
                                written.add(iv)
                                if len(written) == n_elems:
                                    return True
                                continue
                    break
                return len(written) == n_elems
            if ty.kind == "struct" and ty.ptr_depth == 0 and not ty.array_dims and ty.name:
                flds = self.L.layout._fields_of(ty)
                if not flds or len(flds) > 32:
                    return False
                all_fnames = {f.name for f in flds if f.name}
                if len(all_fnames) != len(flds):
                    return False
                written_f: Set[str] = set()
                for s in seq[decl_idx + 1:]:
                    if isinstance(s, CExprStmt) and isinstance(s.expr, CAssign) and s.expr.op == "=":
                        tgt = s.expr.target
                        if isinstance(tgt, CMember) and not tgt.is_arrow and isinstance(tgt.base, CIdent) and tgt.base.name == c_nm:
                            if _expr_mentions(s.expr.value, c_nm):
                                return False
                            if tgt.field in all_fnames:
                                written_f.add(tgt.field)
                                if written_f == all_fnames:
                                    return True
                                continue
                    break
                return written_f == all_fnames
            return False

        return _check_seq(stmts)

    def _is_redundant_zero_init_for(self, decl_stmt: CStmt, next_stmt: CStmt) -> bool:
        if not isinstance(decl_stmt, CVarDecl) or decl_stmt.init is not None:
            return False
        if (self.fn.name, decl_stmt.name) not in self.L.native_array_locals:
            return False
        if not isinstance(next_stmt, CFor):
            return False
        _elem_zc, arr_n = self.L.native_array_locals[(self.fn.name, decl_stmt.name)]
        counted = self._match_counted_for(next_stmt)
        if counted is None:
            return False
        c_idx, _c_ty, _zc_ty, lo_v, end_v, hi_expr = counted
        if hi_expr is not None or lo_v != 0 or end_v != arr_n:
            return False
        body_stmts = next_stmt.body.stmts if isinstance(next_stmt.body, CBlock) else ([next_stmt.body] if next_stmt.body is not None else [])
        if len(body_stmts) != 1:
            return False
        bs = body_stmts[0]
        if not isinstance(bs, CExprStmt) or not isinstance(bs.expr, CAssign) or bs.expr.op != "=":
            return False
        tgt = bs.expr.target
        if not (isinstance(tgt, CIndex) and isinstance(tgt.base, CIdent) and tgt.base.name == decl_stmt.name and isinstance(tgt.index, CIdent) and tgt.index.name == c_idx):
            return False
        rv = self.L.layout.eval_const(bs.expr.value)
        return rv == 0

    def _is_loop_invariant_bound(self, expr: CExpr, mutated: Set[str]) -> bool:
        for e in _walk_exprs(CExprStmt(expr)):
            if isinstance(e, (CCall, CAssign, CMember, CIndex, CStmtExpr, CInitList)):
                return False
            if isinstance(e, CUnaryOp) and e.op in ("*", "++", "--", "post++", "post--", "&"):
                return False
            if isinstance(e, CIdent):
                if e.name in self.L.layout.enum_consts:
                    continue
                if e.name not in self.vars:
                    return False
                v = self.vars[e.name]
                if v.in_mem or v.is_ref_scalar or e.name in mutated or e.name in self.addr_taken:
                    return False
        return True

    def _match_counted_for(self, stmt: CFor) -> Optional[Tuple[str, CType, str, int, Optional[int], Optional[CExpr]]]:
        if not isinstance(stmt.init, CVarDecl) or stmt.init.is_static or stmt.init.init is None:
            return None
        vname = stmt.init.name
        if vname in self.addr_taken or vname in self.vars:
            return None
        cty = stmt.init.type
        if cty.ptr_depth != 0 or cty.array_dims:
            return None
        zc_ty = self.L.layout.scalar_zc_type(cty)
        if zc_ty not in ("i32", "i64", "u32", "u64"):
            return None
        lo = self.L.layout.eval_const(stmt.init.init)
        if lo is None or (zc_ty.startswith("u") and lo < 0):
            return None
        if not (isinstance(stmt.cond, CBinOp) and stmt.cond.op in ("<", "<=")):
            return None
        if not (isinstance(stmt.cond.left, CIdent) and stmt.cond.left.name == vname):
            return None
        # Step must be exact unit increment: v++, ++v, v += 1, or v = v + 1
        st = stmt.step
        is_inc = False
        if isinstance(st, CUnaryOp) and st.op in ("++", "post++") and isinstance(st.operand, CIdent) and st.operand.name == vname:
            is_inc = True
        elif isinstance(st, CAssign) and isinstance(st.target, CIdent) and st.target.name == vname:
            if st.op == "+=" and self.L.layout.eval_const(st.value) == 1:
                is_inc = True
            elif st.op == "=" and isinstance(st.value, CBinOp) and st.value.op == "+":
                l_id = isinstance(st.value.left, CIdent) and st.value.left.name == vname and self.L.layout.eval_const(st.value.right) == 1
                r_id = isinstance(st.value.right, CIdent) and st.value.right.name == vname and self.L.layout.eval_const(st.value.left) == 1
                is_inc = l_id or r_id
        if not is_inc:
            return None
        # Reject if body mutates or takes the address of `vname`
        if stmt.body is not None:
            for e in _walk_exprs(stmt.body):
                if isinstance(e, CAssign) and isinstance(e.target, CIdent) and e.target.name == vname:
                    return None
                if isinstance(e, CUnaryOp) and e.op in ("++", "--", "post++", "post--", "&") and isinstance(e.operand, CIdent) and e.operand.name == vname:
                    return None
        hi = self.L.layout.eval_const(stmt.cond.right)
        _max_for_ty = {
            "i32": 2147483647,
            "u32": 0xFFFFFFFF,
            "i64": 0x7FFFFFFFFFFFFFFF,
            "u64": 0xFFFFFFFFFFFFFFFF,
        }
        if hi is not None:
            end_v = hi if stmt.cond.op == "<" else hi + 1
            if end_v < lo or end_v > _max_for_ty[zc_ty]:
                return None
            if zc_ty.startswith("u") and end_v < 0:
                return None
            if zc_ty.startswith("i") and lo < (-(_max_for_ty[zc_ty] + 1)):
                return None
            return (vname, cty, zc_ty, lo, end_v, None)
        # Runtime loop-invariant `<` bound with lo == 0
        if lo == 0 and stmt.cond.op == "<":
            mutated = _collect_local_mutated_vars(stmt.body)
            if self._is_loop_invariant_bound(stmt.cond.right, mutated):
                return (vname, cty, zc_ty, 0, None, stmt.cond.right)
        return None

    @staticmethod
    def _has_direct_continue(st: Optional[CStmt]) -> bool:
        if st is None or isinstance(st, (CWhile, CDoWhile, CFor)):
            return False
        if isinstance(st, CContinue):
            return True
        if isinstance(st, CBlock):
            return any(_FlatFnEmitter._has_direct_continue(s) for s in st.stmts)
        if isinstance(st, CIf):
            return _FlatFnEmitter._has_direct_continue(st.then_branch) or _FlatFnEmitter._has_direct_continue(st.else_branch)
        if isinstance(st, CSwitch):
            return any(_FlatFnEmitter._has_direct_continue(cs) for c in st.cases for cs in c.stmts)
        if isinstance(st, CLabel):
            return _FlatFnEmitter._has_direct_continue(st.stmt)
        return False

    @staticmethod
    def _split_and_conjuncts(e: CExpr) -> List[CExpr]:
        if isinstance(e, CBinOp) and e.op == "&&":
            return _FlatFnEmitter._split_and_conjuncts(e.left) + _FlatFnEmitter._split_and_conjuncts(e.right)
        return [e]

    def _match_step_stmt(self, st: CStmt, vname: str) -> Optional[Tuple[str, int]]:
        if not isinstance(st, CExprStmt):
            return None
        e = st.expr
        if isinstance(e, CUnaryOp) and e.op in ("--", "post--") and isinstance(e.operand, CIdent) and e.operand.name == vname:
            return ("dec", 1)
        if isinstance(e, CUnaryOp) and e.op in ("++", "post++") and isinstance(e.operand, CIdent) and e.operand.name == vname:
            return ("inc", 1)
        if isinstance(e, CAssign) and isinstance(e.target, CIdent) and e.target.name == vname:
            if e.op == "-=":
                k = self.L.layout.eval_const(e.value)
                if k is not None and k >= 1:
                    return ("dec", k)
            elif e.op == "+=":
                k = self.L.layout.eval_const(e.value)
                if k is not None and k >= 1:
                    return ("inc", k)
            elif e.op == "=" and isinstance(e.value, CBinOp):
                if e.value.op == "-" and isinstance(e.value.left, CIdent) and e.value.left.name == vname:
                    k = self.L.layout.eval_const(e.value.right)
                    if k is not None and k >= 1:
                        return ("dec", k)
                elif e.value.op == "+":
                    if isinstance(e.value.left, CIdent) and e.value.left.name == vname:
                        k = self.L.layout.eval_const(e.value.right)
                        if k is not None and k >= 1:
                            return ("inc", k)
                    if isinstance(e.value.right, CIdent) and e.value.right.name == vname:
                        k = self.L.layout.eval_const(e.value.left)
                        if k is not None and k >= 1:
                            return ("inc", k)
        return None

    @staticmethod
    def _is_pure_no_exit_stmt(st: CStmt) -> bool:
        if not isinstance(st, CExprStmt):
            return False
        return not any(isinstance(e, CCall) for e in _walk_exprs(st))

    def _match_aara_while(self, stmt: CWhile) -> Optional[Tuple[str, str, int, int]]:
        if self.goto_sm_lbl is not None or self._has_direct_continue(stmt.body):
            return None
        stmts = stmt.body.stmts if isinstance(stmt.body, CBlock) else ([stmt.body] if stmt.body is not None else [])
        if not stmts:
            return None
        c0 = self._split_and_conjuncts(stmt.cond)[0]
        if not (isinstance(c0, CBinOp) and isinstance(c0.left, CIdent)):
            return None
        vname = c0.left.name
        if vname not in self.vars or vname in self.addr_taken:
            return None
        v = self.vars[vname]
        if v.in_mem or v.is_ref_scalar or v.native_array_len is not None:
            return None
        if v.zc_type not in ("i32", "i64", "u32", "u64"):
            return None
        step_idx: Optional[int] = None
        step_info: Optional[Tuple[str, int]] = None
        if self._match_step_stmt(stmts[-1], vname) is not None:
            step_idx = len(stmts) - 1
            step_info = self._match_step_stmt(stmts[-1], vname)
        elif len(stmts) >= 2 and self._is_pure_no_exit_stmt(stmts[-1]) and self._match_step_stmt(stmts[-2], vname) is not None:
            step_idx = len(stmts) - 2
            step_info = self._match_step_stmt(stmts[-2], vname)
        if step_idx is None or step_info is None:
            return None
        # Ensure `vname` is never mutated in cond or any other statement
        if vname in _collect_local_mutated_vars(CExprStmt(stmt.cond)):
            return None
        for idx_s, s_other in enumerate(stmts):
            if idx_s == step_idx:
                continue
            if vname in _collect_local_mutated_vars(s_other):
                return None
        direction, k = step_info
        if direction == "dec" and c0.op in (">", ">="):
            if v.c_type.is_pointer:
                return None
            c_rhs = self.L.layout.eval_const(c0.right)
            if c_rhs is None or c_rhs < 0:
                return None
            if v.zc_type.startswith("u"):
                if not ((c0.op == ">=" and c_rhs >= k) or (c0.op == ">" and c_rhs >= k - 1)):
                    return None
            else:
                if k > 1048576:
                    return None
            return (vname, "dec", k, step_idx)
        if direction == "inc" and c0.op == "<" and k == 1:
            if v.c_type.is_pointer and max(1, self.L.layout.sizeof_type(v.c_type.pointee())) != 1:
                return None
            c_rhs = self.L.layout.eval_const(c0.right)
            if c_rhs is not None:
                _max_ty = {"i32": 2147483647, "u32": 0xFFFFFFFF, "i64": 0x7FFFFFFFFFFFFFFF, "u64": 0xFFFFFFFFFFFFFFFF}
                if c_rhs < 0 or c_rhs > _max_ty[v.zc_type]:
                    return None
                return (vname, "inc", 1, step_idx)
            if isinstance(c0.right, CIdent) and c0.right.name in self.vars and c0.right.name != vname:
                end_nm = c0.right.name
                ev = self.vars[end_nm]
                if ev.in_mem or ev.is_ref_scalar or ev.native_array_len is not None or ev.zc_type != v.zc_type:
                    return None
                if end_nm in _collect_local_mutated_vars(stmt.body) or end_nm in _collect_local_mutated_vars(CExprStmt(stmt.cond)):
                    return None
                return (vname, "inc", 1, step_idx)
        return None

    def _match_aara_while_multipath(self, stmt: CWhile) -> Optional[Tuple[str, str, int, Optional[str]]]:
        """Match `while (v < end && ...)` or `while (v <= end && ...)` with strict +k progress on all non-exiting paths."""
        if self.goto_sm_lbl is not None:
            return None
        c0 = self._split_and_conjuncts(stmt.cond)[0]
        if not (isinstance(c0, CBinOp) and c0.op in ("<", "<=") and isinstance(c0.left, CIdent)):
            return None
        vname = c0.left.name
        if vname not in self.vars or vname in self.addr_taken:
            return None
        v = self.vars[vname]
        if v.in_mem or v.is_ref_scalar or v.native_array_len is not None:
            return None
        if v.zc_type not in ("i32", "i64", "u32", "u64"):
            return None
        if v.c_type.is_pointer and max(1, self.L.layout.sizeof_type(v.c_type.pointee())) != 1:
            return None
        if vname in _collect_local_mutated_vars(CExprStmt(stmt.cond)):
            return None
        _max_ty = {"i32": 2147483647, "u32": 0xFFFFFFFF, "i64": 0x7FFFFFFFFFFFFFFF, "u64": 0xFFFFFFFFFFFFFFFF}
        c_rhs = self.L.layout.eval_const(c0.right)
        end_nm: Optional[str] = None
        if c_rhs is not None:
            if c_rhs < 0 or c_rhs > _max_ty[v.zc_type]:
                return None
        elif isinstance(c0.right, CIdent) and c0.right.name in self.vars and c0.right.name != vname:
            end_nm = c0.right.name
            ev = self.vars[end_nm]
            if ev.in_mem or ev.is_ref_scalar or ev.native_array_len is not None or ev.zc_type != v.zc_type:
                return None
            if end_nm in _collect_local_mutated_vars(stmt.body) or end_nm in _collect_local_mutated_vars(CExprStmt(stmt.cond)):
                return None
        else:
            return None

        def _has_direct_cont(node: Optional[CStmt]) -> bool:
            if node is None:
                return False
            if isinstance(node, CContinue):
                return True
            if isinstance(node, CBlock):
                return any(_has_direct_cont(x) for x in node.stmts)
            if isinstance(node, CIf):
                return _has_direct_cont(node.then_branch) or _has_direct_cont(node.else_branch)
            return False

        def _uncond_postinc_count(ex: Optional[CExpr]) -> Optional[int]:
            """Return count of unconditional `vname++` / `++vname` mutations in `ex`, or None if any other mutation occurs."""
            if ex is None:
                return 0
            if isinstance(ex, CUnaryOp) and ex.op in ("++", "post++") and isinstance(ex.operand, CIdent) and ex.operand.name == vname:
                return 1
            if isinstance(ex, CUnaryOp):
                if ex.op in ("--", "post--") and isinstance(ex.operand, CIdent) and ex.operand.name == vname:
                    return None
                return _uncond_postinc_count(ex.operand)
            if isinstance(ex, CCast):
                return _uncond_postinc_count(ex.expr)
            if isinstance(ex, CBinOp):
                if ex.op in ("&&", "||"):
                    if vname in _collect_local_mutated_vars(CExprStmt(ex)):
                        return None
                    return 0
                lc = _uncond_postinc_count(ex.left)
                rc = _uncond_postinc_count(ex.right)
                return (lc + rc) if (lc is not None and rc is not None) else None
            if isinstance(ex, CTernary):
                if vname in _collect_local_mutated_vars(CExprStmt(ex)):
                    return None
                return 0
            if isinstance(ex, CAssign):
                if isinstance(ex.target, CIdent) and ex.target.name == vname:
                    return None
                lc = _uncond_postinc_count(ex.target)
                rc = _uncond_postinc_count(ex.value)
                return (lc + rc) if (lc is not None and rc is not None) else None
            if isinstance(ex, CIndex):
                bc = _uncond_postinc_count(ex.base)
                ic = _uncond_postinc_count(ex.index)
                return (bc + ic) if (bc is not None and ic is not None) else None
            if isinstance(ex, CMember):
                return _uncond_postinc_count(ex.base)
            if isinstance(ex, CCall):
                if vname in _collect_local_mutated_vars(CExprStmt(ex)):
                    return None
                return 0
            if vname in _collect_local_mutated_vars(CExprStmt(ex)):
                return None
            return 0

        def _inner_while_monotone_inc(ws: CWhile) -> bool:
            if vname in _collect_local_mutated_vars(CExprStmt(ws.cond)):
                return False
            w_muts = _collect_local_mutated_vars(ws.body)
            if vname not in w_muts:
                return True
            for e in _walk_exprs(ws.body):
                if isinstance(e, CAssign) and isinstance(e.target, CIdent) and e.target.name == vname:
                    if e.op != "+=":
                        return False
                    kv = self.L.layout.eval_const(e.value)
                    if kv is None or kv < 1 or kv > 65536:
                        return False
                elif isinstance(e, CUnaryOp) and e.op in ("--", "post--") and isinstance(e.operand, CIdent) and e.operand.name == vname:
                    return False
                elif isinstance(e, CUnaryOp) and e.op in ("++", "post++") and isinstance(e.operand, CIdent) and e.operand.name == vname:
                    continue
                elif isinstance(e, CUnaryOp) and e.op == "&" and isinstance(e.operand, CIdent) and e.operand.name == vname:
                    return False
            return True

        def _check_paths(stmts_in: Sequence[CStmt], already_prog: bool) -> Tuple[bool, bool, int]:
            prog = already_prog
            step_acc = 0
            for s in stmts_in:
                if isinstance(s, (CReturn, CBreak, CGoto)):
                    return (True, True, step_acc)
                if isinstance(s, CContinue):
                    return (prog, True, step_acc)
                if isinstance(s, CBlock):
                    ok_b, prog_b, st_b = _check_paths(s.stmts, prog)
                    if not ok_b:
                        return (False, False, 0)
                    prog = prog_b
                    step_acc += st_b
                    continue
                if isinstance(s, CExprStmt):
                    ex = s.expr
                    if isinstance(ex, CUnaryOp) and ex.op in ("++", "post++") and isinstance(ex.operand, CIdent) and ex.operand.name == vname:
                        prog = True
                        step_acc += 1
                        continue
                    if isinstance(ex, CAssign) and ex.op == "+=" and isinstance(ex.target, CIdent) and ex.target.name == vname:
                        kv = self.L.layout.eval_const(ex.value)
                        if kv is not None and 1 <= kv <= 65536:
                            prog = True
                            step_acc += kv
                            continue
                        return (False, False, 0)
                    pc = _uncond_postinc_count(ex)
                    if pc is not None and pc >= 1:
                        prog = True
                        step_acc += pc
                        continue
                    if vname in _collect_local_mutated_vars(s):
                        return (False, False, 0)
                    continue
                if isinstance(s, CIf):
                    if vname in _collect_local_mutated_vars(CExprStmt(s.cond)):
                        return (False, False, 0)
                    tb_list = s.then_branch.stmts if isinstance(s.then_branch, CBlock) else [s.then_branch]
                    eb_list = (
                        (s.else_branch.stmts if isinstance(s.else_branch, CBlock) else [s.else_branch])
                        if s.else_branch is not None
                        else []
                    )
                    ok_t, prog_t, st_t = _check_paths(tb_list, prog)
                    ok_e, prog_e, st_e = _check_paths(eb_list, prog)
                    if not (ok_t and ok_e):
                        return (False, False, 0)
                    prog = prog_t and prog_e
                    step_acc += max(st_t, st_e)
                    continue
                if isinstance(s, CWhile):
                    if vname not in _collect_local_mutated_vars(CExprStmt(s.cond)) and vname not in _collect_local_mutated_vars(s.body):
                        continue
                    inner_m = self._match_aara_while(s)
                    if inner_m is not None and inner_m[0] == vname and inner_m[1] == "inc" and inner_m[2] == 1:
                        continue
                    bm_m = self._match_bytematch_word_scan(s)
                    if bm_m is not None and bm_m[0] == vname:
                        continue
                    if prog and _inner_while_monotone_inc(s):
                        continue
                    return (False, False, 0)
                if isinstance(s, CVarDecl):
                    pc = _uncond_postinc_count(s.init)
                    if pc is None:
                        return (False, False, 0)
                    if pc >= 1:
                        prog = True
                        step_acc += pc
                    continue
                if vname in _collect_local_mutated_vars(s):
                    return (False, False, 0)
            return (True, prog, step_acc)

        body_stmts = stmt.body.stmts if isinstance(stmt.body, CBlock) else ([stmt.body] if stmt.body is not None else [])
        ok, progressed, max_step = _check_paths(body_stmts, False)
        if not (ok and progressed and 1 <= max_step <= 65536):
            return None
        if c_rhs is not None and (c_rhs > _max_ty[v.zc_type] - max_step):
            return None
        return (vname, c0.op, max_step, end_nm)

    def _match_aara_while_leading_exit(
        self, stmt: CWhile
    ) -> Optional[Tuple[str, str, int, Optional[str], CIf, List[CStmt]]]:
        """Match `while (pure_cond) { if (v >= end) { ...; goto/return/break; } rest... }`."""
        if self.goto_sm_lbl is not None or not isinstance(stmt.body, CBlock):
            return None
        stmts = stmt.body.stmts
        if len(stmts) < 2 or not isinstance(stmts[0], CIf):
            return None
        exit_if = stmts[0]
        if exit_if.else_branch is not None:
            return None
        ec = exit_if.cond
        if not (isinstance(ec, CBinOp) and ec.op in (">=", ">") and isinstance(ec.left, CIdent)):
            return None
        tb_stmts = exit_if.then_branch.stmts if isinstance(exit_if.then_branch, CBlock) else [exit_if.then_branch]
        if not tb_stmts or not isinstance(tb_stmts[-1], (CReturn, CGoto, CBreak)):
            return None
        if _collect_local_mutated_vars(CExprStmt(stmt.cond)):
            return None
        if any(isinstance(e, CCall) for e in _walk_exprs(CExprStmt(stmt.cond))):
            return None

        def _has_direct_break(node: Optional[CStmt]) -> bool:
            if node is None:
                return False
            if isinstance(node, CBreak):
                return True
            if isinstance(node, CBlock):
                return any(_has_direct_break(x) for x in node.stmts)
            if isinstance(node, CIf):
                return _has_direct_break(node.then_branch) or _has_direct_break(node.else_branch)
            return False

        rest = list(stmts[1:])
        if any(_has_direct_break(s) for s in rest):
            return None
        if any(_has_direct_break(s) for s in tb_stmts[:-1]):
            return None
        loop_op = "<" if ec.op == ">=" else "<="
        synth = CWhile(CBinOp(loop_op, ec.left, ec.right), CBlock(rest))
        mp = self._match_aara_while_multipath(synth)
        if mp is None:
            return None
        vname, _, max_step, end_nm = mp
        return (vname, loop_op, max_step, end_nm, exit_if, rest)

    def _emit_load_scalar(self, addr: str, ty: CType) -> Tuple[str, str]:
        if ty.ptr_depth == 0 and (ty.array_dims or ty.kind in ("struct", "union")):
            return addr, "u32"
        zc_ty = self.L.layout.scalar_zc_type(ty)
        def _raw_ld(t: str) -> str:
            if t == "bool":
                return f"(mmu_ld_u8({addr}) != 0u8)"
            if t in ("u8", "u16", "u32", "u64"):
                return f"mmu_ld_{t}({addr})"
            if t in ("i8", "i16", "i32", "i64"):
                uty = "u" + t[1:]
                return f"{t}(mmu_ld_{uty}({addr}))"
            if t in ("f32", "f64"):
                return f"mmu_ld_{t}({addr})"
            return f"mmu_ld_u32({addr})"
        if self._ld_cache_on and zc_ty in ("bool", "u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "f32", "f64"):
            ckey = (addr, zc_ty)
            hit = self._ld_cache.get(ckey)
            if hit is not None:
                return hit, zc_ty
            tmp = self.L.fresh("_ldc")
            self.pre.append(f"{tmp}: {zc_ty} := {_raw_ld(zc_ty)}")
            self._ld_cache[ckey] = tmp
            return tmp, zc_ty
        if zc_ty in ("bool", "u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "f32", "f64"):
            return _raw_ld(zc_ty), zc_ty
        return f"mmu_ld_u32({addr})", "u32"

    def _emit_mmu_copy_const(self, dst: str, src: str, sz: int, out: List[str], indent: str = "") -> None:
        # Fixed small offsets inside the 4 GiB PROT_NONE-guarded MMU arena trap in hardware on OOB;
        # staging into local temps makes every copy 100% overlap-safe with zero software branches.
        if sz == 1:
            out.append(f"{indent}mmu_st_u8({dst}, mmu_ld_u8({src}))")
        elif sz == 2:
            out.append(f"{indent}mmu_st_u16({dst}, mmu_ld_u16({src}))")
        elif sz == 4:
            out.append(f"{indent}mmu_st_u32({dst}, mmu_ld_u32({src}))")
        elif sz == 8:
            out.append(f"{indent}mmu_st_u64({dst}, mmu_ld_u64({src}))")
        elif sz in (16, 24):
            nw = sz // 8
            sv = self.L.fresh("_cps")
            dv = self.L.fresh("_cpd")
            out.append(f"{indent}{sv}: u32 := {src}")
            out.append(f"{indent}{dv}: u32 := {dst}")
            ts = []
            for wi in range(nw):
                tn = self.L.fresh("_cpw")
                ts.append(tn)
                off_s = f"({sv} +% {wi * 8}u32)" if wi else sv
                out.append(f"{indent}{tn}: u64 := mmu_ld_u64({off_s})")
            for wi, tn in enumerate(ts):
                off_d = f"({dv} +% {wi * 8}u32)" if wi else dv
                out.append(f"{indent}mmu_st_u64({off_d}, {tn})")
        else:
            out.append(f"{indent}mmu_memcpy({dst}, {src}, {sz}u64)")

    def _emit_store_scalar(self, addr: str, ty: CType, val: str, val_ty: str, out: List[str], indent: str = "") -> None:
        zc_ty = self.L.layout.scalar_zc_type(ty)
        if zc_ty == "bool":
            cv = f"(({self._coerce(val, val_ty, 'bool')}) ? 1u8 : 0u8)"
            out.append(f"{indent}mmu_st_u8({addr}, {cv})")
            return
        if ty.kind in ("struct", "union") and ty.ptr_depth == 0 and not ty.array_dims:
            sz = max(1, self.L.layout.sizeof_type(ty))
            src_u = self._coerce(val, val_ty, "u32")
            self._emit_mmu_copy_const(addr, src_u, sz, out, indent)
            return
        if zc_ty in ("u8", "u16", "u32", "u64"):
            cv = self._coerce(val, val_ty, zc_ty)
            out.append(f"{indent}mmu_st_{zc_ty}({addr}, {cv})")
            return
        if zc_ty in ("i8", "i16", "i32", "i64"):
            uty = "u" + zc_ty[1:]
            cv = self._coerce(val, val_ty, zc_ty)
            out.append(f"{indent}mmu_st_{uty}({addr}, {uty}({cv}))")
            return
        if zc_ty in ("f32", "f64"):
            cv = self._coerce(val, val_ty, zc_ty)
            out.append(f"{indent}mmu_st_{zc_ty}({addr}, {cv})")
            return
        out.append(f"{indent}mmu_st_u32({addr}, {self._coerce(val, val_ty, 'u32')})")

    def _emit_bitfield_load(self, addr: str, ty: CType, bit_off: int, bit_w: int) -> Tuple[str, str]:
        zc_ty = self.L.layout.scalar_zc_type(ty)
        sz = max(1, self.L.layout.sizeof_type(ty))
        uty = "u8" if sz == 1 else ("u16" if sz == 2 else ("u32" if sz == 4 else "u64"))
        ubits = sz * 8
        raw = f"mmu_ld_{uty}({addr})"
        mask = (1 << bit_w) - 1
        extracted = f"(({raw} >> {bit_off}{uty}) & {mask}{uty})"
        if zc_ty.startswith("i") and bit_w < ubits:
            shift = ubits - bit_w
            st = "i8" if sz == 1 else ("i16" if sz == 2 else ("i32" if sz == 4 else "i64"))
            return f"({zc_ty}(({st}({extracted} << {shift}{uty})) >> {shift}{st}))", zc_ty
        return self._coerce(extracted, uty, zc_ty), zc_ty

    def _emit_bitfield_store(self, addr: str, ty: CType, bit_off: int, bit_w: int, val: str, val_ty: str, out: List[str], indent: str = "") -> None:
        sz = max(1, self.L.layout.sizeof_type(ty))
        uty = "u8" if sz == 1 else ("u16" if sz == 2 else ("u32" if sz == 4 else "u64"))
        mask = (1 << bit_w) - 1
        shifted_mask = mask << bit_off
        full_mask = (1 << (sz * 8)) - 1
        inv_mask = full_mask ^ shifted_mask
        cur = f"mmu_ld_{uty}({addr})"
        v_u = self._coerce(val, val_ty, uty)
        new_val = f"(({cur} & {inv_mask}{uty}) | (({v_u} & {mask}{uty}) << {bit_off}{uty}))"
        out.append(f"{indent}mmu_st_{uty}({addr}, {new_val})")

    def _member_bitfield_info(self, expr: CMember) -> Optional[Tuple[str, CType, int, int]]:
        bt = self._infer_ctype(expr.base)
        if bt is None:
            return None
        st_ty = replace(bt, ptr_depth=bt.ptr_depth - 1) if (expr.is_arrow and bt.ptr_depth > 0) else bt
        bi = self.L.layout.bitfield_info(st_ty, expr.field)
        if bi is None or bi[2] is None or bi[3] is None:
            return None
        if expr.is_arrow or isinstance(expr.base, CCall):
            base_a, base_t = self._emit_expr(expr.base)
            base_a = self._coerce(base_a, base_t, "u32")
        else:
            base_a, _ = self._emit_addr(expr.base)
        off, fty, bit_off, bit_w = bi
        addr = f"({base_a} +% {off}u32)" if off else base_a
        return addr, fty, bit_off, bit_w

    def _resolve_struct_init_items(self, ty: CType, init: CInitList) -> List[Tuple[str, CExpr]]:
        return self.L.layout.resolve_struct_init_items(ty, init)

    def _emit_init_into_mem(self, base_addr: int, ty: CType, init: CExpr, out: List[str], indent: str) -> None:
        if isinstance(init, CStrLit) and ty.array_dims and ty.ptr_depth == 0:
            raw = init.value.encode("latin-1") + b"\x00"
            max_n = self.L.layout.sizeof_type(ty)
            if max_n > 0:
                raw = raw[:max_n]
            self.L.layout.pack_bytes_init(base_addr, raw, out, indent)
            return
        if isinstance(init, CInitList):
            has_desig = any(d for d in init.designators)
            if ty.array_dims:
                elem_ty = replace(ty, array_dims=ty.array_dims[1:])
                esz = max(1, self.L.layout.sizeof_type(elem_ty))
                if not has_desig and not elem_ty.array_dims and esz == 1 and elem_ty.ptr_depth == 0 and elem_ty.kind not in ("struct", "union", "bool"):
                    vals: List[Optional[int]] = [self.L.layout.eval_const(it) for it in init.items]
                    if vals and all(v is not None for v in vals):
                        raw = bytes((int(v) & 0xFF) for v in vals if v is not None)
                        self.L.layout.pack_bytes_init(base_addr, raw, out, indent)
                        return
                arr_idx = 0
                for idx, item in enumerate(init.items):
                    desig = init.designators[idx] if idx < len(init.designators) else ""
                    if desig and desig.startswith("["):
                        rb = desig.find("]")
                        if rb > 1:
                            if rb + 1 < len(desig):
                                ch = self.L.layout.resolve_designator_chain(ty, desig)
                                if ch is not None:
                                    leaf_off, leaf_ty, bit_off, bit_w = ch
                                    if bit_off is not None and bit_w is not None:
                                        self.pre = []
                                        v, vt = self._emit_expr(item)
                                        for pl in self.pre:
                                            out.append(f"{indent}{pl}")
                                        self.pre = []
                                        self._emit_bitfield_store(f"{base_addr + leaf_off}u32", leaf_ty, bit_off, bit_w, v, vt, out, indent)
                                    else:
                                        self._emit_init_into_mem(base_addr + leaf_off, leaf_ty, item, out, indent)
                                    try:
                                        arr_idx = int(desig[1:rb].strip(), 0) + 1
                                    except ValueError:
                                        arr_idx += 1
                                    continue
                            try:
                                arr_idx = int(desig[1:rb].strip(), 0)
                            except ValueError:
                                pass
                    if not (isinstance(item, CIntLit) and item.value == 0):
                        self._emit_init_into_mem(base_addr + arr_idx * esz, elem_ty, item, out, indent)
                    arr_idx += 1
                return
            if ty.kind in ("struct", "union") and ty.ptr_depth == 0:
                if has_desig:
                    fields = [f for f in self.L.layout._fields_of(ty) if f.name or f.bitfield_width is None]
                    name_to_idx = {f.name: i for i, f in enumerate(fields) if f.name}
                    pos_idx = 0
                    for idx, item in enumerate(init.items):
                        desig = init.designators[idx] if idx < len(init.designators) else ""
                        if desig and ("[" in desig or desig.count(".") > 1):
                            ch = self.L.layout.resolve_designator_chain(ty, desig)
                            if ch is not None:
                                leaf_off, leaf_ty, bit_off, bit_w = ch
                                if bit_off is not None and bit_w is not None:
                                    self.pre = []
                                    v, vt = self._emit_expr(item)
                                    for pl in self.pre:
                                        out.append(f"{indent}{pl}")
                                    self.pre = []
                                    self._emit_bitfield_store(f"{base_addr + leaf_off}u32", leaf_ty, bit_off, bit_w, v, vt, out, indent)
                                else:
                                    self._emit_init_into_mem(base_addr + leaf_off, leaf_ty, item, out, indent)
                                top_fn = desig[1:].split(".", 1)[0].split("[", 1)[0] if desig.startswith(".") else ""
                                if top_fn in name_to_idx:
                                    pos_idx = name_to_idx[top_fn] + 1
                                continue
                        if desig and desig.startswith("."):
                            fname = desig[1:].split(".", 1)[0]
                            if fname in name_to_idx:
                                pos_idx = name_to_idx[fname]
                        if pos_idx >= len(fields):
                            continue
                        fname = fields[pos_idx].name
                        pos_idx += 1
                        if not fname:
                            continue
                        bi = self.L.layout.bitfield_info(ty, fname)
                        if bi is not None:
                            off, fty, bit_off, bit_w = bi
                            if bit_off is not None and bit_w is not None:
                                self.pre = []
                                v, vt = self._emit_expr(item)
                                for pl in self.pre:
                                    out.append(f"{indent}{pl}")
                                self.pre = []
                                self._emit_bitfield_store(f"{base_addr + off}u32", fty, bit_off, bit_w, v, vt, out, indent)
                            else:
                                self._emit_init_into_mem(base_addr + off, fty, item, out, indent)
                    return
                for fname, item in self._resolve_struct_init_items(ty, init):
                    bi = self.L.layout.bitfield_info(ty, fname)
                    if bi is not None:
                        off, fty, bit_off, bit_w = bi
                        if bit_off is not None and bit_w is not None:
                            self.pre = []
                            v, vt = self._emit_expr(item)
                            for pl in self.pre:
                                out.append(f"{indent}{pl}")
                            self.pre = []
                            self._emit_bitfield_store(f"{base_addr + off}u32", fty, bit_off, bit_w, v, vt, out, indent)
                        else:
                            self._emit_init_into_mem(base_addr + off, fty, item, out, indent)
                return
        v, vt = self._emit_expr(init)
        for p in self.pre:
            out.append(f"{indent}{p}")
        self.pre = []
        self._emit_store_scalar(f"{base_addr}u32", ty, v, vt, out, indent)

    def _infer_ctype(self, expr: CExpr) -> Optional[CType]:
        def _promote_int(t: Optional[CType]) -> Optional[CType]:
            if t is None or t.ptr_depth > 0 or t.array_dims:
                return t
            if t.kind in ("bool", "i8", "u8", "i16", "u16"):
                return CType.prim("i32")
            if t.kind == "enum":
                return CType.prim("i32")
            return t

        def _usual_arith(a: Optional[CType], b: Optional[CType]) -> Optional[CType]:
            pa, pb = _promote_int(a), _promote_int(b)
            if pa is None:
                return pb
            if pb is None:
                return pa
            _rk = {"i32": 1, "u32": 2, "i64": 3, "u64": 4, "f32": 5, "f64": 6}
            ra, rb = _rk.get(pa.kind, 0), _rk.get(pb.kind, 0)
            if ra and rb:
                return pa if ra >= rb else pb
            return pa

        if isinstance(expr, CIntLit):
            suf_l = "l" in (expr.suffix or "").lower()
            if expr.is_unsigned:
                if expr.bit_width >= 64 or suf_l or expr.value > 0xFFFFFFFF:
                    return CType.prim("u64")
                return CType.prim("u32")
            if expr.value > 0x7FFFFFFFFFFFFFFF:
                return CType.prim("u64")
            if expr.bit_width >= 64 or suf_l or expr.value < -2147483648 or expr.value > 2147483647:
                return CType.prim("i64")
            return CType.prim("i32")
        if isinstance(expr, CFloatLit):
            return CType.prim("f32" if expr.is_f32 else "f64")
        if isinstance(expr, CCharLit):
            return CType.prim("i32")
        if isinstance(expr, CStrLit):
            return CType.prim("i8", array_dims=(len(expr.value.encode("latin-1")) + 1,))
        if isinstance(expr, CAddrOfLabel):
            return CType.prim("void", ptr_depth=1)
        if isinstance(expr, CCast):
            return self._resolve_typeof(expr.target_type)
        if isinstance(expr, CInitList) and expr.target_type is not None:
            return self._compound_literal_type(expr)
        if isinstance(expr, CIdent):
            if expr.name in self.vars:
                return self._resolve_typeof(self.vars[expr.name].c_type)
            if expr.name in self.L.ro_const_arrays:
                return self.L.ro_const_arrays[expr.name][3]
            if expr.name in self.L.globals:
                return self.L.globals[expr.name][1]
            if self.L.extern_mode == "abi" and expr.name in self.L.extern_fn_protos:
                pf = self.L.extern_fn_protos[expr.name]
                return CType.fn_ptr(ret=pf.ret_type, params=tuple(p.type for p in pf.params), is_variadic=pf.is_variadic, ptr_depth=1)
            if expr.name in self.L.layout.enum_consts:
                ev = self.L.layout.enum_consts[expr.name]
                if 2147483647 < ev <= 0xFFFFFFFF:
                    return CType.prim("u32")
                if ev > 0x7FFFFFFFFFFFFFFF:
                    return CType.prim("u64")
                if ev < -2147483648 or ev > 2147483647:
                    return CType.prim("i64")
                return CType.prim("i32")
        if isinstance(expr, CMember):
            bt = self._infer_ctype(expr.base)
            if bt is not None:
                if expr.is_arrow and bt.is_pointer:
                    bt = bt.pointee()
                fi = self.L.layout.field_info(bt, expr.field)
                if fi is not None:
                    return fi[1]
            if self.L.extern_mode == "abi":
                return CType.prim("u8", ptr_depth=1)
        if isinstance(expr, CIndex):
            bt = self._infer_ctype(expr.base)
            if bt is not None and bt.kind == "typeof":
                bt = self._resolve_typeof(bt)
            if (bt is None or (not bt.array_dims and bt.ptr_depth == 0)) and isinstance(expr.base, CIdent) and expr.base.name in self.L._gmap:
                bt = self._resolve_typeof(self.L._gmap[expr.base.name])
            if bt is not None:
                if bt.array_dims:
                    return replace(bt, array_dims=bt.array_dims[1:])
                if bt.ptr_depth > 0:
                    return replace(bt, ptr_depth=bt.ptr_depth - 1)
            it_ct = self._infer_ctype(expr.index)
            if it_ct is not None and it_ct.kind == "typeof":
                it_ct = self._resolve_typeof(it_ct)
            if it_ct is not None:
                if it_ct.array_dims:
                    return replace(it_ct, array_dims=it_ct.array_dims[1:])
                if it_ct.ptr_depth > 0:
                    return replace(it_ct, ptr_depth=it_ct.ptr_depth - 1)
            if self.L.extern_mode == "abi":
                return CType.prim("u8")
        if isinstance(expr, CUnaryOp) and expr.op == "*":
            bt = self._infer_ctype(expr.operand)
            if bt is not None:
                if bt.kind == "fn_ptr" and bt.ptr_depth <= 1 and not bt.array_dims:
                    return bt
                if bt.ptr_depth > 0:
                    return replace(bt, ptr_depth=bt.ptr_depth - 1)
                if bt.array_dims:
                    return replace(bt, array_dims=bt.array_dims[1:])
        if isinstance(expr, CUnaryOp) and expr.op == "&":
            bt = self._infer_ctype(expr.operand)
            if bt is not None:
                return replace(bt, ptr_depth=bt.ptr_depth + 1)
        if isinstance(expr, CUnaryOp) and expr.op == "!":
            return CType.prim("i32")
        if isinstance(expr, CUnaryOp) and expr.op in ("~", "+", "-"):
            return _promote_int(self._infer_ctype(expr.operand))
        if isinstance(expr, CUnaryOp) and expr.op in ("++", "--", "post++", "post--"):
            return self._infer_ctype(expr.operand)
        if isinstance(expr, CBinOp):
            if expr.op in ("==", "!=", "<", "<=", ">", ">=", "&&", "||"):
                return CType.prim("i32")
            lt = self._infer_ctype(expr.left)
            if expr.op in ("<<", ">>"):
                return _promote_int(lt)
            rt = self._infer_ctype(expr.right)
            if expr.op in ("+", "-"):
                l_is_ptr = lt is not None and (lt.ptr_depth > 0 or bool(lt.array_dims))
                r_is_ptr = rt is not None and (rt.ptr_depth > 0 or bool(rt.array_dims))
                if expr.op == "-" and l_is_ptr and r_is_ptr:
                    return CType.prim("i64")
                if l_is_ptr and not r_is_ptr:
                    return replace(lt, ptr_depth=lt.ptr_depth + 1, array_dims=()) if len(lt.array_dims) == 1 else lt
                if expr.op == "+" and r_is_ptr and not l_is_ptr:
                    return replace(rt, ptr_depth=rt.ptr_depth + 1, array_dims=()) if len(rt.array_dims) == 1 else rt
            return _usual_arith(lt, rt)
        if isinstance(expr, CBuiltinTypesCompatible):
            return CType.prim("i32")
        if isinstance(expr, CBuiltinChooseExpr):
            c_val = self._eval_const_in_fn(expr.cond)
            if c_val is not None:
                return self._infer_ctype(expr.then_expr if c_val else expr.else_expr)
            tt = self._infer_ctype(expr.then_expr)
            et = self._infer_ctype(expr.else_expr)
            if tt is not None and (tt.ptr_depth > 0 or bool(tt.array_dims)):
                return tt
            if et is not None and (et.ptr_depth > 0 or bool(et.array_dims)):
                return et
            return _usual_arith(tt, et)
        if isinstance(expr, CTernary):
            tt = self._infer_ctype(expr.then_expr)
            et = self._infer_ctype(expr.else_expr)
            if tt is not None and (tt.ptr_depth > 0 or bool(tt.array_dims)):
                return tt
            if et is not None and (et.ptr_depth > 0 or bool(et.array_dims)):
                return et
            return _usual_arith(tt, et)
        if isinstance(expr, CAssign):
            return self._infer_ctype(expr.target)
        if isinstance(expr, CComma) and expr.exprs:
            return self._infer_ctype(expr.exprs[-1])
        if isinstance(expr, CCall) and isinstance(expr.callee, CIdent):
            cn = expr.callee.name
            if cn in ("__builtin_va_arg", "va_arg") and len(expr.args) == 2 and isinstance(expr.args[1], CCast):
                return expr.args[1].target_type
            if cn in self.L.funcs:
                return self.L.funcs[cn].ret_type
            if self.L.extern_mode == "abi" and cn in self.L.extern_fn_protos:
                return self.L.extern_fn_protos[cn].ret_type
            if cn in ("__errno_location", "__error", "_errno"):
                return CType.prim("i32", ptr_depth=1)
            if cn == "__ctype_b_loc":
                return CType.prim("u16", ptr_depth=2)
            if cn == "localeconv":
                return CType(kind="struct", name="lconv", ptr_depth=1)
            if cn in ("gmtime", "localtime"):
                return CType(kind="struct", name="tm", ptr_depth=1)
            if cn == "memchr":
                return CType.prim("void", ptr_depth=1)
            if cn in ("strpbrk", "strstr", "strchr", "setlocale", "strerror", "getenv", "fgets", "tmpnam"):
                return CType.prim("i8", ptr_depth=1)
            if cn in ("fopen", "freopen", "tmpfile"):
                return CType(kind="struct", name="_IO_FILE", ptr_depth=1)
        if isinstance(expr, CStmtExpr) and expr.block is not None and expr.block.stmts:
            last_st = expr.block.stmts[-1]
            if isinstance(last_st, CExprStmt):
                saved_v = dict(self.vars)
                try:
                    for st_i in expr.block.stmts[:-1]:
                        if isinstance(st_i, CVarDecl):
                            rty_i = self._resolve_typeof(st_i.type)
                            self.vars[st_i.name] = _VarSlot(
                                zc_name=st_i.name,
                                zc_type=self.L.layout.scalar_zc_type(rty_i),
                                c_type=rty_i,
                                in_mem=False,
                            )
                    return self._infer_ctype(last_st.expr)
                finally:
                    self.vars = saved_v
        return None

    def _resolve_typeof(self, ty: CType) -> CType:
        cur = ty
        extra_ptr = cur.ptr_depth
        extra_dims = cur.array_dims
        steps = 0
        while cur.kind == "typeof" and cur.typeof_expr is not None and steps < 8:
            inner = self._infer_ctype(cur.typeof_expr)
            if inner is None:
                return CType.prim("i32", ptr_depth=extra_ptr, array_dims=extra_dims)
            if inner.kind == "typeof":
                extra_ptr += inner.ptr_depth
                extra_dims = extra_dims + inner.array_dims
                cur = inner
                steps += 1
                continue
            return replace(inner, ptr_depth=inner.ptr_depth + extra_ptr, array_dims=extra_dims + inner.array_dims)
        if cur.kind == "typeof":
            return CType.prim("i32", ptr_depth=extra_ptr, array_dims=extra_dims)
        return cur

    def _compound_literal_type(self, expr: CInitList) -> CType:
        assert expr.target_type is not None
        ty = self._resolve_typeof(expr.target_type)
        if ty.array_dims and (ty.array_dims[0] is None or ty.array_dims[0] <= 0):
            arr_len = 0
            cur_idx = 0
            for idx, _item in enumerate(expr.items):
                desig = expr.designators[idx] if idx < len(expr.designators) else ""
                if desig and desig.startswith("["):
                    rb = desig.find("]")
                    if rb > 1:
                        try:
                            cur_idx = int(desig[1:rb].strip(), 0)
                        except ValueError:
                            pass
                cur_idx += 1
                if cur_idx > arr_len:
                    arr_len = cur_idx
            ty = replace(ty, array_dims=(max(1, arr_len),) + ty.array_dims[1:])
        return ty

    def _materialize_compound_literal(self, expr: CInitList) -> Tuple[str, CType]:
        ty = self._compound_literal_type(expr)
        sz = max(1, self.L.layout.sizeof_type(ty))
        al = max(1, self.L.layout.align_of(ty))
        slot = self.L.fresh("_clit")
        self.pre.append(f"{slot}: u32 := _zc_flat_alloca({self.m_arg}, {sz}u32, {al}u32)")
        self.pre.append(f"mmu_memset({slot}, 0u8, {sz}u64)")
        init_lines: List[str] = []
        self._emit_dyn_init(slot, ty, expr, init_lines)
        self.pre.extend(init_lines)
        return slot, ty

    def _emit_addr(self, expr: CExpr) -> Tuple[str, CType]:
        if isinstance(expr, CStrLit):
            return f"{self.L.intern_str(expr.value)}u32", CType.prim("i8", ptr_depth=1)
        if isinstance(expr, CInitList):
            if expr.target_type is not None:
                return self._materialize_compound_literal(expr)
            if len(expr.items) == 1:
                return self._emit_addr(expr.items[0])
            if self.L.extern_mode == "abi":
                slot = self.L.fresh("_clit")
                self.pre.append(f"{slot}: u32 := _zc_flat_alloca({self.m_arg}, 8u32, 8u32)")
                self.pre.append(f"mmu_memset({slot}, 0u8, 8u64)")
                return slot, CType.prim("u8", ptr_depth=1)
        if isinstance(expr, CIdent):
            if expr.name in self.vars:
                v = self.vars[expr.name]
                if v.in_mem:
                    return v.zc_name, v.c_type
                raise CLiftError(f"cannot take address of register `{expr.name}`", filename=self.L.unit.filename)
            if expr.name in self.L.globals:
                gaddr, gty = self.L.globals[expr.name]
                if self.L.extern_mode == "abi" and expr.name in self.L._extern_global_names:
                    self.L.record_extern_symbol("global", expr.name, addr=gaddr, ctype=self.L.layout.scalar_zc_type(gty))
                return f"{gaddr}u32", gty
            if expr.name in self.L.fn_tags:
                if expr.name in self.L.funcs:
                    cf = self.L.funcs[expr.name]
                    f_ct = CType.fn_ptr(ret=cf.ret_type, params=tuple(p.type for p in cf.params), is_variadic=cf.is_variadic, ptr_depth=1)
                else:
                    f_ct = CType.prim("void", ptr_depth=1)
                return f"{self.L.fn_tags[expr.name]}u32", f_ct
            if self.L.extern_mode == "abi":
                if expr.name in self.L.extern_fn_protos:
                    pf = self.L.extern_fn_protos[expr.name]
                    self.L.ensure_extern_fn_stub(expr.name, [self.L.layout.scalar_zc_type(p.type) for p in pf.params])
                    f_ct = CType.fn_ptr(ret=pf.ret_type, params=tuple(p.type for p in pf.params), is_variadic=pf.is_variadic, ptr_depth=1)
                    return f"{self.L.fn_tags[expr.name]}u32", f_ct
                gaddr, gty = self.L.bind_extern_global(expr.name)
                return f"{gaddr}u32", gty
        if isinstance(expr, CUnaryOp) and expr.op == "*":
            av, at = self._emit_expr(expr.operand)
            pt = self._infer_ctype(expr.operand)
            if pt is not None and pt.ptr_depth > 0:
                elem = replace(pt, ptr_depth=pt.ptr_depth - 1)
            elif pt is not None and pt.array_dims:
                elem = replace(pt, array_dims=pt.array_dims[1:])
            else:
                raise CLiftError(f"cannot infer pointee type for dereference `{type(expr.operand).__name__}` in flat mode", filename=self.L.unit.filename)
            return self._coerce(av, at, "u32"), elem
        if isinstance(expr, CMember):
            st_ty: Optional[CType] = None
            if expr.is_arrow:
                base_a, base_t = self._emit_expr(expr.base)
                base_a = self._coerce(base_a, base_t, "u32")
                bt = self._infer_ctype(expr.base)
                if bt is None:
                    if self.L.extern_mode == "abi":
                        e_addr, e_fty = self.L.bind_extern_field(None, expr.field)
                        return f"{e_addr}u32", e_fty
                    raise CLiftError(f"cannot infer struct pointer type for `->{expr.field}` in flat mode", filename=self.L.unit.filename)
                st_ty = replace(bt, ptr_depth=bt.ptr_depth - 1) if bt.ptr_depth > 0 else bt
            elif isinstance(expr.base, CCall):
                base_a, base_t = self._emit_expr(expr.base)
                base_a = self._coerce(base_a, base_t, "u32")
                st_ty = self._infer_ctype(expr.base)
                if st_ty is None:
                    if self.L.extern_mode == "abi":
                        e_addr, e_fty = self.L.bind_extern_field(None, expr.field)
                        return f"{e_addr}u32", e_fty
                    raise CLiftError(f"cannot infer struct return type for `.{expr.field}` in flat mode", filename=self.L.unit.filename)
            else:
                base_a, st_ty = self._emit_addr(expr.base)
            fi = self.L.layout.field_info(st_ty, expr.field)
            if fi is None:
                if self.L.extern_mode == "abi":
                    e_addr, e_fty = self.L.bind_extern_field(st_ty, expr.field)
                    return f"{e_addr}u32", e_fty
                raise CLiftError(f"unknown field `{expr.field}` in flat layout", filename=self.L.unit.filename)
            off, fty = fi
            return (f"({base_a} +% {off}u32)" if off else base_a), fty
        if isinstance(expr, CIndex):
            bt = self._infer_ctype(expr.base)
            if bt is not None and bt.kind == "typeof":
                bt = self._resolve_typeof(bt)
            if (bt is None or (not bt.array_dims and bt.ptr_depth == 0)) and isinstance(expr.base, CIdent) and expr.base.name in self.L._gmap:
                bt = self._resolve_typeof(self.L._gmap[expr.base.name])
            if bt is None or (not bt.array_dims and bt.ptr_depth == 0):
                it_ct = self._infer_ctype(expr.index)
                if it_ct is not None and it_ct.kind == "typeof":
                    it_ct = self._resolve_typeof(it_ct)
                if it_ct is not None and (it_ct.array_dims or it_ct.ptr_depth > 0):
                    return self._emit_addr(CIndex(base=expr.index, index=expr.base))
            is_reg_param = isinstance(expr.base, CIdent) and expr.base.name in self.vars and not self.vars[expr.base.name].in_mem
            if bt is not None and bt.array_dims and not is_reg_param:
                base_a, _ = self._emit_addr(expr.base)
                elem_ty = replace(bt, array_dims=bt.array_dims[1:])
            else:
                bv, bvt = self._emit_expr(expr.base)
                base_a = self._coerce(bv, bvt, "u32")
                if bt is not None and bt.array_dims:
                    elem_ty = replace(bt, array_dims=bt.array_dims[1:])
                elif bt is not None and bt.ptr_depth > 0:
                    elem_ty = replace(bt, ptr_depth=bt.ptr_depth - 1)
                elif self.L.extern_mode == "abi":
                    elem_ty = CType.prim("u8")
                else:
                    raise CLiftError(f"cannot infer element type for index base `{type(expr.base).__name__}` in flat mode", filename=self.L.unit.filename)
            iv, it = self._emit_expr(expr.index)
            esz = max(1, self.L.layout.sizeof_type(elem_ty))
            if self.L.layout.eval_const(expr.index) == 0:
                return base_a, elem_ty
            idx_u32 = self._coerce(iv, it, "u32")
            step_e = idx_u32 if esz == 1 else f"({idx_u32} *% {esz}u32)"
            return f"({base_a} +% {step_e})", elem_ty
        raise CLiftError(f"unsupported lvalue `{type(expr).__name__}` in flat mode", filename=self.L.unit.filename)

    @contextmanager
    def _var_scope(self):
        saved = dict(self.vars)
        try:
            yield
        finally:
            self.vars = saved

    def _emit_stmt(self, stmt: CStmt) -> List[str]:
        if isinstance(stmt, (CWhile, CDoWhile, CFor)):
            self._sm_loop_depth += 1
            try:
                return self._emit_stmt_inner(stmt)
            finally:
                self._sm_loop_depth -= 1
        return self._emit_stmt_inner(stmt)

    def _emit_stmt_inner(self, stmt: CStmt) -> List[str]:
        self.pre = []
        if isinstance(stmt, CEmptyStmt):
            return []
        if isinstance(stmt, CAsmStmt):
            am = self.L.dialect.match_asm_template(stmt.template, is_volatile=stmt.is_volatile, is_goto=stmt.is_goto)
            self.L.silicon_asm_hits.append({
                "kind": am.kind,
                "op_name": am.op_name,
                "effect_mask": am.effect_mask,
                "seal": f"0x{am.seal:08x}",
                "template": stmt.template[:80],
            })
            return [f"// [silicon_op: {am.kind} op={am.op_name} eff=0x{am.effect_mask:x} seal=0x{am.seal:08x}]"]
        if isinstance(stmt, CBlock):
            out: List[str] = []
            prev_known = self._known_arrs
            self._known_arrs = {}
            try:
                with self._var_scope():
                    idx_s = 0
                    stmts_b = stmt.stmts
                    while idx_s < len(stmts_b):
                        if idx_s + 1 < len(stmts_b) and self._is_redundant_zero_init_for(stmts_b[idx_s], stmts_b[idx_s + 1]):
                            out.extend(self._emit_stmt(stmts_b[idx_s]))
                            self._update_known_arrs_after_stmt(stmts_b[idx_s])
                            idx_s += 2
                            continue
                        ws = self._try_emit_wire_u32_store_run(stmts_b, idx_s)
                        if ws is not None:
                            out.extend(ws)
                            for _ws_st in stmts_b[idx_s : idx_s + 4]:
                                self._update_known_arrs_after_stmt(_ws_st)
                            idx_s += 4
                            continue
                        eic = self._try_emit_exiting_if_member_cse(stmts_b, idx_s)
                        if eic is not None:
                            out.extend(eic)
                            self._update_known_arrs_after_stmt(stmts_b[idx_s])
                            self._update_known_arrs_after_stmt(stmts_b[idx_s + 1])
                            idx_s += 2
                            continue
                        cp = self._try_emit_coalesced_printf_run(stmts_b, idx_s)
                        if cp is not None:
                            consumed, c_lines = cp
                            out.extend(c_lines)
                            for _cp_st in stmts_b[idx_s : idx_s + consumed]:
                                self._update_known_arrs_after_stmt(_cp_st)
                            idx_s += consumed
                            continue
                        out.extend(self._emit_stmt(stmts_b[idx_s]))
                        self._update_known_arrs_after_stmt(stmts_b[idx_s])
                        idx_s += 1
            finally:
                self._known_arrs = prev_known
            return out
        if isinstance(stmt, CVarDecl):
            ty = self._resolve_typeof(stmt.type)
            if ty.kind == "struct" and ty.name == "__auto_type" and ty.ptr_depth == 0 and stmt.init is not None:
                ty = self._infer_ctype(stmt.init)
            if ty.kind == "void" and ty.ptr_depth == 0 and not ty.array_dims:
                if self.L.extern_mode == "abi" and stmt.name not in self.L.funcs:
                    self.L.extern_fn_protos.setdefault(
                        stmt.name,
                        CFuncDecl(name=stmt.name, ret_type=CType.prim("void"), params=(), body=None),
                    )
                out = []
                if stmt.init is not None:
                    self.pre = []
                    self._emit_expr(stmt.init)
                    out.extend(self.pre)
                    self.pre = []
                return out
            self._assert_known_value_type(ty)
            if ty.array_dims and (ty.array_dims[0] is None or ty.array_dims[0] == 0):
                if isinstance(stmt.init, CInitList):
                    ty = replace(ty, array_dims=(len(stmt.init.items),) + ty.array_dims[1:])
                elif isinstance(stmt.init, CStrLit):
                    ty = replace(ty, array_dims=(len(stmt.init.value.encode("latin-1")) + 1,) + ty.array_dims[1:])
            sz = max(1, self.L.layout.sizeof_type(ty))
            al = max(1, self.L.layout.align_of(ty))
            if getattr(stmt, "is_static", False):
                if stmt.name in self.folded_label_table_names:
                    return []
                addr = _align_up(self.L.static_cursor, al)
                self.L.static_cursor = _align_up(addr + sz, 8)
                self.vars[stmt.name] = _VarSlot(zc_name=f"{addr}u32", zc_type="u32", c_type=ty, in_mem=True)
                if stmt.init is not None:
                    saved_m = self.m_arg
                    saved_pre = self.pre
                    self.m_arg = "_m"
                    self.pre = []
                    self._emit_init_into_mem(addr, ty, stmt.init, self.L.global_inits, "")
                    self.m_arg = saved_m
                    self.pre = saved_pre
                return []
            in_stmt_expr = self._stmt_expr_depth > 0
            already = False if in_stmt_expr else (stmt.name in self.vars)
            if not already and (self.fn.name, stmt.name) in self.L.native_array_locals and not in_stmt_expr:
                elem_zc, arr_n = self.L.native_array_locals[(self.fn.name, stmt.name)]
                zv = _safe_id(stmt.name)
                out = [f"{zv}: {elem_zc}[{arr_n}] := [{self._zero_val(elem_zc)}; {arr_n}]"]
                self.vars[stmt.name] = _VarSlot(
                    zc_name=zv, zc_type=elem_zc, c_type=ty, in_mem=False,
                    native_array_len=arr_n, is_native_array_param=False,
                )
                if isinstance(stmt.init, CInitList):
                    for idx_i, item in enumerate(stmt.init.items):
                        if isinstance(item, CIntLit) and item.value == 0:
                            continue
                        self.pre = []
                        iv, it = self._emit_expr(item)
                        out.extend(self.pre)
                        self.pre = []
                        out.append(f"{zv}[{idx_i}u64] = {self._coerce(iv, it, elem_zc)}")
                return out
            if not already and self.nrvo_var == stmt.name and not in_stmt_expr:
                self.vars[stmt.name] = _VarSlot(zc_name="_sret", zc_type="u32", c_type=ty, in_mem=True)
                out = []
                if stmt.init is not None:
                    if isinstance(stmt.init, CInitList):
                        out.append(f"mmu_memset(_sret, 0u8, {sz}u64)")
                    self._emit_dyn_init("_sret", ty, stmt.init, out)
                elif not self.nrvo_write_only:
                    out.append(f"mmu_memset(_sret, 0u8, {sz}u64)")
                return out
            if (stmt.name in self.addr_taken) or ty.array_dims or (ty.kind in ("struct", "union") and ty.ptr_depth == 0):
                addr_v = (
                    self.L.fresh(f"_sev_{_safe_id(stmt.name)}")
                    if in_stmt_expr
                    else (self.vars[stmt.name].zc_name if already else _safe_id(stmt.name))
                )
                if already:
                    out = []
                elif (
                    self._sm_hoist_items is not None
                    and self._sm_loop_depth == 0
                    and sz > 0
                ):
                    _al_i = max(1, al)
                    _aligned_off = ((self._sm_hoist_total + _al_i - 1) // _al_i) * _al_i
                    _new_total = _aligned_off + sz
                    if _new_total <= 4096:
                        _ha = self.L.fresh("_ha")
                        self._sm_hoist_items.append((_ha, _aligned_off, _al_i))
                        self._sm_hoist_total = _new_total
                        if _al_i > self._sm_hoist_max_al:
                            self._sm_hoist_max_al = _al_i
                        out = [f"{addr_v}: u32 := {_ha}"]
                    else:
                        out = [f"{addr_v}: u32 := _zc_flat_alloca({self.m_arg}, {sz}u32, {al}u32)"]
                else:
                    out = [f"{addr_v}: u32 := _zc_flat_alloca({self.m_arg}, {sz}u32, {al}u32)"]
                self.vars[stmt.name] = _VarSlot(zc_name=addr_v, zc_type="u32", c_type=ty, in_mem=True)
                if (
                    not already
                    and isinstance(stmt.init, CCall)
                    and isinstance(stmt.init.callee, CIdent)
                    and stmt.init.callee.name in self.L.funcs
                    and stmt.init.callee.name not in self.L.fn_to_scc
                    and ty.kind in ("struct", "union")
                    and ty.ptr_depth == 0
                    and not ty.array_dims
                ):
                    callee_rt = self.L.funcs[stmt.init.callee.name].ret_type
                    if callee_rt.kind == ty.kind and callee_rt.name == ty.name and callee_rt.ptr_depth == 0 and not callee_rt.array_dims:
                        self.pre = []
                        call_s, _crt = self._emit_call(stmt.init, sret_dest=addr_v)
                        out.extend(self.pre)
                        self.pre = []
                        out.append(f"_ := {call_s}")
                        return out
                if stmt.init is not None:
                    self._emit_dyn_init(addr_v, ty, stmt.init, out)
                elif not already:
                    out.append(f"mmu_memset({addr_v}, 0u8, {sz}u64)")
                return out
            zc_ty = self.L.layout.scalar_zc_type(ty)
            zv = (
                self.L.fresh(f"_sev_{_safe_id(stmt.name)}")
                if in_stmt_expr
                else (self.vars[stmt.name].zc_name if already else _safe_id(stmt.name))
            )
            self.vars[stmt.name] = _VarSlot(zc_name=zv, zc_type=zc_ty, c_type=ty, in_mem=False)
            if stmt.init is None:
                return [] if already else [f"{zv}: {zc_ty} := {self._zero_val(zc_ty)}"]
            use_cse = self._expr_is_load_cse_safe(stmt.init)
            if use_cse:
                self._ld_cache.clear()
                self._ld_cache_on = True
            try:
                iv, it = self._emit_expr(stmt.init)
            finally:
                self._ld_cache_on = False
                self._ld_cache.clear()
            out = list(self.pre)
            self.pre = []
            if already:
                out.append(f"{zv} = {self._coerce(iv, it, zc_ty)}")
            else:
                out.append(f"{zv}: {zc_ty} := {self._coerce(iv, it, zc_ty)}")
            return out
        if isinstance(stmt, CExprStmt):
            inner = stmt.expr
            while isinstance(inner, CCast) and inner.target_type.kind == "void" and inner.target_type.ptr_depth == 0:
                inner = inner.expr
            if isinstance(inner, (CIdent, CIntLit, CFloatLit, CCharLit, CStrLit)):
                return []
            v, vt = self._emit_expr(inner)
            out = list(self.pre)
            self.pre = []
            if vt == "void":
                return out
            if isinstance(inner, (CAssign, CCall, CUnaryOp, CTernary)) and not out:
                out.append(f"_ := {v}")
            elif isinstance(inner, CCall) and "(" in v and not any(v in ln for ln in out):
                out.append(f"_ := {v}")
            return out
        if isinstance(stmt, CReturn):
            is_main = self.fn.name == "main"
            out: List[str] = []
            if stmt.value is not None:
                use_cse = self._expr_is_load_cse_safe(stmt.value)
                if use_cse:
                    self._ld_cache.clear()
                    self._ld_cache_on = True
                try:
                    rv, rt = self._emit_expr(stmt.value)
                finally:
                    self._ld_cache_on = False
                    self._ld_cache.clear()
                out.extend(self.pre)
                self.pre = []
                if self.ret_zc == "void":
                    out.append(f"_ := {rv}")
                    if self.sp_saved is not None:
                        out.append(f"_m.sp = {self.sp_saved}")
                    if is_main:
                        out.append("__ZC_FLAT_MMU_CLOSE__")
                    out.append("return")
                    return out
                ret_expr = self._coerce(rv, rt, self.ret_zc)
                if getattr(self, "is_sret", False):
                    if ret_expr != "_sret":
                        sz = max(1, self.L.layout.sizeof_type(self.fn.ret_type))
                        self._emit_mmu_copy_const("_sret", ret_expr, sz, out)
                    if self.sp_saved is not None:
                        out.append(f"_m.sp = {self.sp_saved}")
                    out.append("return _sret")
                    return out
                if self.sp_saved is not None or is_main:
                    tmp = self.L.fresh("_retv")
                    out.append(f"{tmp}: {self.ret_zc} := {ret_expr}")
                    if self.sp_saved is not None:
                        out.append(f"_m.sp = {self.sp_saved}")
                    if is_main:
                        out.append("__ZC_FLAT_MMU_CLOSE__")
                    out.append(f"return {tmp}")
                else:
                    out.append(f"return {ret_expr}")
                return out
            if self.sp_saved is not None:
                out.append(f"_m.sp = {self.sp_saved}")
            if is_main:
                out.append("__ZC_FLAT_MMU_CLOSE__")
            out.append("return" if self.ret_zc == "void" else f"return {self._zero_val(self.ret_zc)}")
            return out
        if isinstance(stmt, CIf):
            def _match_setjmp_cond(cond: CExpr) -> Optional[Tuple[CExpr, bool]]:
                # Returns (env_expr, try_is_then)
                u = cond
                while isinstance(u, CCast):
                    u = u.expr
                if isinstance(u, CCall) and isinstance(u.callee, CIdent) and u.callee.name in ("setjmp", "_setjmp") and len(u.args) == 1:
                    return (u.args[0], False)
                if isinstance(u, CUnaryOp) and u.op == "!":
                    op = u.operand
                    while isinstance(op, CCast):
                        op = op.expr
                    if isinstance(op, CCall) and isinstance(op.callee, CIdent) and op.callee.name in ("setjmp", "_setjmp") and len(op.args) == 1:
                        return (op.args[0], True)
                if isinstance(u, CBinOp) and u.op in ("==", "!="):
                    for lhs, rhs in ((u.left, u.right), (u.right, u.left)):
                        ul = lhs
                        while isinstance(ul, CCast):
                            ul = ul.expr
                        if (
                            isinstance(ul, CCall)
                            and isinstance(ul.callee, CIdent)
                            and ul.callee.name in ("setjmp", "_setjmp")
                            and len(ul.args) == 1
                            and self.L.layout.eval_const(rhs) == 0
                        ):
                            return (ul.args[0], u.op == "==")
                return None

            sj_m = _match_setjmp_cond(stmt.cond)
            if sj_m is not None:
                env_ex, try_is_then = sj_m
                try_br = stmt.then_branch if try_is_then else stmt.else_branch
                catch_br = stmt.else_branch if try_is_then else stmt.then_branch
                self.pre = []
                ev, et = self._emit_expr(env_ex)
                out = list(self.pre)
                self.pre = []
                sj_env = self.L.fresh("_sj_env")
                sj_sp = self.L.fresh("_sj_sp")
                sj_lbl = self.L.fresh("_sj_lbl")
                sj_it = self.L.fresh("_sji")
                out.append(f"{sj_env}: u32 := {self._coerce(ev, et, 'u32')}")
                out.append(f"{sj_sp}: u32 := _m.sp")
                saved_sj = self.active_setjmp_lbl
                self.active_setjmp_lbl = sj_lbl
                out.append(f"{sj_lbl}: for {sj_it} in 0..1 {{")
                if try_br is not None:
                    for sl in self._emit_stmt(try_br):
                        out.append(f"    {sl}")
                out.append("}")
                self.active_setjmp_lbl = saved_sj
                out.append(f"if _m.jmp_target == {sj_env} {{")
                out.append(f"    _m.jmp_target = 0u32")
                out.append(f"    _m.sp = {sj_sp}")
                if catch_br is not None:
                    for sl in self._emit_stmt(catch_br):
                        out.append(f"    {sl}")
                out.append(f"}} else if _m.jmp_target != 0u32 {{")
                for ul in self._emit_unwind_stmt():
                    out.append(f"    {ul}")
                out.append("}")
                return out
            if self.bounded_rec_info is not None and stmt is self.bounded_rec_info[3]:
                bp_idx, b_ty, _b_lim, _b_st, _b_rd = self.bounded_rec_info
                bp_nm = _safe_id(self.fn.params[bp_idx].name)
                out = [f"if _aara_{bp_nm} <= 0{b_ty} {{"]
                for sl in self._emit_stmt(stmt.then_branch):
                    out.append(f"    {sl}")
                out.append("}")
                return out
            elif_stmt: Optional[CIf] = None
            if isinstance(stmt.else_branch, CIf):
                elif_stmt = stmt.else_branch
            elif isinstance(stmt.else_branch, CBlock) and len(stmt.else_branch.stmts) == 1 and isinstance(stmt.else_branch.stmts[0], CIf):
                elif_stmt = stmt.else_branch.stmts[0]
            tw = self._try_emit_three_way_branchless(stmt, elif_stmt)
            if tw is not None:
                return tw
            out = []
            shared_hm: Dict[int, Tuple[str, str]] = {}
            elif_hm: Dict[int, Tuple[str, str]] = {}
            if (
                elif_stmt is not None
                and self._expr_is_load_cse_safe(stmt.cond)
                and self._expr_is_load_cse_safe(elif_stmt.cond)
            ):
                c_mut = _collect_local_mutated_vars(CExprStmt(stmt.cond))
                m1 = [
                    e for e in _walk_exprs(CExprStmt(stmt.cond))
                    if isinstance(e, CMember) and e.is_arrow and isinstance(e.base, CIdent)
                    and e.base.name not in c_mut and e.base.name not in self.addr_taken
                ]
                m2 = [
                    e for e in _walk_exprs(CExprStmt(elif_stmt.cond))
                    if isinstance(e, CMember) and e.is_arrow and isinstance(e.base, CIdent)
                    and e.base.name not in c_mut and e.base.name not in self.addr_taken
                ]
                k1 = {(m.base.name, m.field) for m in m1}  # type: ignore[union-attr]
                k2 = {(m.base.name, m.field) for m in m2}  # type: ignore[union-attr]
                common_k = k1 & k2
                if common_k:
                    cached_k: Dict[Tuple[str, str], Tuple[str, str]] = {}
                    for m in m1:
                        assert isinstance(m.base, CIdent)
                        kk = (m.base.name, m.field)
                        if kk not in common_k:
                            continue
                        if kk not in cached_k:
                            self.pre = []
                            addr, fty = self._emit_addr(m)
                            lv, lt = self._emit_load_scalar(addr, fty)
                            out.extend(self.pre)
                            self.pre = []
                            tmp = self.L.fresh("_ifc")
                            out.append(f"{tmp}: {lt} := {lv}")
                            cached_k[kk] = (tmp, lt)
                        shared_hm[id(m)] = cached_k[kk]
                    for m in m2:
                        assert isinstance(m.base, CIdent)
                        kk = (m.base.name, m.field)
                        if kk in cached_k:
                            elif_hm[id(m)] = cached_k[kk]
            saved_hm = self._hoisted_member_vals
            if shared_hm:
                self._hoisted_member_vals = dict(saved_hm)
                self._hoisted_member_vals.update(shared_hm)
            try:
                cv, ct = self._emit_expr(stmt.cond)
                out.extend(self.pre)
                self.pre = []
            finally:
                self._hoisted_member_vals = saved_hm
            out.append(f"if {self._coerce(cv, ct, 'bool')} {{")
            for sl in self._emit_stmt(stmt.then_branch):
                out.append(f"    {sl}")
            if stmt.else_branch is not None:
                out.append("} else {")
                if elif_hm and elif_stmt is not None:
                    # Emit elif_stmt directly with hoisted condition loads (NOT kept inside branches)
                    saved_hm2 = self._hoisted_member_vals
                    self._hoisted_member_vals = dict(saved_hm2)
                    self._hoisted_member_vals.update(elif_hm)
                    try:
                        ecv, ect = self._emit_expr(elif_stmt.cond)
                        e_pre = list(self.pre)
                        self.pre = []
                    finally:
                        self._hoisted_member_vals = saved_hm2
                    for pl in e_pre:
                        out.append(f"    {pl}")
                    out.append(f"    if {self._coerce(ecv, ect, 'bool')} {{")
                    for sl in self._emit_stmt(elif_stmt.then_branch):
                        out.append(f"        {sl}")
                    if elif_stmt.else_branch is not None:
                        out.append("    } else {")
                        for sl in self._emit_stmt(elif_stmt.else_branch):
                            out.append(f"        {sl}")
                    out.append("    }")
                else:
                    for sl in self._emit_stmt(stmt.else_branch):
                        out.append(f"    {sl}")
            out.append("}")
            return out
        if isinstance(stmt, (CWhile, CDoWhile)):
            if isinstance(stmt, CWhile) and self.goto_sm_lbl is None:
                bc = self._try_emit_bytecopy_memcpy(stmt)
                if bc is not None:
                    return bc
                bm = self._try_emit_bytematch_word_scan(stmt)
                if bm is not None:
                    return bm
            # Fast-path: AARA-certified monotone `while` (0 fuel, 0 1M cap)
            if isinstance(stmt, CWhile):
                aara_w = self._match_aara_while(stmt)
                if aara_w is not None:
                    w_vname, w_dir, w_k, w_step_idx = aara_w
                    self.pre = []
                    cv, ct = self._emit_expr(stmt.cond)
                    if not self.pre:
                        cond_b = self._coerce(cv, ct, "bool")
                        w_var = self.vars[w_vname]
                        w_stmts = stmt.body.stmts if isinstance(stmt.body, CBlock) else [stmt.body]
                        # Promote exit-free u8* `while (p < end) { ...; p++; }` to counted `for` so codegen hoists `zc_mp_`.
                        if (
                            w_dir == "inc"
                            and w_k == 1
                            and w_step_idx == len(w_stmts) - 1
                            and w_var.c_type.is_pointer
                            and w_var.zc_type == "u32"
                            and max(1, self.L.layout.sizeof_type(w_var.c_type.pointee())) == 1
                            and isinstance(stmt.cond, CBinOp)
                            and stmt.cond.op == "<"
                            and isinstance(stmt.cond.left, CIdent)
                            and stmt.cond.left.name == w_vname
                            and isinstance(stmt.cond.right, CIdent)
                            and stmt.cond.right.name in self.vars
                            and stmt.cond.right.name != w_vname
                            and self.vars[stmt.cond.right.name].zc_type == "u32"
                            and not self.vars[stmt.cond.right.name].in_mem
                            and not any(
                                isinstance(xs, (CBreak, CReturn, CGoto, CGotoExpr, CContinue, CWhile, CDoWhile, CFor))
                                for s_sub in w_stmts[:-1]
                                for xs in _walk_stmts(s_sub)
                            )
                        ):
                            ev_nm = stmt.cond.right.name
                            ev_zc = self.vars[ev_nm].zc_name
                            pv_zc = w_var.zc_name
                            # Algebraic F2-linear Slicing-by-4 promotion for `c = (c >> 8) ^ T[(c ^ *p) & 0xFF]`
                            def _unwrap_cast(e: CExpr) -> CExpr:
                                while isinstance(e, CCast):
                                    e = e.expr
                                return e

                            def _is_deref_ident(e: CExpr, nm: str) -> bool:
                                e = _unwrap_cast(e)
                                return isinstance(e, CUnaryOp) and e.op == "*" and isinstance(_unwrap_cast(e.operand), CIdent) and _unwrap_cast(e.operand).name == nm  # type: ignore[union-attr]

                            def _match_gf2_idx(e: CExpr, c_name: str, p_name: str) -> bool:
                                e = _unwrap_cast(e)
                                if not isinstance(e, CBinOp) or e.op != "&":
                                    return False
                                for lhs, rhs in ((e.left, e.right), (e.right, e.left)):
                                    if self.L.layout.eval_const(rhs) == 0xFF:
                                        x = _unwrap_cast(lhs)
                                        if isinstance(x, CBinOp) and x.op == "^":
                                            xl, xr = _unwrap_cast(x.left), _unwrap_cast(x.right)
                                            if (isinstance(xl, CIdent) and xl.name == c_name and _is_deref_ident(xr, p_name)) or (
                                                isinstance(xr, CIdent) and xr.name == c_name and _is_deref_ident(xl, p_name)
                                            ):
                                                return True
                                return False

                            def _match_gf2_byte_step(stmts_p: List[CStmt], p_name: str) -> Optional[Tuple[str, str]]:
                                idx_var: Optional[str] = None
                                idx_expr: Optional[CExpr] = None
                                assign_stmt: Optional[CStmt] = None
                                if len(stmts_p) == 2 and isinstance(stmts_p[0], CVarDecl) and stmts_p[0].init is not None:
                                    idx_var = stmts_p[0].name
                                    idx_expr = stmts_p[0].init
                                    assign_stmt = stmts_p[1]
                                elif len(stmts_p) == 1:
                                    assign_stmt = stmts_p[0]
                                else:
                                    return None
                                if not (isinstance(assign_stmt, CExprStmt) and isinstance(assign_stmt.expr, CAssign) and assign_stmt.expr.op == "=" and isinstance(assign_stmt.expr.target, CIdent)):
                                    return None
                                c_name = assign_stmt.expr.target.name
                                if c_name not in self.vars or c_name in (p_name, ev_nm) or self.vars[c_name].zc_type != "u32" or self.vars[c_name].in_mem:
                                    return None
                                rhs_e = _unwrap_cast(assign_stmt.expr.value)
                                if not isinstance(rhs_e, CBinOp) or rhs_e.op != "^":
                                    return None
                                for sh_cand, tb_cand in ((rhs_e.left, rhs_e.right), (rhs_e.right, rhs_e.left)):
                                    sh_u = _unwrap_cast(sh_cand)
                                    tb_u = _unwrap_cast(tb_cand)
                                    if (
                                        isinstance(sh_u, CBinOp) and sh_u.op == ">>"
                                        and isinstance(_unwrap_cast(sh_u.left), CIdent) and _unwrap_cast(sh_u.left).name == c_name  # type: ignore[union-attr]
                                        and self.L.layout.eval_const(sh_u.right) == 8
                                        and isinstance(tb_u, CIndex) and isinstance(tb_u.base, CIdent)
                                    ):
                                        t_name = tb_u.base.name
                                        if t_name in self.vars or t_name not in self.L.ro_const_u32_256:
                                            continue
                                        if idx_var is not None and idx_expr is not None:
                                            t_iu = _unwrap_cast(tb_u.index)
                                            if isinstance(t_iu, CIdent) and t_iu.name == idx_var and _match_gf2_idx(idx_expr, c_name, p_name):
                                                return (c_name, t_name)
                                        elif _match_gf2_idx(tb_u.index, c_name, p_name):
                                            return (c_name, t_name)
                                return None

                            gf2_m = _match_gf2_byte_step(w_stmts[:-1], w_vname)
                            if gf2_m is not None:
                                c_nm, t_gv = gf2_m
                                tabs = self.L._get_gf2_slice4_tables(t_gv)
                                if tabs is not None:
                                    ro0, ro1, ro2, ro3 = tabs
                                    c_zc = self.vars[c_nm].zc_name
                                    wb_v = self.L.fresh("_wb")
                                    wn_v = self.L.fresh("_wn")
                                    wn4_v = self.L.fresh("_wn4")
                                    wi4_v = self.L.fresh("_wi4")
                                    fl4_lbl = self.L.fresh("_gf4")
                                    wtb_v = self.L.fresh("_wtb")
                                    wtn_v = self.L.fresh("_wtn")
                                    wit_v = self.L.fresh("_wit")
                                    flt_lbl = self.L.fresh("_gft")
                                    return [
                                        f"if {pv_zc} < {ev_zc} {{",
                                        f"    {wb_v}: u32 := {pv_zc}",
                                        f"    {wn_v}: u32 := {ev_zc} -% {pv_zc}",
                                        f"    {wn4_v}: u32 := {wn_v} >> 2u32",
                                        f"    {fl4_lbl}: for {wi4_v} in 0u32..{wn4_v} {{",
                                        f"        {c_zc} = {c_zc} ^ mmu_ld_u32(({wb_v} +% ({wi4_v} *% 4u32)))",
                                        f"        {c_zc} = {ro3}[{c_zc} & 255u32] ^ {ro2}[({c_zc} >> 8u32) & 255u32] ^ {ro1}[({c_zc} >> 16u32) & 255u32] ^ {ro0}[({c_zc} >> 24u32) & 255u32]",
                                        "    }",
                                        f"    {wtb_v}: u32 := {wb_v} +% ({wn4_v} *% 4u32)",
                                        f"    {wtn_v}: u32 := {wn_v} & 3u32",
                                        f"    {flt_lbl}: for {wit_v} in 0u32..{wtn_v} {{",
                                        f"        {c_zc} = ({c_zc} >> 8u32) ^ {ro0}[({c_zc} ^ u32(mmu_ld_u8(({wtb_v} +% {wit_v})))) & 255u32]",
                                        "    }",
                                        f"    {pv_zc} = {ev_zc}",
                                        "}",
                                    ]
                            wb_v = self.L.fresh("_wb")
                            wi_v = self.L.fresh("_wi")
                            wn_v = self.L.fresh("_wn")
                            fl_lbl = self.L.fresh("_pwf")
                            old_p_zc = w_var.zc_name
                            w_var.zc_name = f"({wb_v} +% {wi_v})"
                            pw_inner: List[str] = []
                            try:
                                with self._var_scope():
                                    for s_sub in w_stmts[:-1]:
                                        for sl in self._emit_stmt(s_sub):
                                            pw_inner.append(f"        {sl}")
                            finally:
                                w_var.zc_name = old_p_zc
                            if not any("_zc_flat_alloca(" in sl for sl in pw_inner):
                                return (
                                    [
                                        f"if {pv_zc} < {ev_zc} {{",
                                        f"    {wb_v}: u32 := {pv_zc}",
                                        f"    {wn_v}: u32 := {ev_zc} -% {pv_zc}",
                                        f"    {fl_lbl}: for {wi_v} in 0u32..{wn_v} {{",
                                    ]
                                    + pw_inner
                                    + [
                                        "    }",
                                        f"    {pv_zc} = {ev_zc}",
                                        "}",
                                    ]
                                )
                        # Promote exit-free strided countdown `while (cnt >= K) { ...; p += S; cnt -= K; }` to counted `for`.
                        if (
                            w_dir == "dec"
                            and w_k >= 1
                            and w_var.zc_type in ("u32", "u64")
                            and not w_var.in_mem
                            and isinstance(stmt.cond, CBinOp)
                            and stmt.cond.op == ">="
                            and isinstance(stmt.cond.left, CIdent)
                            and stmt.cond.left.name == w_vname
                            and self.L.layout.eval_const(stmt.cond.right) == w_k
                            and len(w_stmts) >= 3
                            and w_step_idx in (len(w_stmts) - 1, len(w_stmts) - 2)
                        ):
                            ptr_step_idx = len(w_stmts) - 2 if w_step_idx == len(w_stmts) - 1 else len(w_stmts) - 1
                            ps_stmt = w_stmts[ptr_step_idx]
                            p_stride = None
                            p_nm = None
                            if (
                                isinstance(ps_stmt, CExprStmt)
                                and isinstance(ps_stmt.expr, CAssign)
                                and ps_stmt.expr.op == "+="
                                and isinstance(ps_stmt.expr.target, CIdent)
                            ):
                                p_cand = ps_stmt.expr.target.name
                                p_st_cand = self.L.layout.eval_const(ps_stmt.expr.value)
                                if p_cand != w_vname and p_cand in self.vars and p_st_cand in (1, 2, 4, 8):
                                    p_v = self.vars[p_cand]
                                    if (
                                        not p_v.in_mem
                                        and p_v.native_array_len is None
                                        and p_v.zc_type == "u32"
                                        and self._is_u8_ptr_ctype(p_v.c_type)
                                    ):
                                        p_nm = p_cand
                                        p_stride = p_st_cand
                            if p_nm is not None and p_stride is not None:
                                body_prefix = w_stmts[:-2]
                                has_ctrl = any(
                                    isinstance(xs, (CBreak, CReturn, CGoto, CGotoExpr, CContinue, CWhile, CDoWhile, CFor))
                                    for s_sub in body_prefix
                                    for xs in _walk_stmts(s_sub)
                                )
                                p_mut = set()
                                if not has_ctrl:
                                    for s_sub in body_prefix:
                                        p_mut.update(_collect_local_mutated_vars(s_sub))
                                has_addr_or_cnt_use = (
                                    has_ctrl
                                    or w_vname in p_mut
                                    or p_nm in p_mut
                                    or w_vname in self.addr_taken
                                    or p_nm in self.addr_taken
                                    or any(
                                        (isinstance(xe, CIdent) and xe.name == w_vname)
                                        or (isinstance(xe, CUnaryOp) and xe.op == "&" and isinstance(xe.operand, CIdent) and xe.operand.name in (w_vname, p_nm))
                                        for s_sub in body_prefix
                                        for xe in _walk_exprs(s_sub)
                                    )
                                )
                                if not has_addr_or_cnt_use:
                                    p_var = self.vars[p_nm]
                                    cnt_ty = w_var.zc_type
                                    cnt_zc = w_var.zc_name
                                    old_p_zc = p_var.zc_name
                                    wb_v = self.L.fresh("_swb")
                                    wi_v = self.L.fresh("_swi")
                                    wn_v = self.L.fresh("_swn")
                                    fl_lbl = self.L.fresh("_swf")
                                    if (w_k & (w_k - 1)) == 0:
                                        _sh = w_k.bit_length() - 1
                                        trips_expr = cnt_zc if _sh == 0 else f"({cnt_zc} >> {_sh}{cnt_ty})"
                                    else:
                                        trips_expr = f"({cnt_zc} / {w_k}{cnt_ty})"
                                    p_var.zc_name = (
                                        f"({wb_v} +% u32({wi_v}))"
                                        if p_stride == 1
                                        else f"({wb_v} +% (u32({wi_v}) *% {p_stride}u32))"
                                    )
                                    sw_inner: List[str] = []
                                    try:
                                        with self._var_scope():
                                            for s_sub in body_prefix:
                                                for sl in self._emit_stmt(s_sub):
                                                    sw_inner.append(f"        {sl}")
                                    finally:
                                        p_var.zc_name = old_p_zc
                                    if not any("_zc_flat_alloca(" in sl for sl in sw_inner):
                                        p_adv = (
                                            f"{wb_v} +% u32({wn_v})"
                                            if p_stride == 1
                                            else f"{wb_v} +% (u32({wn_v}) *% {p_stride}u32)"
                                        )
                                        c_adv = wn_v if w_k == 1 else f"({wn_v} *% {w_k}{cnt_ty})"
                                        return (
                                            [
                                                f"if {cnt_zc} >= {w_k}{cnt_ty} {{",
                                                f"    {wb_v}: u32 := {old_p_zc}",
                                                f"    {wn_v}: {cnt_ty} := {trips_expr}",
                                                f"    {fl_lbl}: for {wi_v} in 0{cnt_ty}..{wn_v} {{",
                                            ]
                                            + sw_inner
                                            + [
                                                "    }",
                                                f"    {old_p_zc} = {p_adv}",
                                                f"    {cnt_zc} = {cnt_zc} - {c_adv}",
                                                "}",
                                            ]
                                        )
                        lp_lbl = self.L.fresh("_wll")
                        lpsp = self.L.fresh("_wlsp")
                        loop_inner: List[str] = []
                        with self._var_scope():
                            self.switch_stack.append("")
                            self.loop_stack.append(lp_lbl)
                            for idx_s, s_sub in enumerate(w_stmts):
                                if idx_s == w_step_idx:
                                    if w_dir == "dec":
                                        loop_inner.append(f"    {w_var.zc_name} = {w_var.zc_name} - {w_k}{w_var.zc_type}")
                                    else:
                                        loop_inner.append(f"    {w_var.zc_name} = {w_var.zc_name} + 1{w_var.zc_type}")
                                else:
                                    for sl in self._emit_stmt(s_sub):
                                        loop_inner.append(f"    {sl}")
                            self.loop_stack.pop()
                            self.switch_stack.pop()
                        needs_sp = any("_zc_flat_alloca(" in sl for sl in loop_inner)
                        out = []
                        if needs_sp:
                            out.append(f"{lpsp}: u32 := _m.sp")
                        out.append(f"{lp_lbl}: while {cond_b} {{")
                        if needs_sp:
                            out.append(f"    _m.sp = {lpsp}")
                        out.extend(loop_inner)
                        out.append("}")
                        if needs_sp:
                            out.append(f"_m.sp = {lpsp}")
                        return out
                aara_mp = self._match_aara_while_multipath(stmt)
                if aara_mp is not None:
                    mp_vname, mp_op, mp_max_step, mp_end_nm = aara_mp
                    self.pre = []
                    cv, ct = self._emit_expr(stmt.cond)
                    if not self.pre:
                        cond_b = self._coerce(cv, ct, "bool")
                        mp_var = self.vars[mp_vname]
                        _max_ty = {"i32": 2147483647, "u32": 0xFFFFFFFF, "i64": 0x7FFFFFFFFFFFFFFF, "u64": 0xFFFFFFFFFFFFFFFF}
                        mp_stmts = stmt.body.stmts if isinstance(stmt.body, CBlock) else [stmt.body]
                        lp_lbl = self.L.fresh("_wll")
                        lpsp = self.L.fresh("_wlsp")
                        loop_inner = []
                        saved_inc = self._aara_inc_var
                        self._aara_inc_var = mp_vname
                        try:
                            with self._var_scope():
                                self.switch_stack.append("")
                                self.loop_stack.append(lp_lbl)
                                for s_sub in mp_stmts:
                                    for sl in self._emit_stmt(s_sub):
                                        loop_inner.append(f"    {sl}")
                                self.loop_stack.pop()
                                self.switch_stack.pop()
                        finally:
                            self._aara_inc_var = saved_inc
                        needs_sp = any("_zc_flat_alloca(" in sl for sl in loop_inner)
                        out = []
                        if mp_end_nm is not None and (mp_op == "<=" or mp_max_step > 1):
                            guard_lim = _max_ty[mp_var.zc_type] - mp_max_step
                            ev = self.vars[mp_end_nm]
                            out.append(f"if {ev.zc_name} > {guard_lim}{mp_var.zc_type} {{ mmu_trap() }}")
                        if needs_sp:
                            out.append(f"{lpsp}: u32 := _m.sp")
                        out.append(f"{lp_lbl}: while {cond_b} {{")
                        if needs_sp:
                            out.append(f"    _m.sp = {lpsp}")
                        out.extend(loop_inner)
                        out.append("}")
                        if needs_sp:
                            out.append(f"_m.sp = {lpsp}")
                        return out
                aara_le = self._match_aara_while_leading_exit(stmt)
                if aara_le is not None:
                    le_vname, le_op, le_max_step, le_end_nm, le_exit_if, le_rest = aara_le
                    self.pre = []
                    cv, ct = self._emit_expr(stmt.cond)
                    c_pre = list(self.pre)
                    self.pre = []
                    ev_c, et_c = self._emit_expr(le_exit_if.cond)
                    e_pre = list(self.pre)
                    self.pre = []
                    if not c_pre and not e_pre:
                        cond_b = self._coerce(cv, ct, "bool")
                        exit_cond_b = self._coerce(ev_c, et_c, "bool")
                        le_var = self.vars[le_vname]
                        _max_ty = {"i32": 2147483647, "u32": 0xFFFFFFFF, "i64": 0x7FFFFFFFFFFFFFFF, "u64": 0xFFFFFFFFFFFFFFFF}
                        lp_lbl = self.L.fresh("_wll")
                        lpsp = self.L.fresh("_wlsp")
                        loop_inner = []
                        saved_inc = self._aara_inc_var
                        self._aara_inc_var = le_vname
                        try:
                            with self._var_scope():
                                self.switch_stack.append("")
                                self.loop_stack.append(lp_lbl)
                                for s_sub in le_rest:
                                    for sl in self._emit_stmt(s_sub):
                                        loop_inner.append(f"    {sl}")
                                self.loop_stack.pop()
                                self.switch_stack.pop()
                        finally:
                            self._aara_inc_var = saved_inc
                        needs_sp = any("_zc_flat_alloca(" in sl for sl in loop_inner)
                        end_zc = (
                            self.vars[le_end_nm].zc_name
                            if le_end_nm is not None
                            else f"{self.L.layout.eval_const(le_exit_if.cond.right)}{le_var.zc_type}"
                        )
                        out = []
                        if le_end_nm is not None and (le_op == "<=" or le_max_step > 1):
                            guard_lim = _max_ty[le_var.zc_type] - le_max_step
                            out.append(f"if {end_zc} > {guard_lim}{le_var.zc_type} {{ mmu_trap() }}")
                        if needs_sp:
                            out.append(f"{lpsp}: u32 := _m.sp")
                        out.append(f"{lp_lbl}: while {le_var.zc_name} {le_op} {end_zc} && ({cond_b}) {{")
                        if needs_sp:
                            out.append(f"    _m.sp = {lpsp}")
                        out.extend(loop_inner)
                        out.append("}")
                        if needs_sp:
                            out.append(f"_m.sp = {lpsp}")
                        tb_stmts = le_exit_if.then_branch.stmts if isinstance(le_exit_if.then_branch, CBlock) else [le_exit_if.then_branch]
                        ep_stmts = tb_stmts[:-1] if isinstance(tb_stmts[-1], CBreak) else tb_stmts
                        out.append(f"if ({exit_cond_b}) && ({cond_b}) {{")
                        for s_ep in ep_stmts:
                            for sl in self._emit_stmt(s_ep):
                                out.append(f"    {sl}")
                        out.append("}")
                        return out
            # Single-level AARA-bounded loop (16.7M cap, 0 outer counter, 0 inner fuel branch)
            lp_v = self.L.fresh("_lp")
            lp_lbl = self.L.fresh("_lpl")
            done_v = self.L.fresh("_lpd")
            lpsp = self.L.fresh("_lpsp")
            dw_has_cont = isinstance(stmt, CDoWhile) and self._has_direct_continue(stmt.body)
            dw_ff = self.L.fresh("_dwf") if dw_has_cont else ""
            loop_inner = []
            if isinstance(stmt, CWhile):
                _wc_const = self.L.layout.eval_const(stmt.cond)
                if _wc_const is not None and _wc_const != 0:
                    pass
                else:
                    self.pre = []
                    cv, ct = self._emit_expr(stmt.cond)
                    for p in self.pre:
                        loop_inner.append(f"    {p}")
                    self.pre = []
                    loop_inner.append(f"    if !({self._coerce(cv, ct, 'bool')}) {{ {done_v} = true; stop {lp_lbl} }}")
            elif dw_has_cont:
                self.pre = []
                cv, ct = self._emit_expr(stmt.cond)
                c_pre = list(self.pre)
                self.pre = []
                loop_inner.append(f"    if !{dw_ff} {{")
                for p in c_pre:
                    loop_inner.append(f"        {p}")
                loop_inner.append(f"        if !({self._coerce(cv, ct, 'bool')}) {{ {done_v} = true; stop {lp_lbl} }}")
                loop_inner.append("    }")
                loop_inner.append(f"    {dw_ff} = false")
            self.loop_done_var[lp_lbl] = done_v
            self.switch_stack.append(lp_lbl)
            self.loop_stack.append(lp_lbl)
            for sl in self._emit_stmt(stmt.body):
                loop_inner.append(f"    {sl}")
            self.loop_stack.pop()
            self.switch_stack.pop()
            self.loop_done_var.pop(lp_lbl, None)
            if isinstance(stmt, CDoWhile) and not dw_has_cont:
                self.pre = []
                cv, ct = self._emit_expr(stmt.cond)
                for p in self.pre:
                    loop_inner.append(f"    {p}")
                self.pre = []
                loop_inner.append(f"    if !({self._coerce(cv, ct, 'bool')}) {{ {done_v} = true; stop {lp_lbl} }}")
            needs_sp = any("_zc_flat_alloca(" in sl for sl in loop_inner)
            out = [f"{done_v}: bool := false"]
            if dw_has_cont:
                out.append(f"{dw_ff}: bool := true")
            if needs_sp:
                out.append(f"{lpsp}: u32 := _m.sp")
            out.append(f"{lp_lbl}: for {lp_v} in 0u32..16777216u32 {{")
            if needs_sp:
                out.append(f"    _m.sp = {lpsp}")
            out.extend(loop_inner)
            out.append("}")
            out.append(f"if !{done_v} {{ mmu_trap() }}")
            if needs_sp:
                out.append(f"_m.sp = {lpsp}")
            return out
        if isinstance(stmt, CFor):
            # Fast-path: canonical counted `for (T v = lo; v < hi; v++)` -> native ZC `for v in lo..hi`
            # (zero extra induction variable, zero fuel-trap branch, zero 1M cap, AARA-proven bounded)
            counted = self._match_counted_for(stmt)
            if counted is not None:
                c_name, c_ty, zc_ty, lo_v, end_v, hi_expr = counted
                beq = self._try_emit_byte_eq_for(stmt, c_name, zc_ty, lo_v, end_v, hi_expr)
                if beq is not None:
                    return beq
                lp_lbl = self.L.fresh("_frl")
                lpsp = self.L.fresh("_frsp")
                zv = _safe_id(c_name)
                out = []
                hi_tok = f"{end_v}{zc_ty}"
                if hi_expr is not None:
                    self.pre = []
                    hv, ht = self._emit_expr(hi_expr)
                    out.extend(self.pre)
                    self.pre = []
                    if zc_ty.startswith("u"):
                        hi_v = self.L.fresh("_hi")
                        out.append(f"{hi_v}: {zc_ty} := {self._coerce(hv, ht, zc_ty)}")
                    else:
                        hir_v = self.L.fresh("_hir")
                        hi_v = self.L.fresh("_hi")
                        out.append(f"{hir_v}: {zc_ty} := {self._coerce(hv, ht, zc_ty)}")
                        out.append(f"{hi_v}: {zc_ty} := ({hir_v} < 0{zc_ty}) ? 0{zc_ty} : {hir_v}")
                    hi_tok = hi_v
                saved_var = self.vars.get(c_name)
                self.vars[c_name] = _VarSlot(zc_name=zv, zc_type=zc_ty, c_type=c_ty, in_mem=False)
                loop_inner = []
                self.switch_stack.append("")
                self.loop_stack.append(lp_lbl)
                for sl in self._emit_stmt(stmt.body):
                    loop_inner.append(f"    {sl}")
                self.loop_stack.pop()
                self.switch_stack.pop()
                if saved_var is None:
                    self.vars.pop(c_name, None)
                else:
                    self.vars[c_name] = saved_var
                needs_sp = any("_zc_flat_alloca(" in sl for sl in loop_inner)
                hoisted_allocs: List[str] = []
                if needs_sp:
                    _alloca_re = re.compile(r"^    ([A-Za-z_][A-Za-z0-9_]*): u32 := _zc_flat_alloca\([^,]+,\s*\d+u32,\s*\d+u32\)$")
                    _top_alloc_idxs: List[int] = []
                    _top_alloc_names: Set[str] = set()
                    _can_hoist = True
                    for _li, _sl in enumerate(loop_inner):
                        if "_zc_flat_alloca(" not in _sl:
                            continue
                        _m = _alloca_re.match(_sl)
                        if _m is None or _m.group(1) in _top_alloc_names:
                            _can_hoist = False
                            break
                        _top_alloc_idxs.append(_li)
                        _top_alloc_names.add(_m.group(1))
                    if _can_hoist and _top_alloc_idxs and not (_top_alloc_names & self._hoisted_alloc_names):
                        self._hoisted_alloc_names.update(_top_alloc_names)
                        _drop = set(_top_alloc_idxs)
                        hoisted_allocs = []
                        _body_stmts = stmt.body.stmts if isinstance(stmt.body, CBlock) else ([stmt.body] if stmt.body is not None else [])
                        for _i in _top_alloc_idxs:
                            _al_ln = loop_inner[_i].lstrip()
                            hoisted_allocs.append(_al_ln)
                            if _i + 1 < len(loop_inner):
                                _am = _alloca_re.match(loop_inner[_i])
                                _mm_re = re.match(r"^    mmu_memset\(([A-Za-z_][A-Za-z0-9_]*),\s*0u8,\s*(\d+)u64\)$", loop_inner[_i + 1])
                                if _am is not None and _mm_re is not None and _mm_re.group(1) == _am.group(1):
                                    if self._is_fully_overwritten_local_in_stmts(_am.group(1), _body_stmts):
                                        hoisted_allocs.append(loop_inner[_i + 1].lstrip())
                                        _drop.add(_i + 1)
                        loop_inner = [_sl for _i, _sl in enumerate(loop_inner) if _i not in _drop]
                if needs_sp:
                    out.append(f"{lpsp}: u32 := _m.sp")
                    out.extend(hoisted_allocs)
                out.append(f"{lp_lbl}: for {zv} in {lo_v}{zc_ty}..{hi_tok} {{")
                if needs_sp and not hoisted_allocs:
                    out.append(f"    _m.sp = {lpsp}")
                out.extend(loop_inner)
                out.append("}")
                if needs_sp:
                    out.append(f"_m.sp = {lpsp}")
                return out
            out = []
            saved_for_vars = dict(self.vars)
            if isinstance(stmt.init, CStmt):
                out.extend(self._emit_stmt(stmt.init))
            elif isinstance(stmt.init, CExpr):
                out.extend(self._emit_stmt(CExprStmt(stmt.init)))
            lp_v = self.L.fresh("_fri")
            lp_lbl = self.L.fresh("_frel")
            done_v = self.L.fresh("_frd")
            lpsp = self.L.fresh("_frsp")
            has_cont = stmt.step is not None and stmt.body is not None and self._has_direct_continue(stmt.body)
            ff = self.L.fresh("_ff") if has_cont else ""
            out.append(f"{done_v}: bool := false")
            if has_cont:
                out.append(f"{ff}: bool := true")
            loop_inner = []
            if has_cont:
                loop_inner.append(f"    if !{ff} {{")
                for sl in self._emit_stmt(CExprStmt(stmt.step)):
                    loop_inner.append(f"        {sl}")
                loop_inner.append("    }")
                loop_inner.append(f"    {ff} = false")
            if stmt.cond is not None:
                self.pre = []
                cv, ct = self._emit_expr(stmt.cond)
                for p in self.pre:
                    loop_inner.append(f"    {p}")
                self.pre = []
                loop_inner.append(f"    if !({self._coerce(cv, ct, 'bool')}) {{ {done_v} = true; stop {lp_lbl} }}")
            self.loop_done_var[lp_lbl] = done_v
            self.switch_stack.append(lp_lbl)
            self.loop_stack.append(lp_lbl)
            for sl in self._emit_stmt(stmt.body):
                loop_inner.append(f"    {sl}")
            self.loop_stack.pop()
            self.switch_stack.pop()
            self.loop_done_var.pop(lp_lbl, None)
            if stmt.step is not None and not has_cont:
                for sl in self._emit_stmt(CExprStmt(stmt.step)):
                    loop_inner.append(f"    {sl}")
            needs_sp = any("_zc_flat_alloca(" in sl for sl in loop_inner)
            if needs_sp:
                out.append(f"{lpsp}: u32 := _m.sp")
            out.append(f"{lp_lbl}: for {lp_v} in 0u32..16777216u32 {{")
            if needs_sp:
                out.append(f"    _m.sp = {lpsp}")
            out.extend(loop_inner)
            out.append("}")
            out.append(f"if !{done_v} {{ mmu_trap() }}")
            if needs_sp:
                out.append("_m.sp = " + lpsp)
            self.vars = saved_for_vars
            return out
        if isinstance(stmt, CSwitch):
            sv, _ = self._emit_expr(stmt.expr)
            out = list(self.pre)
            self.pre = []
            sw_val = self.L.fresh("_swv")
            out.append(f"{sw_val}: i64 := i64({sv})")
            # Try native ZC `switch` (lowers to C11 `switch` O(1) jump table) for non-fallthrough constant cases
            seen_case_vals: Set[int] = set()
            native_ok = True
            non_def_pairs: List[Tuple[int, Sequence[CStmt]]] = []
            def_stmts_opt: Optional[Sequence[CStmt]] = None
            for ci, c in enumerate(stmt.cases):
                for cs in c.stmts:
                    if any(isinstance(sub, CLabel) for sub in _walk_stmts(cs)):
                        native_ok = False
                        break
                if not native_ok:
                    break
                if c.value is None:
                    if def_stmts_opt is not None or ci != len(stmt.cases) - 1:
                        native_ok = False
                        break
                    def_stmts_opt = c.stmts
                else:
                    cv_int = self.L.layout.eval_const(c.value)
                    if cv_int is None or cv_int in seen_case_vals:
                        native_ok = False
                        break
                    if not c.stmts or not _stmt_always_exits_switch(c.stmts[-1]):
                        native_ok = False
                        break
                    seen_case_vals.add(cv_int)
                    non_def_pairs.append((cv_int, c.stmts))
            if native_ok and non_def_pairs:
                def _has_sw_break(st_list: Sequence[CStmt]) -> bool:
                    stk: List[CStmt] = list(st_list)
                    while stk:
                        cur = stk.pop()
                        if isinstance(cur, CBreak):
                            return True
                        if isinstance(cur, CBlock):
                            stk.extend(cur.stmts)
                        elif isinstance(cur, CIf):
                            stk.append(cur.then_branch)
                            if cur.else_branch is not None:
                                stk.append(cur.else_branch)
                        elif isinstance(cur, CLabel) and cur.stmt is not None:
                            stk.append(cur.stmt)
                    return False

                stripped_non_def: List[Tuple[int, List[CStmt]]] = []
                for cv_int, c_stmts in non_def_pairs:
                    ss = list(c_stmts)
                    if ss and isinstance(ss[-1], CBreak):
                        ss.pop()
                    stripped_non_def.append((cv_int, ss))
                stripped_def: List[CStmt] = list(def_stmts_opt) if def_stmts_opt is not None else []
                if stripped_def and isinstance(stripped_def[-1], CBreak):
                    stripped_def.pop()
                needs_wrap = any(_has_sw_break(ss) for _, ss in stripped_non_def) or _has_sw_break(stripped_def)
                sw_lbl = self.L.fresh("_swl")
                sw_ind = "    " if needs_wrap else ""
                if needs_wrap:
                    out.append(f"{sw_lbl}: for _sw_once in 0..1 {{")
                    self.switch_stack.append(sw_lbl)
                out.append(f"{sw_ind}switch {sw_val} {{")
                for cv_int, ss in stripped_non_def:
                    out.append(f"{sw_ind}    {cv_int}i64 => {{")
                    saved_case = dict(self.vars) if self.goto_sm_lbl is None else None
                    for st in ss:
                        for sl in self._emit_stmt(st):
                            out.append(f"{sw_ind}        {sl}")
                    if saved_case is not None:
                        self.vars = saved_case
                    out.append(f"{sw_ind}    }}")
                if stripped_def:
                    out.append(f"{sw_ind}    _ => {{")
                    saved_case = dict(self.vars) if self.goto_sm_lbl is None else None
                    for st in stripped_def:
                        for sl in self._emit_stmt(st):
                            out.append(f"{sw_ind}        {sl}")
                    if saved_case is not None:
                        self.vars = saved_case
                    out.append(f"{sw_ind}    }}")
                else:
                    out.append(f"{sw_ind}    _ => {{}}")
                out.append(f"{sw_ind}}}")
                if needs_wrap:
                    self.switch_stack.pop()
                    out.append("}")
                return out
            sw_fall = self.L.fresh("_swf")
            sw_lbl = self.L.fresh("_swl")
            out.append(f"{sw_fall}: bool := false")
            out.append(f"{sw_lbl}: for _sw_once in 0..1 {{")
            self.switch_stack.append(sw_lbl)
            # Emit non-default cases first, then default if present
            non_def = [c for c in stmt.cases if c.value is not None]
            defs = [c for c in stmt.cases if c.value is None]
            for c in non_def:
                cv, _ = self._emit_expr(c.value)
                cond_s = f"({sw_val} == i64({cv}))"
                out.append(f"    if {sw_fall} || ({cond_s}) {{")
                out.append(f"        {sw_fall} = true")
                saved_case = dict(self.vars) if self.goto_sm_lbl is None else None
                for st in c.stmts:
                    for sl in self._emit_stmt(st):
                        out.append(f"        {sl}")
                if saved_case is not None:
                    self.vars = saved_case
                out.append("    }")
            for c in defs:
                out.append(f"    if true {{")
                out.append(f"        {sw_fall} = true")
                saved_case = dict(self.vars) if self.goto_sm_lbl is None else None
                for st in c.stmts:
                    for sl in self._emit_stmt(st):
                        out.append(f"        {sl}")
                if saved_case is not None:
                    self.vars = saved_case
                out.append("    }")
            self.switch_stack.pop()
            out.append("}")
            return out
        if isinstance(stmt, CBreak):
            if self.switch_stack and self.switch_stack[-1]:
                tgt = self.switch_stack[-1]
                dv = self.loop_done_var.get(tgt)
                if dv is not None:
                    return [f"{dv} = true", f"stop {tgt}"]
                return [f"stop {tgt}"]
            if self.goto_sm_lbl is not None and self.sm_break_pc is not None:
                return [f"_zc_pc = {self.sm_break_pc}i32", f"next {self.goto_sm_lbl}"]
            return ["stop"]
        if isinstance(stmt, CContinue):
            if self.switch_stack and self.switch_stack[-1] and self.loop_stack:
                return [f"next {self.loop_stack[-1]}"]
            if self.goto_sm_lbl is not None and self.sm_continue_pc is not None and not self.loop_stack:
                return [f"_zc_pc = {self.sm_continue_pc}i32", f"next {self.goto_sm_lbl}"]
            return ["next"]
        if isinstance(stmt, CLabel):
            return self._emit_stmt(stmt.stmt) if stmt.stmt is not None else []
        if isinstance(stmt, CGoto):
            if self.cleanup_goto_target is not None and stmt.label == self.cleanup_goto_target[0]:
                return [f"stop {self.cleanup_goto_target[1]}"]
            if self.goto_sm_lbl is not None and stmt.label in self.label_pc:
                return [f"_zc_pc = {self.label_pc[stmt.label]}i32", f"next {self.goto_sm_lbl}"]
            raise CLiftError(f"unresolved goto `{stmt.label}` in flat mode", filename=self.L.unit.filename)
        if isinstance(stmt, CGotoExpr):
            if self.goto_sm_lbl is not None:
                if (
                    isinstance(stmt.target, CIndex)
                    and isinstance(stmt.target.base, CIdent)
                    and stmt.target.base.name in self.label_tables
                ):
                    pcs = self.label_tables[stmt.target.base.name]
                    iv, it = self._emit_expr(stmt.target.index)
                    out = list(self.pre)
                    self.pre = []
                    n_pcs = len(pcs)
                    base_pc = pcs[0]
                    if all(pcs[k] == base_pc + k for k in range(n_pcs)):
                        lt_v = self.L.fresh("_lt")
                        idx_u = self._coerce(iv, it, "u32")
                        out.append(f"{lt_v}: u32 := {idx_u}")
                        _idx_e = stmt.target.index
                        _is_masked_i32 = (
                            isinstance(_idx_e, CBinOp)
                            and _idx_e.op == "&"
                            and (
                                (isinstance(_idx_e.right, CIntLit) and 0 <= _idx_e.right.value <= 0x7FFFFFFF)
                                or (isinstance(_idx_e.left, CIntLit) and 0 <= _idx_e.left.value <= 0x7FFFFFFF)
                            )
                        ) or (it in ("u8", "u16"))
                        if base_pc == 0 and _is_masked_i32:
                            # Branchless dispatch: masked u32 <= 0x7fffffff is exact in i32;
                            # any index >= n_pcs falls directly into switch wildcard trap / computed-goto bounds check.
                            out.append(f"_zc_pc = i32({lt_v})")
                        else:
                            target_expr = lt_v if base_pc == 0 else f"({lt_v} +% {base_pc}u32)"
                            out.append(f"if {lt_v} < {n_pcs}u32 {{ _zc_pc = i32({target_expr}) }} else {{ mmu_trap(); stop {self.goto_sm_lbl} }}")
                    else:
                        lt_v = self.L.fresh("_lt")
                        idx_i = self._coerce(iv, it, "i32")
                        out.append(f"{lt_v}: i32 := {idx_i}")
                        out.append(f"switch {lt_v} {{")
                        for k, tpc in enumerate(pcs):
                            out.append(f"    {k}i32 => {{ _zc_pc = {tpc}i32 }}")
                        out.append(f"    _ => {{ mmu_trap(); stop {self.goto_sm_lbl} }}")
                        out.append("}")
                    out.append(f"next {self.goto_sm_lbl}")
                    return out
                tv, _ = self._emit_expr(stmt.target)
                out = list(self.pre)
                self.pre = []
                out.append(f"_zc_pc = i32({tv})")
                out.append(f"next {self.goto_sm_lbl}")
                return out
            raise CLiftError("computed goto outside state machine", filename=self.L.unit.filename)
        raise CLiftError(f"unsupported statement `{type(stmt).__name__}` in flat mode", filename=self.L.unit.filename)

    def _emit_body_with_goto_sm(self, stmts: Sequence[CStmt], lines: List[str]) -> None:
        def _contains_label(st: Optional[CStmt]) -> bool:
            if st is None:
                return False
            if isinstance(st, CLabel):
                return True
            if isinstance(st, CBlock):
                return any(_contains_label(x) for x in st.stmts)
            if isinstance(st, (CFor, CWhile, CDoWhile)):
                return _contains_label(st.body)
            if isinstance(st, CIf):
                return _contains_label(st.then_branch) or _contains_label(st.else_branch)
            if isinstance(st, CSwitch):
                return any(_contains_label(cs) for c in st.cases for cs in c.stmts)
            return False

        def _is_inf_loop(st: CStmt) -> bool:
            if isinstance(st, CFor):
                if st.init is None and st.step is None:
                    if st.cond is None:
                        return True
                    cv = self.L.layout.eval_const(st.cond)
                    return cv is not None and cv != 0
            if isinstance(st, CWhile):
                cv = self.L.layout.eval_const(st.cond)
                return cv is not None and cv != 0
            return False

        def _as_seq(st: CStmt) -> Sequence[CStmt]:
            return st.stmts if isinstance(st, CBlock) else [st]

        def _only_used_in_goto_index(root: Optional[CStmt], tbl_name: str) -> bool:
            # Verify tbl_name is only ever referenced as CIndex(CIdent(tbl_name), idx)
            # directly inside CGotoExpr.target (and never inside idx itself or anywhere else).
            def _bad_expr(e: Optional[CExpr]) -> bool:
                if e is None:
                    return False
                if isinstance(e, CIdent):
                    return e.name == tbl_name
                if isinstance(e, CUnaryOp):
                    return _bad_expr(e.operand)
                if isinstance(e, CBinOp):
                    return _bad_expr(e.left) or _bad_expr(e.right)
                if isinstance(e, CAssign):
                    return _bad_expr(e.target) or _bad_expr(e.value)
                if isinstance(e, CCast):
                    return _bad_expr(e.expr)
                if isinstance(e, CCall):
                    return _bad_expr(e.callee) or any(_bad_expr(a) for a in e.args)
                if isinstance(e, CMember):
                    return _bad_expr(e.base)
                if isinstance(e, CIndex):
                    return _bad_expr(e.base) or _bad_expr(e.index)
                if isinstance(e, CTernary):
                    return _bad_expr(e.cond) or _bad_expr(e.then_expr) or _bad_expr(e.else_expr)
                if isinstance(e, CComma):
                    return any(_bad_expr(sub) for sub in e.exprs)
                if isinstance(e, CInitList):
                    return any(_bad_expr(it) for it in e.items)
                if isinstance(e, (CSizeof, CAlignof)):
                    return _bad_expr(e.expr)
                if isinstance(e, CBuiltinTypesCompatible):
                    return False
                if isinstance(e, CBuiltinChooseExpr):
                    return _bad_expr(e.cond) or _bad_expr(e.then_expr) or _bad_expr(e.else_expr)
                if isinstance(e, CStmtExpr):
                    return _bad_stmt(e.body)
                return False

            def _bad_stmt(st: Optional[CStmt]) -> bool:
                if st is None:
                    return False
                if isinstance(st, CBlock):
                    return any(_bad_stmt(x) for x in st.stmts)
                if isinstance(st, CVarDecl):
                    if st.name == tbl_name:
                        return False  # checked separately for uniqueness
                    return _bad_expr(st.init)
                if isinstance(st, CExprStmt):
                    return _bad_expr(st.expr)
                if isinstance(st, CReturn):
                    return _bad_expr(st.value)
                if isinstance(st, CIf):
                    return _bad_expr(st.cond) or _bad_stmt(st.then_branch) or _bad_stmt(st.else_branch)
                if isinstance(st, (CWhile, CDoWhile)):
                    return _bad_expr(st.cond) or _bad_stmt(st.body)
                if isinstance(st, CFor):
                    init_bad = _bad_stmt(st.init) if isinstance(st.init, CStmt) else _bad_expr(st.init)
                    return init_bad or _bad_expr(st.cond) or _bad_expr(st.step) or _bad_stmt(st.body)
                if isinstance(st, CSwitch):
                    return _bad_expr(st.expr) or any(
                        _bad_expr(c.value) or any(_bad_stmt(cs) for cs in c.stmts) for c in st.cases
                    )
                if isinstance(st, CLabel):
                    return _bad_stmt(st.stmt)
                if isinstance(st, CGotoExpr):
                    if (
                        isinstance(st.target, CIndex)
                        and isinstance(st.target.base, CIdent)
                        and st.target.base.name == tbl_name
                    ):
                        return _bad_expr(st.target.index)
                    return _bad_expr(st.target)
                return False

            return not _bad_stmt(root)

        # 1. Detect foldable static const label-PC jump tables, then assign PCs
        #    (table order first so computed-goto dispatch collapses to O(1) add+bounds-check).
        all_fn_stmts = _walk_stmts(self.fn.body)
        all_label_names = {s.name for s in all_fn_stmts if isinstance(s, CLabel)}
        param_names = {p.name for p in self.fn.params}
        decl_counts: Dict[str, int] = {}
        for s in all_fn_stmts:
            if isinstance(s, CVarDecl):
                decl_counts[s.name] = decl_counts.get(s.name, 0) + 1
        cand_label_tables: Dict[str, List[str]] = {}
        for s in all_fn_stmts:
            if (
                isinstance(s, CVarDecl)
                and getattr(s, "is_static", False)
                and len(s.type.array_dims) == 1
                and isinstance(s.init, CInitList)
                and len(s.init.items) >= 2
                and all(isinstance(it, CAddrOfLabel) and it.label in all_label_names for it in s.init.items)
                and s.name not in param_names
                and decl_counts.get(s.name, 0) == 1
                and _only_used_in_goto_index(self.fn.body, s.name)
            ):
                cand_label_tables[s.name] = [it.label for it in s.init.items]  # type: ignore[union-attr]

        if cand_label_tables:
            pc_next = 0
            primary_tbl = max(cand_label_tables.values(), key=lambda ls: len(set(ls)))
            for lname in primary_tbl:
                if lname not in self.label_pc:
                    self.label_pc[lname] = pc_next
                    pc_next += 1
        else:
            pc_next = 1
        for s in all_fn_stmts:
            if isinstance(s, CLabel) and s.name not in self.label_pc:
                self.label_pc[s.name] = pc_next
                pc_next += 1
        for tname, tlabels in cand_label_tables.items():
            if all(ln in self.label_pc for ln in tlabels):
                self.label_tables[tname] = tuple(self.label_pc[ln] for ln in tlabels)
                self.folded_label_table_names.add(tname)
        _has_unfolded_goto_expr = any(
            isinstance(s, CGotoExpr)
            and not (
                isinstance(s.target, CIndex)
                and isinstance(s.target.base, CIdent)
                and s.target.base.name in self.label_tables
            )
            for s in all_fn_stmts
        )
        _has_any_goto_expr = any(isinstance(s, CGotoExpr) for s in all_fn_stmts)
        synth_pc = [pc_next]

        def _alloc_pc() -> int:
            v = synth_pc[0]
            synth_pc[0] += 1
            return v

        # 2. Flatten label-containing blocks, branches, loops, and switches into
        #    [pc, items, fallthrough_pc, break_pc, continue_pc]
        entry_pc = _alloc_pc() if cand_label_tables else 0
        blocks: List[List[Any]] = [[entry_pc, [], None, None, None]]
        hoist_decls: List[CVarDecl] = []

        def _flatten_seq(
            seq: Sequence[CStmt],
            break_pc: Optional[int] = None,
            continue_pc: Optional[int] = None,
        ) -> None:
            for st in seq:
                if isinstance(st, CLabel):
                    lpc = self.label_pc[st.name]
                    if blocks[-1][2] is None:
                        blocks[-1][2] = lpc
                    blocks.append([lpc, [], None, break_pc, continue_pc])
                    if st.stmt is not None:
                        _flatten_seq([st.stmt], break_pc, continue_pc)
                elif isinstance(st, CBlock) and _contains_label(st):
                    _flatten_seq(st.stmts, break_pc, continue_pc)
                elif isinstance(st, CIf) and _contains_label(st):
                    then_pc = _alloc_pc()
                    else_pc = _alloc_pc() if st.else_branch is not None else None
                    after_pc = _alloc_pc()
                    blocks[-1][1].append(("_BR", st.cond, then_pc, else_pc if else_pc is not None else after_pc))
                    blocks[-1][2] = after_pc
                    blocks.append([then_pc, [], None, break_pc, continue_pc])
                    _flatten_seq(_as_seq(st.then_branch), break_pc, continue_pc)
                    if blocks[-1][2] is None:
                        blocks[-1][2] = after_pc
                    if else_pc is not None and st.else_branch is not None:
                        blocks.append([else_pc, [], None, break_pc, continue_pc])
                        _flatten_seq(_as_seq(st.else_branch), break_pc, continue_pc)
                        if blocks[-1][2] is None:
                            blocks[-1][2] = after_pc
                    blocks.append([after_pc, [], None, break_pc, continue_pc])
                elif isinstance(st, CWhile) and _contains_label(st.body):
                    head_pc = _alloc_pc()
                    after_pc = _alloc_pc()
                    if blocks[-1][2] is None:
                        blocks[-1][2] = head_pc
                    if _is_inf_loop(st):
                        blocks.append([head_pc, [], None, after_pc, head_pc])
                    else:
                        body_pc = _alloc_pc()
                        blocks.append([head_pc, [("_BR", st.cond, body_pc, after_pc)], after_pc, after_pc, head_pc])
                        blocks.append([body_pc, [], None, after_pc, head_pc])
                    _flatten_seq(_as_seq(st.body), break_pc=after_pc, continue_pc=head_pc)
                    if blocks[-1][2] is None:
                        blocks[-1][2] = head_pc
                    blocks.append([after_pc, [], None, break_pc, continue_pc])
                elif isinstance(st, CDoWhile) and _contains_label(st.body):
                    body_pc = _alloc_pc()
                    cond_pc = _alloc_pc()
                    after_pc = _alloc_pc()
                    if blocks[-1][2] is None:
                        blocks[-1][2] = body_pc
                    blocks.append([body_pc, [], None, after_pc, cond_pc])
                    _flatten_seq(_as_seq(st.body), break_pc=after_pc, continue_pc=cond_pc)
                    if blocks[-1][2] is None:
                        blocks[-1][2] = cond_pc
                    blocks.append([cond_pc, [("_BR", st.cond, body_pc, after_pc)], after_pc, after_pc, cond_pc])
                    blocks.append([after_pc, [], None, break_pc, continue_pc])
                elif isinstance(st, CFor) and _contains_label(st.body):
                    if st.init is not None:
                        if isinstance(st.init, CStmt):
                            _flatten_seq([st.init], break_pc, continue_pc)
                        else:
                            blocks[-1][1].append(CExprStmt(st.init))
                    head_pc = _alloc_pc()
                    step_pc = _alloc_pc()
                    after_pc = _alloc_pc()
                    if blocks[-1][2] is None:
                        blocks[-1][2] = head_pc
                    if st.cond is not None:
                        body_pc = _alloc_pc()
                        blocks.append([head_pc, [("_BR", st.cond, body_pc, after_pc)], after_pc, after_pc, step_pc])
                        blocks.append([body_pc, [], None, after_pc, step_pc])
                    else:
                        blocks.append([head_pc, [], None, after_pc, step_pc])
                    _flatten_seq(_as_seq(st.body), break_pc=after_pc, continue_pc=step_pc)
                    if blocks[-1][2] is None:
                        blocks[-1][2] = step_pc
                    step_items: List[Any] = [CExprStmt(st.step)] if st.step is not None else []
                    blocks.append([step_pc, step_items, head_pc, after_pc, step_pc])
                    blocks.append([after_pc, [], None, break_pc, continue_pc])
                elif isinstance(st, CSwitch) and _contains_label(st):
                    after_pc = _alloc_pc()
                    case_pcs = [_alloc_pc() for _ in st.cases]
                    case_pairs = [
                        (c.value, cpc)
                        for c, cpc in zip(st.cases, case_pcs)
                        if not c.is_default and c.value is not None
                    ]
                    default_pc = next(
                        (cpc for c, cpc in zip(st.cases, case_pcs) if c.is_default or c.value is None),
                        after_pc,
                    )
                    blocks[-1][1].append(("_SW", st.expr, case_pairs, default_pc))
                    blocks[-1][2] = after_pc
                    for c, cpc in zip(st.cases, case_pcs):
                        blocks.append([cpc, [], None, after_pc, continue_pc])
                        _flatten_seq(c.stmts, break_pc=after_pc, continue_pc=continue_pc)
                    blocks.append([after_pc, [], None, break_pc, continue_pc])
                else:
                    if isinstance(st, CVarDecl) and not getattr(st, "is_static", False):
                        hoist_decls.append(st)
                    blocks[-1][1].append(st)

        _flatten_seq(stmts)
        # Assign default sequential fallthrough PCs
        for idx in range(len(blocks)):
            if blocks[idx][2] is None:
                blocks[idx][2] = blocks[idx + 1][0] if idx + 1 < len(blocks) else -1

        # 3. Hoist only CVarDecls from flattened label-containing scopes (skip static & label-free blocks)
        for s in hoist_decls:
            if s.name in self.vars:
                continue
            ty = s.type
            sz = max(1, self.L.layout.sizeof_type(ty))
            al = max(1, self.L.layout.align_of(ty))
            if s.name in self.addr_taken or ty.array_dims or (ty.kind in ("struct", "union") and ty.ptr_depth == 0):
                addr_v = _safe_id(s.name)
                lines.append(f"    {addr_v}: u32 := _zc_flat_alloca({self.m_arg}, {sz}u32, {al}u32)")
                lines.append(f"    mmu_memset({addr_v}, 0u8, {sz}u64)")
                self.vars[s.name] = _VarSlot(zc_name=addr_v, zc_type="u32", c_type=ty, in_mem=True)
            else:
                zc_ty = self.L.layout.scalar_zc_type(ty)
                zv = _safe_id(s.name)
                lines.append(f"    {zv}: {zc_ty} := {self._zero_val(zc_ty)}")
                self.vars[s.name] = _VarSlot(zc_name=zv, zc_type=zc_ty, c_type=ty, in_mem=False)

        sm_lbl = self.L.fresh("_zc_sm")
        self.goto_sm_lbl = sm_lbl
        self._sm_hoist_items = []
        self._sm_hoist_total = 0
        self._sm_hoist_max_al = 1
        self._sm_loop_depth = 0
        sm_arms: List[Tuple[int, List[str]]] = []
        sm_body: List[str] = []
        try:
            for bpc, bstms, next_pc, b_brk, b_cont in blocks:
                arm_saved_vars = dict(self.vars)
                self.sm_break_pc = b_brk
                self.sm_continue_pc = b_cont
                arm_lines: List[str] = []
                ends_with_term = False
                for st in bstms:
                    if isinstance(st, tuple) and st[0] == "_BR":
                        _, cond_e, t_pc, f_pc = st
                        self.pre = []
                        cv, ct = self._emit_expr(cond_e)
                        for pl in self.pre:
                            arm_lines.append(f"                    {pl}")
                        self.pre = []
                        cb = self._coerce(cv, ct, "bool")
                        arm_lines.append(f"                    if {cb} {{ _zc_pc = {t_pc}i32 }} else {{ _zc_pc = {f_pc}i32 }}")
                        arm_lines.append(f"                    next {sm_lbl}")
                        ends_with_term = True
                    elif isinstance(st, tuple) and st[0] == "_SW":
                        _, scrut_e, case_pairs, def_pc = st
                        self.pre = []
                        sv, st_z = self._emit_expr(scrut_e)
                        for pl in self.pre:
                            arm_lines.append(f"                    {pl}")
                        self.pre = []
                        sw_v = self.L.fresh("_smsw")
                        arm_lines.append(f"                    {sw_v}: i64 := {self._coerce(sv, st_z, 'i64')}")
                        for ve, cpc in case_pairs:
                            self.pre = []
                            vv, vt = self._emit_expr(ve)
                            for pl in self.pre:
                                arm_lines.append(f"                    {pl}")
                            self.pre = []
                            arm_lines.append(f"                    if {sw_v} == {self._coerce(vv, vt, 'i64')} {{ _zc_pc = {cpc}i32; next {sm_lbl} }}")
                        arm_lines.append(f"                    _zc_pc = {def_pc}i32")
                        arm_lines.append(f"                    next {sm_lbl}")
                        ends_with_term = True
                    else:
                        for sl in self._emit_stmt(st):
                            arm_lines.append(f"                    {sl}")
                if not ends_with_term:
                    arm_lines.append(f"                    _zc_pc = {next_pc}i32")
                self.vars = arm_saved_vars
                sm_arms.append((bpc, arm_lines))
            _hoisted_items = self._sm_hoist_items
            _hoist_total = self._sm_hoist_total
            _hoist_max_al = self._sm_hoist_max_al
        finally:
            self._sm_hoist_items = None
            self._sm_hoist_total = 0
            self._sm_hoist_max_al = 1
            self._sm_loop_depth = 0
        # Agnostic common-tail hoisting: factor the single most profitable
        # identical suffix ending in `next <sm_lbl>` out of >= 3 switch arms to
        # the bottom of the SM loop (zero extra branch, zero extra dispatch).
        _shared_tail: Optional[List[str]] = None
        _next_tok = f"next {sm_lbl}"
        _stop_tok = f"stop {sm_lbl}"
        _fresh_re = re.compile(r"\b(_(?:jc|post|ldc|la|lptr|fndisp|smsw|lt|t|tmp|cond|br|cast|retv|sret|cb|pf|arr|idx|off|sp0|hb)_\d+)\b")
        _decl_re = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*[^=]+:=")
        _ident_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_]*)\b")
        _str_lit_re = re.compile(r'b?"(?:\\.|[^"\\])*"')

        def _strip_dead_after_next(al: List[str]) -> List[str]:
            if len(al) >= 2 and al[-2].strip() == _next_tok and al[-1].strip().startswith("_zc_pc = "):
                return al[:-1]
            return al

        def _canon_tail(tl: List[str]) -> Tuple[str, ...]:
            mapping: Dict[str, str] = {}
            out: List[str] = []
            for ln in tl:
                def _sub(m: "re.Match[str]") -> str:
                    nm = m.group(1)
                    if nm not in mapping:
                        mapping[nm] = f"__T{len(mapping)}"
                    return mapping[nm]
                out.append(_fresh_re.sub(_sub, ln.strip()))
            return tuple(out)

        def _tail_is_self_contained(prefix: List[str], tail: List[str]) -> bool:
            # Verify brace balance and that tail doesn't reference prefix-local vars
            # or emit `stop`/`next` targeting anything other than sm_lbl.
            depth = 0
            tail_decls: Set[str] = set()
            tail_ids: Set[str] = set()
            for ln in tail:
                ns = _str_lit_re.sub("", ln)
                if _stop_tok in ns or re.search(r"\b(?:stop|next)\s+(?!" + re.escape(sm_lbl) + r"\b)", ns):
                    return False
                depth += ns.count("{") - ns.count("}")
                if depth < 0:
                    return False
                dm = _decl_re.match(ns)
                if dm:
                    tail_decls.add(dm.group(1))
                for im in _ident_re.finditer(ns):
                    tail_ids.add(im.group(1))
            if depth != 0:
                return False
            # Also require prefix itself to be brace-balanced (tail starts at arm top level)
            pdepth = 0
            prefix_decls: Set[str] = set()
            for ln in prefix:
                ns = _str_lit_re.sub("", ln)
                pdepth += ns.count("{") - ns.count("}")
                dm = _decl_re.match(ns)
                if dm:
                    prefix_decls.add(dm.group(1))
            if pdepth != 0:
                return False
            # Exclude fresh temps declared inside tail from shadowing check
            bad_refs = (tail_ids - tail_decls) & prefix_decls
            return not bad_refs

        if len(sm_arms) >= 3:
            _trimmed: List[Tuple[int, List[str], bool]] = []
            for bpc, al in sm_arms:
                al2 = _strip_dead_after_next(al)
                has_next = bool(al2) and al2[-1].strip() == _next_tok
                _trimmed.append((bpc, al2, has_next))
            _n_with_next = sum(1 for _, _, hn in _trimmed if hn)
            if _n_with_next >= 3:
                _max_k = min(28, max(len(al2) for _, al2, hn in _trimmed if hn))
                _best_score = 0
                _best_canon: Optional[Tuple[str, ...]] = None
                _best_k = 0
                _best_raw: Optional[List[str]] = None
                for k in range(_max_k, 2, -1):
                    # Fast upper bound prune
                    if k * _n_with_next <= _best_score:
                        break
                    groups: Dict[Tuple[str, ...], Tuple[int, List[str]]] = {}
                    for _bpc, al2, hn in _trimmed:
                        if not hn or len(al2) < k:
                            continue
                        tail = al2[-k:]
                        if not _tail_is_self_contained(al2[:-k], tail):
                            continue
                        ct_key = _canon_tail(tail)
                        if ct_key in groups:
                            groups[ct_key] = (groups[ct_key][0] + 1, groups[ct_key][1])
                        else:
                            groups[ct_key] = (1, tail)
                    for ct_key, (cnt, sample_tail) in groups.items():
                        if cnt >= 3:
                            score = cnt * k
                            if score > _best_score:
                                _best_score = score
                                _best_canon = ct_key
                                _best_k = k
                                _best_raw = sample_tail
                if _best_canon is not None and _best_raw is not None:
                    # Emit hoisted tail right after `switch` (strip trailing `next sm_lbl`).
                    _shared_tail = []
                    for ln in _best_raw[:-1]:
                        _shared_tail.append(ln[12:] if ln.startswith("            ") else ln)
                    _new_arms: List[Tuple[int, List[str]]] = []
                    for bpc, al2, hn in _trimmed:
                        if hn and len(al2) >= _best_k and _canon_tail(al2[-_best_k:]) == _best_canon and _tail_is_self_contained(al2[:-_best_k], al2[-_best_k:]):
                            # Falls through out of `switch` directly into `_shared_tail`!
                            _new_arms.append((bpc, al2[:-_best_k]))
                        else:
                            # Skip `_shared_tail` by jumping directly to next loop iteration.
                            last_s = al2[-1].strip() if al2 else ""
                            if last_s != _next_tok and last_s != _stop_tok and not last_s.startswith("return"):
                                al2 = al2 + [f"                    {_next_tok}"]
                            _new_arms.append((bpc, al2))
                    sm_arms = _new_arms

        # Agnostic empty-trampoline folding (synthetic non-user PCs only, incl. entry PC 0).
        _user_pcs = set(self.label_pc.values())
        _pc_assign_re = re.compile(r"^_zc_pc = (-?\d+)i32$")
        _pc_subst_re = re.compile(r"\b_zc_pc = (-?\d+)i32\b")
        _tramp_map: Dict[int, int] = {}
        for _bpc, _al in sm_arms:
            if _bpc in _user_pcs:
                continue
            _st = [ln.strip() for ln in _al if ln.strip()]
            if len(_st) == 1:
                _m1 = _pc_assign_re.match(_st[0])
                if _m1 and int(_m1.group(1)) != _bpc:
                    _tramp_map[_bpc] = int(_m1.group(1))
            elif len(_st) == 2 and _st[1] == _next_tok:
                _m1 = _pc_assign_re.match(_st[0])
                if _m1 and int(_m1.group(1)) != _bpc:
                    _tramp_map[_bpc] = int(_m1.group(1))

        def _resolve_pc(_p: int) -> int:
            _seen: Set[int] = set()
            while _p in _tramp_map and _p not in _seen:
                _seen.add(_p)
                _p = _tramp_map[_p]
            return _p

        init_pc = _resolve_pc(entry_pc)
        if _tramp_map:
            _folded_arms: List[Tuple[int, List[str]]] = []
            for _bpc, _al in sm_arms:
                if _bpc in _tramp_map and _resolve_pc(_bpc) != _bpc:
                    continue
                _new_al = [
                    _pc_subst_re.sub(lambda m: f"_zc_pc = {_resolve_pc(int(m.group(1)))}i32", ln)
                    for ln in _al
                ]
                _folded_arms.append((_bpc, _new_al))
            sm_arms = _folded_arms
            if _shared_tail is not None:
                _shared_tail = [
                    _pc_subst_re.sub(lambda m: f"_zc_pc = {_resolve_pc(int(m.group(1)))}i32", ln)
                    for ln in _shared_tail
                ]

        # Agnostic 1-statement pure forwarding-arm inline:
        # e.g. `B => { x = expr; _zc_pc = T; next sm }` -> inline `x = expr; _zc_pc = T; next sm`
        # at every jump site (eliminates a wasted dispatch hop on hot call transitions).
        _hoisted_entry_stmts: List[str] = []
        if not _has_unfolded_goto_expr:
            _tbl_pcs_all: Set[int] = set()
            for _tpcs in self.label_tables.values():
                _tbl_pcs_all.update(_tpcs)
            _fwd_1: Dict[int, Tuple[str, int]] = {}
            for _bpc, _al in sm_arms:
                if _bpc in _tbl_pcs_all:
                    continue
                _st = [ln.strip() for ln in _al if ln.strip()]
                if len(_st) == 3 and _st[2] == _next_tok:
                    _s0 = _st[0]
                    _m_t = _pc_assign_re.match(_st[1])
                    if (
                        _m_t
                        and int(_m_t.group(1)) != _bpc
                        and not any(tok in _s0 for tok in ("{", "}", ":=", "return", "stop", "next", "_zc_pc"))
                    ):
                        _fwd_1[_bpc] = (_s0, int(_m_t.group(1)))
            _fwd_1 = {k: v for k, v in _fwd_1.items() if v[1] not in _fwd_1}
            if _fwd_1:
                _new_sm_arms: List[Tuple[int, List[str]]] = []
                for _bpc, _al in sm_arms:
                    _out_al: List[str] = []
                    _idx_l = 0
                    while _idx_l < len(_al):
                        if _idx_l + 1 < len(_al) and _al[_idx_l + 1].strip() == _next_tok:
                            _mf = _pc_assign_re.match(_al[_idx_l].strip())
                            if _mf and int(_mf.group(1)) in _fwd_1:
                                _fs, _ft = _fwd_1[int(_mf.group(1))]
                                _find = _al[_idx_l][: len(_al[_idx_l]) - len(_al[_idx_l].lstrip())]
                                _out_al.append(f"{_find}{_fs}")
                                _out_al.append(f"{_find}_zc_pc = {_ft}i32")
                                _out_al.append(_al[_idx_l + 1])
                                _idx_l += 2
                                continue
                        _out_al.append(_al[_idx_l])
                        _idx_l += 1
                    _new_sm_arms.append((_bpc, _out_al))
                sm_arms = _new_sm_arms
                if init_pc in _fwd_1:
                    _es, _et = _fwd_1[init_pc]
                    _hoisted_entry_stmts.append(f"    {_es}")
                    init_pc = _et
                # Drop forwarded arms that are no longer referenced anywhere.
                _fref: Set[int] = {init_pc}
                _fref.update(_tbl_pcs_all)
                for _bpc, _al in sm_arms:
                    for _ln in _al:
                        for _mref in _pc_subst_re.finditer(_ln):
                            _fref.add(int(_mref.group(1)))
                if _shared_tail is not None:
                    for _ln in _shared_tail:
                        for _mref in _pc_subst_re.finditer(_ln):
                            _fref.add(int(_mref.group(1)))
                sm_arms = [
                    (_bpc, _al) for _bpc, _al in sm_arms if _bpc not in _fwd_1 or _bpc in _fref
                ]

        # Agnostic empty fallthrough-arm bypass: if an arm is completely empty and
        # falls straight into `_shared_tail`, any arm ending with `_zc_pc = ft; next`
        # at top-level brace depth falls straight into `_shared_tail` instead.
        if _shared_tail is not None:
            _empty_ft_pcs = {
                _bpc for _bpc, _al in sm_arms if not any(ln.strip() for ln in _al)
            }
            if _empty_ft_pcs:
                _bypassed_arms: List[Tuple[int, List[str]]] = []
                for _bpc, _al in sm_arms:
                    _trimmed_al = list(_al)
                    while _trimmed_al and not _trimmed_al[-1].strip():
                        _trimmed_al.pop()
                    if len(_trimmed_al) >= 2 and _trimmed_al[-1].strip() == _next_tok:
                        _mft = _pc_assign_re.match(_trimmed_al[-2].strip())
                        if _mft and int(_mft.group(1)) in _empty_ft_pcs:
                            _pref = _trimmed_al[:-2]
                            _pd = 0
                            for _ln in _pref:
                                _ns = _str_lit_re.sub("", _ln)
                                _pd += _ns.count("{") - _ns.count("}")
                            if _pd == 0:
                                _bypassed_arms.append((_bpc, _pref))
                                continue
                    _bypassed_arms.append((_bpc, _al))
                sm_arms = _bypassed_arms
                # Drop empty fallthrough arms that are no longer referenced anywhere.
                if not _has_unfolded_goto_expr:
                    _ref_pcs: Set[int] = {init_pc}
                    for _t_pcs in self.label_tables.values():
                        _ref_pcs.update(_t_pcs)
                    for _bpc, _al in sm_arms:
                        for _ln in _al:
                            for _mref in _pc_subst_re.finditer(_ln):
                                _ref_pcs.add(int(_mref.group(1)))
                    if _shared_tail is not None:
                        for _ln in _shared_tail:
                            for _mref in _pc_subst_re.finditer(_ln):
                                _ref_pcs.add(int(_mref.group(1)))
                    sm_arms = [
                        (_bpc, _al)
                        for _bpc, _al in sm_arms
                        if _bpc not in _empty_ft_pcs or _bpc in _ref_pcs
                    ]

        # Agnostic single-arm SM collapse (e.g. tail-retry loops like `retry: switch { ... default: goto retry }`).
        _collapsed_single_lines: Optional[List[str]] = None
        if (
            len(sm_arms) == 1
            and sm_arms[0][0] == init_pc
            and _shared_tail is None
            and not _has_any_goto_expr
        ):
            _raw_single = [ln[8:] if ln.startswith("        ") else ln for ln in sm_arms[0][1]]
            _cand_single: List[str] = []
            _si = 0
            while _si < len(_raw_single):
                _st_cur = _raw_single[_si].strip()
                _ind_cur = _raw_single[_si][: len(_raw_single[_si]) - len(_raw_single[_si].lstrip())]
                _mcur = _pc_assign_re.match(_st_cur)
                if _mcur:
                    _tgt = int(_mcur.group(1))
                    if _tgt == init_pc and _si + 1 < len(_raw_single) and _raw_single[_si + 1].strip() == _next_tok:
                        _cand_single.append(_raw_single[_si + 1])
                        _si += 2
                        continue
                    if _tgt == -1:
                        _cand_single.append(f"{_ind_cur}stop {sm_lbl}")
                        if _si + 1 < len(_raw_single) and _raw_single[_si + 1].strip() == _next_tok:
                            _si += 2
                        else:
                            _si += 1
                        continue
                _cand_single.append(_raw_single[_si])
                _si += 1
            if not any("_zc_pc" in ln for ln in _cand_single):
                _collapsed_single_lines = _cand_single

        _sm_done = self.L.fresh("_smd")
        if _collapsed_single_lines is None:
            def _rewrite_exit_lines(raw_lns: List[str]) -> List[str]:
                out_lns: List[str] = []
                _i = 0
                while _i < len(raw_lns):
                    _cur = raw_lns[_i]
                    _st = _cur.strip()
                    if _st == "_zc_pc = -1i32":
                        _ind = _cur[: len(_cur) - len(_cur.lstrip())]
                        out_lns.append(f"{_ind}{_sm_done} = true; stop {sm_lbl}")
                        if _i + 1 < len(raw_lns) and raw_lns[_i + 1].strip() == _next_tok:
                            _i += 2
                            continue
                        _i += 1
                        continue
                    out_lns.append(re.sub(r"\b_zc_pc = -1i32\b", f"{_sm_done} = true; stop {sm_lbl}", _cur))
                    _i += 1
                return out_lns

            sm_arms = [(_bpc, _rewrite_exit_lines(_al)) for _bpc, _al in sm_arms]
            if _shared_tail is not None:
                _shared_tail = _rewrite_exit_lines(_shared_tail)

        for bpc, al in sm_arms:
            sm_body.append(f"                {bpc}i32 => {{")
            sm_body.extend(al)
            sm_body.append("                }")
        if _hoisted_items:
            _hbase = self.L.fresh("_hb")
            lines.append(f"    {_hbase}: u32 := _zc_flat_alloca({self.m_arg}, {_hoist_total}u32, {_hoist_max_al}u32)")
            for _ha, _off, _al_i in _hoisted_items:
                if _off == 0:
                    lines.append(f"    {_ha}: u32 := {_hbase}")
                else:
                    lines.append(f"    {_ha}: u32 := {_hbase} +% {_off}u32")
        sp_sm: Optional[str] = None
        _all_sm_lines = sm_body + (_shared_tail or [])
        if any("_zc_flat_alloca(" in sl for sl in _all_sm_lines):
            sp_sm = self.L.fresh("_sp_sm")
            lines.append(f"    {sp_sm}: u32 := {self.m_arg}.sp")
        if _hoisted_entry_stmts:
            lines.extend(_hoisted_entry_stmts)
        if _collapsed_single_lines is not None:
            _has_loop_jmp = any(_next_tok in ln or _stop_tok in ln for ln in _collapsed_single_lines)
            if _has_loop_jmp:
                lines.append(f"    {_sm_done}: bool := false")
                lines.append(f"    {sm_lbl}: for _zc_step in 0u64..4294967296u64 {{")
                if sp_sm is not None:
                    lines.append(f"        {self.m_arg}.sp = {sp_sm}")
                for _cln in _collapsed_single_lines:
                    if _cln.strip() == _stop_tok:
                        _cind = _cln[: len(_cln) - len(_cln.lstrip())]
                        lines.append(f"{_cind}{_sm_done} = true; {_stop_tok}")
                    else:
                        lines.append(_cln)
                lines.append("    }")
                lines.append(f"    if !{_sm_done} {{ mmu_trap() }}")
            else:
                for _cln in _collapsed_single_lines:
                    lines.append(_cln[4:] if _cln.startswith("    ") else _cln)
        elif init_pc == -1:
            pass
        else:
            lines.append(f"    _zc_pc: i32 := {init_pc}i32")
            lines.append(f"    {_sm_done}: bool := false")
            lines.append(f"    {sm_lbl}: for _zc_step in 0u64..4294967296u64 {{")
            if sp_sm is not None:
                lines.append(f"        {self.m_arg}.sp = {sp_sm}")
            lines.append("        switch _zc_pc {")
            lines.extend(sm_body)
            lines.append(f"            _ => {{ mmu_trap(); stop {sm_lbl} }}")
            lines.append("        }")
            if _shared_tail is not None:
                lines.extend(_shared_tail)
            lines.append("    }")
            lines.append(f"    if !{_sm_done} {{ mmu_trap() }}")
        if sp_sm is not None:
            lines.append(f"    {self.m_arg}.sp = {sp_sm}")
        self.sm_break_pc = None
        self.sm_continue_pc = None
        self.goto_sm_lbl = None

    def _emit_dyn_init(self, addr_expr: str, ty: CType, init: CExpr, out: List[str]) -> None:
        if isinstance(init, CStrLit) and ty.array_dims and ty.ptr_depth == 0:
            raw = init.value.encode("latin-1") + b"\x00"
            max_n = self.L.layout.sizeof_type(ty)
            if max_n > 0:
                raw = raw[:max_n]
            for i, b in enumerate(raw):
                out.append(f"mmu_st_u8(({addr_expr} +% {i}u32), {b}u8)")
            return
        saved_pre = self.pre
        if isinstance(init, CInitList):
            has_desig = any(d for d in init.designators)
            if ty.array_dims:
                elem_ty = replace(ty, array_dims=ty.array_dims[1:])
                esz = max(1, self.L.layout.sizeof_type(elem_ty))
                arr_idx = 0
                for idx, item in enumerate(init.items):
                    desig = init.designators[idx] if idx < len(init.designators) else ""
                    if desig and desig.startswith("["):
                        rb = desig.find("]")
                        if rb > 1:
                            if rb + 1 < len(desig):
                                ch = self.L.layout.resolve_designator_chain(ty, desig)
                                if ch is not None:
                                    leaf_off, leaf_ty, bit_off, bit_w = ch
                                    faddr = f"({addr_expr} +% {leaf_off}u32)"
                                    if bit_off is not None and bit_w is not None:
                                        self.pre = []
                                        v, vt = self._emit_expr(item)
                                        out.extend(self.pre)
                                        self.pre = []
                                        self._emit_bitfield_store(faddr, leaf_ty, bit_off, bit_w, v, vt, out)
                                    else:
                                        self._emit_dyn_init(faddr, leaf_ty, item, out)
                                    try:
                                        arr_idx = int(desig[1:rb].strip(), 0) + 1
                                    except ValueError:
                                        arr_idx += 1
                                    continue
                            try:
                                arr_idx = int(desig[1:rb].strip(), 0)
                            except ValueError:
                                pass
                    self._emit_dyn_init(f"({addr_expr} +% {arr_idx * esz}u32)", elem_ty, item, out)
                    arr_idx += 1
                self.pre = saved_pre
                return
            if ty.kind in ("struct", "union") and ty.ptr_depth == 0:
                if has_desig:
                    fields = [f for f in self.L.layout._fields_of(ty) if f.name or f.bitfield_width is None]
                    name_to_idx = {f.name: i for i, f in enumerate(fields) if f.name}
                    pos_idx = 0
                    for idx, item in enumerate(init.items):
                        desig = init.designators[idx] if idx < len(init.designators) else ""
                        if desig and ("[" in desig or desig.count(".") > 1):
                            ch = self.L.layout.resolve_designator_chain(ty, desig)
                            if ch is not None:
                                leaf_off, leaf_ty, bit_off, bit_w = ch
                                faddr = f"({addr_expr} +% {leaf_off}u32)"
                                if bit_off is not None and bit_w is not None:
                                    self.pre = []
                                    v, vt = self._emit_expr(item)
                                    out.extend(self.pre)
                                    self.pre = []
                                    self._emit_bitfield_store(faddr, leaf_ty, bit_off, bit_w, v, vt, out)
                                else:
                                    self._emit_dyn_init(faddr, leaf_ty, item, out)
                                top_fn = desig[1:].split(".", 1)[0].split("[", 1)[0] if desig.startswith(".") else ""
                                if top_fn in name_to_idx:
                                    pos_idx = name_to_idx[top_fn] + 1
                                continue
                        if desig and desig.startswith("."):
                            fname = desig[1:].split(".", 1)[0]
                            if fname in name_to_idx:
                                pos_idx = name_to_idx[fname]
                        if pos_idx >= len(fields):
                            continue
                        fname = fields[pos_idx].name
                        pos_idx += 1
                        if not fname:
                            continue
                        bi = self.L.layout.bitfield_info(ty, fname)
                        if bi is not None:
                            off, fty, bit_off, bit_w = bi
                            faddr = f"({addr_expr} +% {off}u32)"
                            if bit_off is not None and bit_w is not None:
                                self.pre = []
                                v, vt = self._emit_expr(item)
                                out.extend(self.pre)
                                self.pre = []
                                self._emit_bitfield_store(faddr, fty, bit_off, bit_w, v, vt, out)
                            else:
                                self._emit_dyn_init(faddr, fty, item, out)
                    self.pre = saved_pre
                    return
                for fname, item in self._resolve_struct_init_items(ty, init):
                    bi = self.L.layout.bitfield_info(ty, fname)
                    if bi is not None:
                        off, fty, bit_off, bit_w = bi
                        faddr = f"({addr_expr} +% {off}u32)"
                        if bit_off is not None and bit_w is not None:
                            self.pre = []
                            v, vt = self._emit_expr(item)
                            out.extend(self.pre)
                            self.pre = []
                            self._emit_bitfield_store(faddr, fty, bit_off, bit_w, v, vt, out)
                        else:
                            self._emit_dyn_init(faddr, fty, item, out)
                self.pre = saved_pre
                return
            if init.items:
                self.pre = []
                v, vt = self._emit_expr(init.items[0])
                out.extend(self.pre)
                self.pre = saved_pre
                self._emit_store_scalar(addr_expr, ty, v, vt, out)
            else:
                self.pre = saved_pre
            return
        self.pre = []
        v, vt = self._emit_expr(init)
        out.extend(self.pre)
        self.pre = saved_pre
        self._emit_store_scalar(addr_expr, ty, v, vt, out)

    def _eval_const_in_fn(self, expr: Optional[CExpr], _depth: int = 0) -> Optional[int]:
        if expr is None or _depth > 32:
            return None
        if isinstance(expr, CBuiltinTypesCompatible):
            ta = self._resolve_typeof(expr.type_a)
            tb = self._resolve_typeof(expr.type_b)
            return 1 if self.L.layout.types_compatible(ta, tb) else 0
        if isinstance(expr, CAlignof):
            if expr.target_type is not None:
                return self.L.layout.align_of(self._resolve_typeof(expr.target_type))
            if expr.expr is not None:
                ct = self._infer_ctype(expr.expr)
                if ct is not None:
                    return self.L.layout.align_of(self._resolve_typeof(ct))
            return None
        if isinstance(expr, CSizeof):
            if expr.target_type is not None:
                return self.L.layout.sizeof_type(self._resolve_typeof(expr.target_type))
            if expr.expr is not None:
                ct = self._infer_ctype(expr.expr)
                if ct is not None:
                    return self.L.layout.sizeof_type(self._resolve_typeof(ct))
            return None
        if isinstance(expr, COffsetof):
            tty = self._resolve_typeof(expr.target_type)
            return self.L.layout.offsetof_field(tty, expr.field)
        if isinstance(expr, CBuiltinChooseExpr):
            cv = self._eval_const_in_fn(expr.cond, _depth + 1)
            if cv is not None:
                return self._eval_const_in_fn(expr.then_expr if cv else expr.else_expr, _depth + 1)
            return None
        if isinstance(expr, CTernary):
            cv = self._eval_const_in_fn(expr.cond, _depth + 1)
            if cv is not None:
                return self._eval_const_in_fn(expr.then_expr if cv else expr.else_expr, _depth + 1)
            return None
        if isinstance(expr, CCast):
            return self._eval_const_in_fn(expr.expr, _depth + 1)
        if isinstance(expr, CUnaryOp):
            v = self._eval_const_in_fn(expr.operand, _depth + 1)
            if v is not None:
                if expr.op == "!":
                    return 0 if v else 1
                if expr.op == "~":
                    return ~v
                if expr.op == "-":
                    return -v
                if expr.op == "+":
                    return v
            return None
        if isinstance(expr, CBinOp):
            l = self._eval_const_in_fn(expr.left, _depth + 1)
            if expr.op == "&&" and l == 0:
                return 0
            if expr.op == "||" and l is not None and l != 0:
                return 1
            r = self._eval_const_in_fn(expr.right, _depth + 1)
            if l is not None and r is not None:
                if expr.op == "&&":
                    return 1 if (l and r) else 0
                if expr.op == "||":
                    return 1 if (l or r) else 0
                if expr.op == "==":
                    return 1 if l == r else 0
                if expr.op == "!=":
                    return 1 if l != r else 0
                if expr.op == "<":
                    return 1 if l < r else 0
                if expr.op == "<=":
                    return 1 if l <= r else 0
                if expr.op == ">":
                    return 1 if l > r else 0
                if expr.op == ">=":
                    return 1 if l >= r else 0
                if expr.op == "+":
                    return l + r
                if expr.op == "-":
                    return l - r
                if expr.op == "*":
                    return l * r
                if expr.op == "&":
                    return l & r
                if expr.op == "|":
                    return l | r
                if expr.op == "^":
                    return l ^ r
                if expr.op == "<<":
                    return l << r
                if expr.op == ">>":
                    return l >> r
                if expr.op in ("/", "%") and r != 0:
                    q = abs(l) // abs(r)
                    if (l < 0) != (r < 0):
                        q = -q
                    return q if expr.op == "/" else (l - q * r)
            return None
        return self.L.layout.eval_const(expr)

    def _emit_expr(self, expr: CExpr) -> Tuple[str, str]:
        if isinstance(expr, CBuiltinTypesCompatible):
            ta = self._resolve_typeof(expr.type_a)
            tb = self._resolve_typeof(expr.type_b)
            return ("1i32" if self.L.layout.types_compatible(ta, tb) else "0i32"), "i32"
        if isinstance(expr, CBuiltinChooseExpr):
            cv = self._eval_const_in_fn(expr.cond)
            if cv is not None:
                return self._emit_expr(expr.then_expr if cv else expr.else_expr)
            return self._emit_expr(CTernary(cond=expr.cond, then_expr=expr.then_expr, else_expr=expr.else_expr))
        if isinstance(expr, CIntLit):
            suf_l = "l" in (expr.suffix or "").lower()
            if expr.is_unsigned:
                if expr.bit_width >= 64 or suf_l or expr.value > 0xFFFFFFFF:
                    return f"{expr.value}u64", "u64"
                return f"{expr.value}u32", "u32"
            if expr.value > 0x7FFFFFFFFFFFFFFF:
                return f"{expr.value}u64", "u64"
            if expr.bit_width >= 64 or suf_l or expr.value < -2147483648 or expr.value > 2147483647:
                return f"{expr.value}i64", "i64"
            return f"{expr.value}i32", "i32"
        if isinstance(expr, CFloatLit):
            raw_clean = expr.raw.strip()
            if raw_clean.startswith(("0x", "0X", "+0x", "+0X", "-0x", "-0X")) or "p" in raw_clean or "P" in raw_clean:
                return _hex_float_to_zc_bits_expr(raw_clean, expr.is_f32)
            raw_f = raw_clean.rstrip("lLfF")
            if raw_f.startswith("."):
                raw_f = "0" + raw_f
            if raw_f.endswith("."):
                raw_f = raw_f + "0"
            raw_f = raw_f.replace(".e", ".0e").replace(".E", ".0E")
            if "." not in raw_f and "e" not in raw_f and "E" not in raw_f:
                raw_f = raw_f + ".0"
            return (f"{raw_f}f32", "f32") if expr.is_f32 else (raw_f, "f64")
        if isinstance(expr, CCharLit):
            return f"{expr.value}i32", "i32"
        if isinstance(expr, CStrLit):
            addr = self.L.intern_str(expr.value)
            return f"{addr}u32", "u32"
        if isinstance(expr, CAddrOfLabel):
            if expr.label in self.label_pc:
                return f"{self.label_pc[expr.label]}u32", "u32"
            raise CLiftError(f"unresolved label address `&&{expr.label}` in flat mode", filename=self.L.unit.filename)
        if isinstance(expr, CIdent):
            if expr.name in self.vars:
                v = self.vars[expr.name]
                if v.in_mem:
                    if v.c_type.array_dims:
                        return v.zc_name, "u32"
                    return self._emit_load_scalar(v.zc_name, v.c_type)
                return v.zc_name, v.zc_type
            if expr.name == "NULL":
                return "0u32", "u32"
            if expr.name in self.L.globals:
                gaddr, gty = self.L.globals[expr.name]
                if self.L.extern_mode == "abi" and expr.name in self.L._extern_global_names:
                    self.L.record_extern_symbol("global", expr.name, addr=gaddr, ctype=self.L.layout.scalar_zc_type(gty))
                if gty.array_dims:
                    return f"{gaddr}u32", "u32"
                return self._emit_load_scalar(f"{gaddr}u32", gty)
            if expr.name in self.L.layout.enum_consts:
                ev = self.L.layout.enum_consts[expr.name]
                if 2147483647 < ev <= 0xFFFFFFFF:
                    return f"{ev}u32", "u32"
                if ev > 0x7FFFFFFFFFFFFFFF:
                    return f"{ev}u64", "u64"
                if ev < -2147483648 or ev > 2147483647:
                    return f"{ev}i64", "i64"
                return f"{ev}i32", "i32"
            if expr.name in self.L.fn_tags:
                return f"{self.L.fn_tags[expr.name]}u32", "u32"
            if self.L.extern_mode == "abi":
                if expr.name in self.L.extern_fn_protos:
                    pf = self.L.extern_fn_protos[expr.name]
                    self.L.ensure_extern_fn_stub(expr.name, [self.L.layout.scalar_zc_type(p.type) for p in pf.params])
                    return f"{self.L.fn_tags[expr.name]}u32", "u32"
                gaddr, gty = self.L.bind_extern_global(expr.name)
                return self._emit_load_scalar(f"{gaddr}u32", gty)
            raise CLiftError(f"unknown identifier `{expr.name}` in flat mode", filename=self.L.unit.filename)
        if isinstance(expr, CCast):
            ev, et = self._emit_expr(expr.expr)
            dt = self.L.layout.scalar_zc_type(self._resolve_typeof(expr.target_type))
            return self._coerce(ev, et, dt), dt
        if isinstance(expr, CAlignof):
            if expr.target_type is not None:
                return f"{self.L.layout.align_of(self._resolve_typeof(expr.target_type))}u64", "u64"
            ct = self._infer_ctype(expr.expr) if expr.expr is not None else None
            return f"{self.L.layout.align_of(self._resolve_typeof(ct)) if ct is not None else 8}u64", "u64"
        if isinstance(expr, CSizeof):
            if expr.target_type is not None:
                return f"{self.L.layout.sizeof_type(self._resolve_typeof(expr.target_type))}u64", "u64"
            ct = self._infer_ctype(expr.expr) if expr.expr is not None else None
            return f"{self.L.layout.sizeof_type(self._resolve_typeof(ct)) if ct is not None else 8}u64", "u64"
        if isinstance(expr, COffsetof):
            tty = self._resolve_typeof(expr.target_type)
            off = self.L.layout.offsetof_field(tty, expr.field)
            if off is None:
                raise CLiftError(f"offsetof unknown field `{expr.field}`", filename=self.L.unit.filename)
            return f"{off}u64", "u64"
        if isinstance(expr, CUnaryOp):
            if expr.op == "&":
                addr, _ = self._emit_addr(expr.operand)
                return addr, "u32"
            if expr.op == "*":
                if isinstance(expr.operand, CIdent) and expr.operand.name in self.vars and self.vars[expr.operand.name].is_ref_scalar:
                    rv = self.vars[expr.operand.name]
                    return rv.zc_name, rv.zc_type
                op_ty = self._infer_ctype(expr.operand)
                if op_ty is not None and op_ty.kind == "fn_ptr" and op_ty.ptr_depth <= 1 and not op_ty.array_dims:
                    return self._emit_expr(expr.operand)
                addr, elem_ty = self._emit_addr(expr)
                if elem_ty.ptr_depth == 0 and (elem_ty.array_dims or elem_ty.kind in ("struct", "union", "fn_ptr")):
                    return addr, "u32"
                return self._emit_load_scalar(addr, elem_ty)
            if expr.op == "!":
                ev, et = self._emit_expr(expr.operand)
                return f"!({self._coerce(ev, et, 'bool')})", "bool"
            if expr.op == "-":
                ev, et = self._emit_expr(expr.operand)
                if et in ("bool", "u8", "i8", "u16", "i16"):
                    ev, et = self._coerce(ev, et, "i32"), "i32"
                folded = _fold_zc_unary("-", ev, et)
                if folded is not None:
                    return folded, et
                return (f"(0{et} -% {ev})", et) if et.startswith("u") else (f"(-{ev})", et)
            if expr.op == "~":
                ev, et = self._emit_expr(expr.operand)
                if et in ("bool", "u8", "i8", "u16", "i16"):
                    ev, et = self._coerce(ev, et, "i32"), "i32"
                folded = _fold_zc_unary("~", ev, et)
                if folded is not None:
                    return folded, et
                return f"(~{ev})", et
            if expr.op == "+":
                ev, et = self._emit_expr(expr.operand)
                if et in ("bool", "u8", "i8", "u16", "i16"):
                    return self._coerce(ev, et, "i32"), "i32"
                return ev, et
            if expr.op in ("++", "--"):
                step = 1
                if (
                    isinstance(expr.operand, CUnaryOp)
                    and expr.operand.op == "*"
                    and isinstance(expr.operand.operand, CIdent)
                    and expr.operand.operand.name in self.vars
                    and self.vars[expr.operand.operand.name].is_ref_scalar
                ):
                    v = self.vars[expr.operand.operand.name]
                    op_s = ("+%" if expr.op == "++" else "-%") if v.zc_type.startswith("u") else ("+" if expr.op == "++" else "-")
                    if expr.is_postfix:
                        tmp = self.L.fresh("_post")
                        self.pre.append(f"{tmp}: {v.zc_type} := {v.zc_name}")
                        self.pre.append(f"{v.zc_name} = {v.zc_name} {op_s} 1{v.zc_type}")
                        return tmp, v.zc_type
                    self.pre.append(f"{v.zc_name} = {v.zc_name} {op_s} 1{v.zc_type}")
                    return v.zc_name, v.zc_type
                if isinstance(expr.operand, CIndex) and isinstance(expr.operand.base, CIdent) and expr.operand.base.name in self.vars and self.vars[expr.operand.base.name].native_array_len is not None:
                    v = self.vars[expr.operand.base.name]
                    iv, it = self._emit_expr(expr.operand.index)
                    idx_u64 = self._coerce(iv, it, "u64")
                    if isinstance(expr.operand.index, (CIdent, CIntLit)):
                        idx_e = idx_u64
                    else:
                        idx_e = self.L.fresh("_aix")
                        self.pre.append(f"{idx_e}: u64 := {idx_u64}")
                    old_tmp = self.L.fresh("_apost")
                    op_s = ("+%" if expr.op == "++" else "-%") if v.zc_type.startswith("u") else ("+" if expr.op == "++" else "-")
                    self.pre.append(f"{old_tmp}: {v.zc_type} := {v.zc_name}[{idx_e}]")
                    new_e = f"({old_tmp} {op_s} 1{v.zc_type})"
                    self.pre.append(f"{v.zc_name}[{idx_e}] = {new_e}")
                    return (old_tmp, v.zc_type) if expr.is_postfix else (new_e, v.zc_type)
                if isinstance(expr.operand, CIdent) and expr.operand.name in self.vars and not self.vars[expr.operand.name].in_mem:
                    v = self.vars[expr.operand.name]
                    if v.c_type.is_pointer:
                        step = max(1, self.L.layout.sizeof_type(v.c_type.pointee()))
                    use_aara_plus = (expr.op in ("++", "post++") and self._aara_inc_var == expr.operand.name and step == 1)
                    op_s = "+" if use_aara_plus else (("+" if expr.op == "++" else "-") + ("%" if v.zc_type.startswith("u") else ""))
                    if expr.is_postfix:
                        tmp = self.L.fresh("_post")
                        self.pre.append(f"{tmp}: {v.zc_type} := {v.zc_name}")
                        self.pre.append(f"{v.zc_name} = {v.zc_name} {op_s} {step}{v.zc_type}")
                        return tmp, v.zc_type
                    self.pre.append(f"{v.zc_name} = {v.zc_name} {op_s} {step}{v.zc_type}")
                    return v.zc_name, v.zc_type
                addr, ty = self._emit_addr(expr.operand)
                if ty.is_pointer:
                    step = max(1, self.L.layout.sizeof_type(ty.pointee()))
                old_v, old_t = self._emit_load_scalar(addr, ty)
                tmp = self.L.fresh("_mpost")
                self.pre.append(f"{tmp}: {old_t} := {old_v}")
                op_s = ("+%" if expr.op == "++" else "-%") if old_t.startswith("u") else ("+" if expr.op == "++" else "-")
                new_v = f"({tmp} {op_s} {step}{old_t})"
                self._emit_store_scalar(addr, ty, new_v, old_t, self.pre)
                return (tmp, old_t) if expr.is_postfix else (new_v, old_t)
        if isinstance(expr, (CMember, CIndex)):
            if isinstance(expr, CIndex) and isinstance(expr.base, CIdent) and expr.base.name in self.vars and self.vars[expr.base.name].native_array_len is not None:
                v = self.vars[expr.base.name]
                iv, it = self._emit_expr(expr.index)
                return f"{v.zc_name}[{self._coerce(iv, it, 'u64')}]", v.zc_type
            if isinstance(expr, CIndex) and isinstance(expr.base, CIdent) and expr.base.name in self.L.ro_const_arrays and expr.base.name not in self.vars:
                ro_name, _arr_len, elem_zc, _gty = self.L.ro_const_arrays[expr.base.name]
                iv, _it = self._emit_expr(expr.index)
                return f"{ro_name}[{iv}]", elem_zc
            if isinstance(expr, CMember):
                h_hit = self._hoisted_member_vals.get(id(expr))
                if h_hit is not None:
                    return h_hit
                if expr.is_arrow and isinstance(expr.base, CIdent) and expr.base.name in self.const_vtable_params:
                    vmap = self.L.const_vtable_globals.get(self.const_vtable_params[expr.base.name], {})
                    if expr.field in vmap:
                        tgt = vmap[expr.field]
                        return (f"{self.L.fn_tags[tgt]}u32", "u32") if tgt is not None else ("0u32", "u32")
                bf = self._member_bitfield_info(expr)
                if bf is not None:
                    return self._emit_bitfield_load(bf[0], bf[1], bf[2], bf[3])
            addr, fty = self._emit_addr(expr)
            if fty.array_dims:
                return addr, "u32"
            return self._emit_load_scalar(addr, fty)
        if isinstance(expr, CAssign):
            if (
                expr.op == "="
                and isinstance(expr.value, CCall)
                and isinstance(expr.value.callee, CIdent)
                and self.L._is_alias_free_sret_callee(expr.value.callee.name)
                and not (isinstance(expr.target, CMember) and self._member_bitfield_info(expr.target) is not None)
                and not any(
                    isinstance(sub, (CAssign, CCall)) or (isinstance(sub, CUnaryOp) and sub.op in ("++", "--"))
                    for a in expr.value.args
                    for sub in _walk_exprs(CExprStmt(a))
                )
            ):
                lhs_cty = self._infer_ctype(expr.target)
                callee_rt = self.L.funcs[expr.value.callee.name].ret_type
                if (
                    lhs_cty is not None
                    and lhs_cty.kind == callee_rt.kind
                    and lhs_cty.name == callee_rt.name
                    and lhs_cty.ptr_depth == 0
                    and not lhs_cty.array_dims
                ):
                    lhs_addr, _ = self._emit_addr(expr.target)
                    if _IDENT_RE.fullmatch(lhs_addr):
                        lhs_dst = lhs_addr
                    else:
                        lhs_dst = self.L.fresh("_sret_dst")
                        self.pre.append(f"{lhs_dst}: u32 := {lhs_addr}")
                    call_s, _crt = self._emit_call(expr.value, sret_dest=lhs_dst)
                    self.pre.append(f"_ := {call_s}")
                    return lhs_dst, "u32"
            rhs, rt = self._emit_expr(expr.value)
            if (
                isinstance(expr.target, CUnaryOp)
                and expr.target.op == "*"
                and isinstance(expr.target.operand, CIdent)
                and expr.target.operand.name in self.vars
                and self.vars[expr.target.operand.name].is_ref_scalar
            ):
                v = self.vars[expr.target.operand.name]
                val = self._coerce(rhs, rt, v.zc_type)
                if expr.op == "=":
                    self.pre.append(f"{v.zc_name} = {val}")
                else:
                    bop = expr.op[:-1]
                    if v.zc_type.startswith("u") and bop in ("+", "-", "*"):
                        bop = bop + "%"
                    self.pre.append(f"{v.zc_name} = {v.zc_name} {bop} {val}")
                return v.zc_name, v.zc_type
            if (
                isinstance(expr.target, CIndex)
                and isinstance(expr.target.base, CIdent)
                and expr.target.base.name in self.vars
                and self.vars[expr.target.base.name].native_array_len is not None
            ):
                v = self.vars[expr.target.base.name]
                iv, it = self._emit_expr(expr.target.index)
                idx_u64 = self._coerce(iv, it, "u64")
                val = self._coerce(rhs, rt, v.zc_type)
                if expr.op == "=":
                    if not _IDENT_RE.fullmatch(val) and _parse_zc_int_lit(val, v.zc_type) is None:
                        atmp = self.L.fresh("_asg")
                        self.pre.append(f"{atmp}: {v.zc_type} := {val}")
                        val = atmp
                    self.pre.append(f"{v.zc_name}[{idx_u64}] = {val}")
                    return val, v.zc_type
                if isinstance(expr.target.index, (CIdent, CIntLit)) and not (
                    isinstance(expr.target.index, CIdent)
                    and expr.target.index.name in _collect_local_mutated_vars(CExprStmt(expr.value))
                ):
                    idx_e = idx_u64
                else:
                    idx_e = self.L.fresh("_aix")
                    self.pre.append(f"{idx_e}: u64 := {idx_u64}")
                bop = expr.op[:-1]
                if v.zc_type == "bool":
                    cur_i = self._coerce(f"{v.zc_name}[{idx_e}]", "bool", "i32")
                    rhs_i = self._coerce(rhs, rt, "i32")
                    atmp = self.L.fresh("_asg")
                    self.pre.append(f"{atmp}: bool := (({cur_i} {bop} {rhs_i}) != 0i32)")
                    self.pre.append(f"{v.zc_name}[{idx_e}] = {atmp}")
                    return atmp, v.zc_type
                if (v.zc_type.startswith("u") or v.zc_type in ("i8", "i16")) and bop in ("+", "-", "*"):
                    bop = bop + "%"
                atmp = self.L.fresh("_asg")
                self.pre.append(f"{atmp}: {v.zc_type} := ({v.zc_name}[{idx_e}] {bop} {val})")
                self.pre.append(f"{v.zc_name}[{idx_e}] = {atmp}")
                return atmp, v.zc_type
            if isinstance(expr.target, CMember):
                bf = self._member_bitfield_info(expr.target)
                if bf is not None:
                    baddr, bfty, bit_off, bit_w = bf
                    if expr.op == "=":
                        rhs_t = self.L.fresh("_asg")
                        self.pre.append(f"{rhs_t}: {rt} := {rhs}")
                        self._emit_bitfield_store(baddr, bfty, bit_off, bit_w, rhs_t, rt, self.pre)
                        bfv, bft = self._emit_bitfield_load(baddr, bfty, bit_off, bit_w)
                        res_t = self.L.fresh("_asg")
                        self.pre.append(f"{res_t}: {bft} := {bfv}")
                        return res_t, bft
                    cur, ct = self._emit_bitfield_load(baddr, bfty, bit_off, bit_w)
                    bop = expr.op[:-1]
                    if ct == "bool":
                        new_e = f"(({self._coerce(cur, 'bool', 'i32')} {bop} {self._coerce(rhs, rt, 'i32')}) != 0i32)"
                    else:
                        new_e = f"({cur} {bop} {self._coerce(rhs, rt, ct)})"
                    rhs_t = self.L.fresh("_asg")
                    self.pre.append(f"{rhs_t}: {ct} := {new_e}")
                    self._emit_bitfield_store(baddr, bfty, bit_off, bit_w, rhs_t, ct, self.pre)
                    bfv, bft = self._emit_bitfield_load(baddr, bfty, bit_off, bit_w)
                    res_t = self.L.fresh("_asg")
                    self.pre.append(f"{res_t}: {bft} := {bfv}")
                    return res_t, bft
            if isinstance(expr.target, CIdent) and expr.target.name in self.vars and not self.vars[expr.target.name].in_mem:
                v = self.vars[expr.target.name]
                val = self._coerce(rhs, rt, v.zc_type)
                if expr.op == "=":
                    self.pre.append(f"{v.zc_name} = {val}")
                else:
                    bop = expr.op[:-1]
                    if v.c_type.is_pointer and bop in ("+", "-"):
                        step = max(1, self.L.layout.sizeof_type(v.c_type.pointee()))
                        kv_inc = self.L.layout.eval_const(expr.value) if (bop == "+" and step == 1 and self._aara_inc_var == expr.target.name) else None
                        if kv_inc is not None and 1 <= kv_inc <= 65536:
                            self.pre.append(f"{v.zc_name} = {v.zc_name} + {kv_inc}{v.zc_type}")
                        else:
                            rhs_u32 = self._coerce(rhs, rt, "u32")
                            self.pre.append(f"{v.zc_name} = {v.zc_name} {bop}% ({rhs_u32} *% {step}u32)")
                    elif v.zc_type == "bool":
                        cur_i = self._coerce(v.zc_name, "bool", "i32")
                        rhs_i = self._coerce(rhs, rt, "i32")
                        self.pre.append(f"{v.zc_name} = (({cur_i} {bop} {rhs_i}) != 0i32)")
                    else:
                        bop_w = f"{bop}%" if ((v.zc_type.startswith("u") or v.zc_type in ("i8", "i16")) and bop in ("+", "-", "*")) else bop
                        self.pre.append(f"{v.zc_name} = {v.zc_name} {bop_w} {val}")
                return v.zc_name, v.zc_type
            addr, lcty = self._emit_addr(expr.target)
            if expr.op == "=":
                dst_ty = self.L.layout.scalar_zc_type(lcty)
                val_c = self._coerce(rhs, rt, dst_ty)
                if not _IDENT_RE.fullmatch(val_c) and _parse_zc_int_lit(val_c, dst_ty) is None:
                    atmp = self.L.fresh("_asg")
                    self.pre.append(f"{atmp}: {dst_ty} := {val_c}")
                    val_c = atmp
                self._emit_store_scalar(addr, lcty, val_c, dst_ty, self.pre)
                return val_c, dst_ty
            if not _IDENT_RE.fullmatch(addr) and not addr.endswith("u32"):
                la_tmp = self.L.fresh("_la")
                self.pre.append(f"{la_tmp}: u32 := {addr}")
                addr = la_tmp
            cur, ct = self._emit_load_scalar(addr, lcty)
            bop = expr.op[:-1]
            if lcty.is_pointer and bop in ("+", "-"):
                step = max(1, self.L.layout.sizeof_type(lcty.pointee()))
                rhs_u32 = self._coerce(rhs, rt, "u32")
                delta = rhs_u32 if step == 1 else f"({rhs_u32} *% {step}u32)"
                new_e = f"({cur} {bop}% {delta})"
            elif ct == "bool":
                cur_i = self._coerce(cur, "bool", "i32")
                rhs_i = self._coerce(rhs, rt, "i32")
                new_e = f"(({cur_i} {bop} {rhs_i}) != 0i32)"
            else:
                bop_w = f"{bop}%" if ((ct.startswith("u") or ct in ("i8", "i16")) and bop in ("+", "-", "*")) else bop
                new_e = f"({cur} {bop_w} {self._coerce(rhs, rt, ct)})"
            atmp = self.L.fresh("_asg")
            self.pre.append(f"{atmp}: {ct} := {new_e}")
            self._emit_store_scalar(addr, lcty, atmp, ct, self.pre)
            return atmp, ct
        if isinstance(expr, CBinOp):
            if expr.op in ("==", "!=") and isinstance(expr.left, CIdent) and isinstance(expr.right, CIdent) and expr.left.name == expr.right.name:
                saved_pre_eq = self.pre
                self.pre = []
                lv, lt = self._emit_expr(expr.left)
                if lt not in ("f32", "f64"):
                    self.pre = saved_pre_eq
                    return ("true" if expr.op == "==" else "false"), "bool"
                self.pre = saved_pre_eq + self.pre
                return f"({lv} {expr.op} {lv})", "bool"
            if expr.op in ("&&", "||"):
                hoist = self._try_hoist_same_struct_loads(expr.left, expr.right)
                if hoist is not None:
                    node_map, hoist_pre = hoist
                    self.pre.extend(hoist_pre)
                    lv, lt = self._emit_expr(expr.left)
                    lb = self._coerce(lv, lt, "bool")
                    saved_hm = self._hoisted_member_vals
                    self._hoisted_member_vals = dict(saved_hm)
                    self._hoisted_member_vals.update(node_map)
                    saved_pre = self.pre
                    self.pre = []
                    try:
                        rv, rt = self._emit_expr(expr.right)
                        rb = self._coerce(rv, rt, "bool")
                        r_pre = self.pre
                    finally:
                        self._hoisted_member_vals = saved_hm
                        self.pre = saved_pre
                    if not r_pre:
                        return f"({lb} {expr.op} {rb})", "bool"
                    sc = self.L.fresh("_sc")
                    self.pre.append(f"{sc}: bool := {lb}")
                    cond_sc = sc if expr.op == "&&" else f"!{sc}"
                    self.pre.append(f"if {cond_sc} {{")
                    for pl in r_pre:
                        self.pre.append(f"    {pl}")
                    self.pre.append(f"    {sc} = {rb}")
                    self.pre.append("}")
                    return sc, "bool"
                lv, lt = self._emit_expr(expr.left)
                lb = self._coerce(lv, lt, "bool")
                saved_pre = self.pre
                self.pre = []
                rv, rt = self._emit_expr(expr.right)
                rb = self._coerce(rv, rt, "bool")
                r_pre = self.pre
                self.pre = saved_pre
                if not r_pre:
                    return f"({lb} {expr.op} {rb})", "bool"
                sc = self.L.fresh("_sc")
                self.pre.append(f"{sc}: bool := {lb}")
                cond_sc = sc if expr.op == "&&" else f"!{sc}"
                self.pre.append(f"if {cond_sc} {{")
                for pl in r_pre:
                    self.pre.append(f"    {pl}")
                self.pre.append(f"    {sc} = {rb}")
                self.pre.append("}")
                return sc, "bool"
            if expr.op == "|":
                wmatch = self._try_match_wire_u32_load(expr)
                if wmatch is not None:
                    wbase, is_be = wmatch
                    bv, bt = self._emit_expr(wbase)
                    ba = self._coerce(bv, bt, "u32")
                    if not is_be:
                        return f"mmu_ld_u32({ba})", "u32"
                    bw = self.L.fresh("_bw")
                    self.pre.append(f"{bw}: u32 := mmu_ld_u32({ba})")
                    return (
                        f"((({bw} >> 24u32) | (({bw} >> 8u32) & 0xFF00u32)) | ((({bw} << 8u32) & 0xFF0000u32) | ({bw} << 24u32)))",
                        "u32",
                    )
            lv, lt = self._emit_expr(expr.left)
            rv, rt = self._emit_expr(expr.right)
            if expr.op in ("+", "-"):
                lpt = self._infer_ctype(expr.left)
                rpt = self._infer_ctype(expr.right)
                l_is_ptr = lpt is not None and (lpt.is_pointer or lpt.array_dims)
                r_is_ptr = rpt is not None and (rpt.is_pointer or rpt.array_dims)
                if expr.op == "-" and l_is_ptr and r_is_ptr:
                    esz = max(1, self.L.layout.sizeof_type(replace(lpt, array_dims=()) if lpt.array_dims else lpt.pointee()))
                    diff_e = f"(i64(u32({self._coerce(lv, lt, 'u32')})) - i64(u32({self._coerce(rv, rt, 'u32')})))"
                    if esz == 1:
                        return diff_e, "i64"
                    if (esz & (esz - 1)) == 0:
                        return f"({diff_e} >> {esz.bit_length() - 1}i64)", "i64"
                    return f"({diff_e} / {esz}i64)", "i64"
                if l_is_ptr:
                    esz = max(1, self.L.layout.sizeof_type(replace(lpt, array_dims=()) if lpt.array_dims else lpt.pointee()))
                    op_s = "+%" if expr.op == "+" else "-%"
                    l_u = self._coerce(lv, lt, "u32")
                    r_const = self.L.layout.eval_const(expr.right)
                    if r_const == 0:
                        return l_u, "u32"
                    r_lit_p = _parse_zc_int_lit(rv, rt)
                    if r_lit_p is not None:
                        step_e = _fmt_zc_int((r_lit_p & 0xFFFFFFFF) * esz, "u32")
                    else:
                        r_u_s = self._coerce(rv, rt, "u32")
                        step_e = r_u_s if esz == 1 else f"({r_u_s} *% {esz}u32)"
                    return f"({l_u} {op_s} {step_e})", "u32"
                if r_is_ptr and expr.op == "+":
                    esz = max(1, self.L.layout.sizeof_type(replace(rpt, array_dims=()) if rpt.array_dims else rpt.pointee()))
                    r_u = self._coerce(rv, rt, "u32")
                    l_const = self.L.layout.eval_const(expr.left)
                    if l_const == 0:
                        return r_u, "u32"
                    l_lit_p = _parse_zc_int_lit(lv, lt)
                    if l_lit_p is not None:
                        step_e = _fmt_zc_int((l_lit_p & 0xFFFFFFFF) * esz, "u32")
                    else:
                        l_u_s = self._coerce(lv, lt, "u32")
                        step_e = l_u_s if esz == 1 else f"({l_u_s} *% {esz}u32)"
                    return f"({r_u} +% {step_e})", "u32"
            if lt in ("bool", "u8", "i8", "u16", "i16"):
                lv, lt = self._coerce(lv, lt, "i32"), "i32"
            if rt in ("bool", "u8", "i8", "u16", "i16"):
                rv, rt = self._coerce(rv, rt, "i32"), "i32"
            _RANK = {"i32": 1, "u32": 2, "i64": 3, "u64": 4, "f32": 5, "f64": 6}
            if expr.op in ("<<", ">>"):
                rc = self._coerce(rv, rt, lt)
                folded = _fold_zc_binop(expr.op, lv, rc, lt)
                return (folded if folded is not None else f"({lv} {expr.op} {rc})"), lt
            cty = lt if _RANK.get(lt, 0) >= _RANK.get(rt, 0) else rt
            if expr.op in ("==", "!=", "<", "<=", ">", ">="):
                lc = self._coerce(lv, lt, cty)
                rc = self._coerce(rv, rt, cty)
                if expr.op in ("==", "!=") and cty in _ZC_INT_INFO:
                    r_zero = _parse_zc_int_lit(rc, cty) == 0
                    l_zero = _parse_zc_int_lit(lc, cty) == 0
                    if r_zero:
                        unw = _strip_bool_ternary(lc, cty)
                        if unw is not None:
                            return (unw if expr.op == "!=" else f"!({unw})"), "bool"
                    if l_zero:
                        unw = _strip_bool_ternary(rc, cty)
                        if unw is not None:
                            return (unw if expr.op == "!=" else f"!({unw})"), "bool"
                if expr.op in ("==", "!=") and cty not in ("f32", "f64") and lc == rc and lc.isidentifier():
                    return ("true" if expr.op == "==" else "false"), "bool"
                return f"({lc} {expr.op} {rc})", "bool"
            if lt != rt:
                lc = self._coerce(lv, lt, cty)
                rc = self._coerce(rv, rt, cty)
                folded = _fold_zc_binop(expr.op, lc, rc, cty)
                return (folded if folded is not None else f"({lc} {expr.op} {rc})"), cty
            folded = _fold_zc_binop(expr.op, lv, rv, lt)
            return (folded if folded is not None else f"({lv} {expr.op} {rv})"), lt
        if isinstance(expr, CBuiltinTypesCompatible):
            return CType.prim("i32")
        if isinstance(expr, CBuiltinChooseExpr):
            c_val = self._eval_const_in_fn(expr.cond)
            if c_val is not None:
                return self._infer_ctype(expr.then_expr if c_val else expr.else_expr)
            tt = self._infer_ctype(expr.then_expr)
            et = self._infer_ctype(expr.else_expr)
            if tt is not None and (tt.ptr_depth > 0 or bool(tt.array_dims)):
                return tt
            if et is not None and (et.ptr_depth > 0 or bool(et.array_dims)):
                return et
            return _usual_arith(tt, et)
        if isinstance(expr, CTernary):
            cv, ct = self._emit_expr(expr.cond)
            cb = self._coerce(cv, ct, "bool")
            saved_pre = self.pre
            self.pre = []
            tv, tt = self._emit_expr(expr.then_expr)
            t_pre = self.pre
            self.pre = []
            ev, et = self._emit_expr(expr.else_expr)
            e_pre = self.pre
            self.pre = saved_pre
            if tt == "void" or et == "void":
                res_ty = "void"
            elif tt == et:
                res_ty = tt
            else:
                _sub_int = ("bool", "u8", "i8", "u16", "i16")
                pt = "i32" if tt in _sub_int else tt
                pe = "i32" if et in _sub_int else et
                _TRANK = {"i32": 1, "u32": 2, "i64": 3, "u64": 4, "f32": 5, "f64": 6}
                res_ty = pt if _TRANK.get(pt, 0) >= _TRANK.get(pe, 0) else pe
            if not t_pre and not e_pre and res_ty != "void":
                return f"(({cb}) ? ({self._coerce(tv, tt, res_ty)}) : ({self._coerce(ev, et, res_ty)}))", res_ty
            tmp = self.L.fresh("_tern")
            if res_ty != "void":
                self.pre.append(f"{tmp}: {res_ty} := {self._zero_val(res_ty)}")
            self.pre.append(f"if {cb} {{")
            for pl in t_pre:
                self.pre.append(f"    {pl}")
            if res_ty != "void":
                self.pre.append(f"    {tmp} = {self._coerce(tv, tt, res_ty)}")
            if e_pre or res_ty != "void":
                self.pre.append("} else {")
                for pl in e_pre:
                    self.pre.append(f"    {pl}")
                if res_ty != "void":
                    self.pre.append(f"    {tmp} = {self._coerce(ev, et, res_ty)}")
            self.pre.append("}")
            return (tmp, res_ty) if res_ty != "void" else ("0i32", "i32")
        if isinstance(expr, CComma) and expr.exprs:
            for sub in expr.exprs[:-1]:
                sv, _ = self._emit_expr(sub)
                if not self.pre or not any(sv in p for p in self.pre):
                    self.pre.append(f"_ := {sv}")
            return self._emit_expr(expr.exprs[-1])
        if isinstance(expr, CStmtExpr) and expr.block is not None:
            outer_pre = list(self.pre)
            se_lines: List[str] = []
            stmts = expr.block.stmts
            self._stmt_expr_depth += 1
            try:
                with self._var_scope():
                    for st in stmts[:-1]:
                        se_lines.extend(self._emit_stmt(st))
                    if stmts and isinstance(stmts[-1], CExprStmt):
                        self.pre = []
                        rv, rt = self._emit_expr(stmts[-1].expr)
                        tail_pre = list(self.pre)
                        if rt != "void":
                            res_tmp = self.L.fresh("_se")
                            tail_pre.append(f"{res_tmp}: {rt} := {rv}")
                            rv = res_tmp
                        self.pre = outer_pre + se_lines + tail_pre
                        return rv, rt
                    if stmts:
                        se_lines.extend(self._emit_stmt(stmts[-1]))
                    self.pre = outer_pre + se_lines
                    return "0i32", "i32"
            finally:
                self._stmt_expr_depth -= 1
        if isinstance(expr, CInitList):
            if expr.target_type is not None:
                ty = self._compound_literal_type(expr)
                is_agg = bool(ty.array_dims) or (ty.kind in ("struct", "union") and ty.ptr_depth == 0)
                if is_agg:
                    slot, _ = self._materialize_compound_literal(expr)
                    return slot, "u32"
                zt = self.L.layout.scalar_zc_type(ty)
                if expr.items:
                    v, vt = self._emit_expr(expr.items[0])
                    return self._coerce(v, vt, zt), zt
                return self._coerce("0i32", "i32", zt), zt
            if len(expr.items) == 1:
                return self._emit_expr(expr.items[0])
            return "0i32", "i32"
        if isinstance(expr, CCall):
            return self._emit_call(expr)
        raise CLiftError(f"unsupported expression `{type(expr).__name__}` in flat mode", filename=self.L.unit.filename)

    def _get_pure_struct_ctor(self, fn_name: str) -> Optional[Dict[int, Tuple[Any, ...]]]:
        if fn_name in self.L.pure_struct_ctors:
            return self.L.pure_struct_ctors[fn_name]
        fn = self.L.funcs.get(fn_name)
        res = _analyze_pure_struct_ctor(fn, self.L.layout) if fn is not None else None
        self.L.pure_struct_ctors[fn_name] = res
        return res

    def _invalidate_known_arrs_for_names(self, names: Set[str]) -> None:
        if not names or not self._known_arrs:
            return
        for nm in list(self._known_arrs.keys()):
            if nm in names:
                self._known_arrs.pop(nm, None)
                continue
            elem_ty, elem_sz, arr_len, fields = self._known_arrs[nm]
            stale = [k for k, v in fields.items() if v[0] == "sym" and v[3] in names]
            for k in stale:
                fields.pop(k, None)

    def _update_known_arrs_after_stmt(self, stmt: CStmt) -> None:
        if isinstance(stmt, CEmptyStmt):
            return
        if isinstance(stmt, CVarDecl):
            self._invalidate_known_arrs_for_names({stmt.name})
            ty = stmt.type
            if (
                not getattr(stmt, "is_static", False)
                and len(ty.array_dims) == 1
                and isinstance(ty.array_dims[0], int)
                and 1 <= ty.array_dims[0] <= 32
                and stmt.init is None
            ):
                elem_ty = replace(ty, array_dims=())
                if elem_ty.kind in ("struct", "union") and elem_ty.ptr_depth == 0:
                    elem_sz = max(1, self.L.layout.sizeof_type(elem_ty))
                    self._known_arrs[stmt.name] = (elem_ty, elem_sz, ty.array_dims[0], {})
            return
        if isinstance(stmt, CExprStmt):
            inner = stmt.expr
            if isinstance(inner, CAssign) and inner.op == "=":
                lhs = inner.target
                rhs = inner.value
                if isinstance(lhs, CIndex) and isinstance(lhs.base, CIdent) and lhs.base.name in self._known_arrs:
                    arr_nm = lhs.base.name
                    elem_ty, elem_sz, arr_len, fields = self._known_arrs[arr_nm]
                    idx = self.L.layout.eval_const(lhs.index)
                    if idx is None or not (0 <= idx < arr_len):
                        self._known_arrs.pop(arr_nm, None)
                        return
                    for k in [k for k in fields if k[0] == idx]:
                        fields.pop(k, None)
                    if isinstance(rhs, CCall) and isinstance(rhs.callee, CIdent) and rhs.callee.name in self.L.funcs:
                        summary = self._get_pure_struct_ctor(rhs.callee.name)
                        if summary is not None and len(rhs.args) == len(self.L.funcs[rhs.callee.name].params):
                            for off, spec in summary.items():
                                if spec[0] == "const":
                                    fields[(idx, off)] = ("const", spec[1], spec[2])
                                elif spec[0] == "param":
                                    a = rhs.args[spec[1]]
                                    cv = self.L.layout.eval_const(a)
                                    if cv is not None:
                                        fields[(idx, off)] = ("const", cv, spec[2])
                                    elif (
                                        isinstance(a, CIdent)
                                        and a.name in self.vars
                                        and not self.vars[a.name].in_mem
                                        and self.vars[a.name].native_array_len is None
                                    ):
                                        fields[(idx, off)] = ("sym", self.vars[a.name].zc_name, spec[2], a.name)
                            return
                    if isinstance(rhs, CIndex) and isinstance(rhs.base, CIdent) and rhs.base.name in self._known_arrs:
                        src_nm = rhs.base.name
                        s_ty, _s_sz, s_len, s_fields = self._known_arrs[src_nm]
                        s_idx = self.L.layout.eval_const(rhs.index)
                        if s_idx is not None and 0 <= s_idx < s_len and s_ty.kind == elem_ty.kind and s_ty.name == elem_ty.name:
                            for (ei, off), val in list(s_fields.items()):
                                if ei == s_idx:
                                    fields[(idx, off)] = val
                            return
                    return
                # Direct member store: arr[idx].f(.g)* = val
                cur = lhs
                chain: List[str] = []
                while isinstance(cur, CMember) and not cur.is_arrow:
                    chain.append(cur.field)
                    cur = cur.base
                if chain and isinstance(cur, CIndex) and isinstance(cur.base, CIdent) and cur.base.name in self._known_arrs:
                    arr_nm = cur.base.name
                    elem_ty, _elem_sz, arr_len, fields = self._known_arrs[arr_nm]
                    idx = self.L.layout.eval_const(cur.index)
                    if idx is None or not (0 <= idx < arr_len):
                        self._known_arrs.pop(arr_nm, None)
                        return
                    chain.reverse()
                    off = 0
                    cty = elem_ty
                    for fnm in chain:
                        bf = self.L.layout.bitfield_info(cty, fnm)
                        if bf is None or bf[2] is not None:
                            self._known_arrs.pop(arr_nm, None)
                            return
                        off += bf[0]
                        cty = bf[1]
                    fields.pop((idx, off), None)
                    if cty.ptr_depth == 0 and not cty.array_dims and cty.kind not in ("struct", "union"):
                        cv = self.L.layout.eval_const(rhs)
                        if cv is not None:
                            fields[(idx, off)] = ("const", cv, cty)
                        elif (
                            isinstance(rhs, CIdent)
                            and rhs.name in self.vars
                            and not self.vars[rhs.name].in_mem
                            and self.vars[rhs.name].native_array_len is None
                        ):
                            fields[(idx, off)] = ("sym", self.vars[rhs.name].zc_name, cty, rhs.name)
                    return
            # Conservative invalidation for any other expression statement
            muts = _collect_stmt_mutations(stmt)
            self._invalidate_known_arrs_for_names(muts)
            return
        if isinstance(stmt, (CIf, CFor, CWhile, CDoWhile, CSwitch, CLabel, CGoto, CGotoExpr)):
            muts = _collect_stmt_mutations(stmt)
            self._invalidate_known_arrs_for_names(muts)
            return

    @staticmethod
    def _pe_int_fits(val: int, zc_ty: str) -> bool:
        if zc_ty == "i8":
            return -(1 << 7) <= val < (1 << 7)
        if zc_ty == "i16":
            return -(1 << 15) <= val < (1 << 15)
        if zc_ty == "i32":
            return -(1 << 31) <= val < (1 << 31)
        if zc_ty == "i64":
            return -(1 << 63) <= val < (1 << 63)
        if zc_ty == "u8":
            return 0 <= val < (1 << 8)
        if zc_ty == "u16":
            return 0 <= val < (1 << 16)
        if zc_ty == "u32":
            return 0 <= val < (1 << 32)
        if zc_ty == "u64":
            return 0 <= val < (1 << 64)
        return False

    def _pe_lit(self, val: int, zc_ty: str) -> str:
        if zc_ty == "bool":
            return "true" if val != 0 else "false"
        if not self._pe_int_fits(val, zc_ty):
            raise _PEAbort()
        if zc_ty in ("i8", "i16", "i32", "i64"):
            if val < 0:
                return f"({val}{zc_ty})"
            return f"{val}{zc_ty}"
        if zc_ty in ("u8", "u16", "u32", "u64"):
            return f"{val}{zc_ty}"
        raise _PEAbort()

    def _try_partial_eval_call(self, expr: CCall, cname: str) -> Optional[Tuple[str, str]]:
        callee = self.L.funcs.get(cname)
        if callee is None or callee.body is None or len(expr.args) != len(callee.params):
            return None
        if callee.ret_type.kind in ("struct", "union") and callee.ret_type.ptr_depth == 0 and not callee.ret_type.array_dims:
            return None
        ro_arr_idxs: List[int] = []
        arr_names: Set[str] = set()
        for ai, a in enumerate(expr.args):
            if isinstance(a, CIdent) and a.name in self._known_arrs:
                if _param_is_readonly_ptr(cname, ai, self.L.funcs, self.L._ro_param_cache):
                    ro_arr_idxs.append(ai)
                    arr_names.add(a.name)
        if not ro_arr_idxs:
            return None
        # Ensure no arg appears twice as an arr or aliases an arr via &var
        init_args: List[Tuple[Any, ...]] = []
        for ai, a in enumerate(expr.args):
            if ai in ro_arr_idxs:
                assert isinstance(a, CIdent)
                elem_ty = self._known_arrs[a.name][0]
                init_args.append(("arr", a.name, 0, elem_ty))
                continue
            if isinstance(a, CIdent) and a.name == "NULL":
                init_args.append(("null",))
                continue
            if isinstance(a, CCast) and a.target_type.ptr_depth > 0 and self.L.layout.eval_const(a.expr) == 0:
                init_args.append(("null",))
                continue
            if isinstance(a, CUnaryOp) and a.op == "&" and isinstance(a.operand, CIdent):
                vn = a.operand.name
                if vn in arr_names or vn not in self.vars or not self.vars[vn].in_mem:
                    return None
                slot = self.vars[vn]
                init_args.append(("mem_ptr", slot.zc_name, slot.c_type, True))
                continue
            cv = self.L.layout.eval_const(a)
            if cv is not None:
                init_args.append(("const", cv))
                continue
            if isinstance(a, CIdent) and a.name in self.vars and not self.vars[a.name].in_mem and self.vars[a.name].native_array_len is None:
                slot = self.vars[a.name]
                init_args.append(("sym", slot.zc_name, slot.zc_type))
                continue
            return None

        pe_stmts: List[str] = []
        step_budget = [2048]
        call_budget = [32]
        try:
            res_val = self._pe_exec_fn(callee, init_args, pe_stmts, step_budget, call_budget, 0)
        except _PEAbort:
            return None

        ret_zc = self.L.layout.scalar_zc_type(callee.ret_type)
        if ret_zc == "void":
            self.pre.extend(pe_stmts)
            return "0i32", "i32"
        if res_val is None:
            return None
        if res_val[0] == "const":
            out_s = self._pe_lit(res_val[1], ret_zc)
        elif res_val[0] == "sym":
            out_s = self._coerce(res_val[1], res_val[2], ret_zc)
        else:
            return None
        self.pre.extend(pe_stmts)
        return out_s, ret_zc

    def _pe_exec_fn(
        self,
        fn: CFuncDecl,
        arg_vals: List[Tuple[Any, ...]],
        pe_stmts: List[str],
        step_budget: List[int],
        call_budget: List[int],
        depth: int,
    ) -> Optional[Tuple[Any, ...]]:
        if fn.body is None or depth > 16 or call_budget[0] <= 0:
            raise _PEAbort()
        call_budget[0] -= 1
        env: Dict[str, Tuple[Any, ...]] = {}
        env_types: Dict[str, CType] = {}
        for p, v in zip(fn.params, arg_vals):
            env[p.name] = v
            env_types[p.name] = p.type

        def _common_signed_ty(t1: str, t2: str) -> str:
            if t1 == "i64" or t2 == "i64":
                return "i64"
            if t1 == "i32" and t2 == "i32":
                return "i32"
            raise _PEAbort()

        def _to_zc(val: Tuple[Any, ...], dst_ty: str) -> str:
            if val[0] == "const":
                return self._pe_lit(val[1], dst_ty)
            if val[0] == "sym":
                return self._coerce(val[1], val[2], dst_ty)
            raise _PEAbort()

        def _is_nonnull_ptr(val: Tuple[Any, ...]) -> bool:
            if val[0] in ("arr", "local_ref"):
                return True
            if val[0] == "mem_ptr":
                return bool(val[3])
            return False

        def _is_null_val(val: Tuple[Any, ...]) -> bool:
            return val[0] == "null" or (val[0] == "const" and val[1] == 0)

        def _load_mem(addr_zc: str, cty: CType) -> Tuple[Any, ...]:
            lv, lt = self._emit_load_scalar(addr_zc, cty)
            tmp = self.L.fresh("_pe")
            pe_stmts.append(f"{tmp}: {lt} := {lv}")
            return ("sym", tmp, lt)

        def _resolve_mem_member(e: CMember) -> Tuple[str, CType]:
            base_v = _eval_expr(e.base)
            if base_v[0] != "mem_ptr":
                raise _PEAbort()
            addr_zc, cur_ty, _nn = base_v[1], base_v[2], base_v[3]
            if cur_ty.ptr_depth > 0 and e.is_arrow:
                cur_ty = replace(cur_ty, ptr_depth=cur_ty.ptr_depth - 1)
            bf = self.L.layout.bitfield_info(cur_ty, e.field)
            if bf is None or bf[2] is not None:
                raise _PEAbort()
            foff, fty = bf[0], bf[1]
            faddr = addr_zc if foff == 0 else f"({addr_zc} +% {foff}u32)"
            return faddr, fty

        def _write_lvalue(target: CExpr, new_val: Tuple[Any, ...]) -> None:
            if isinstance(target, CIdent):
                if target.name not in env:
                    raise _PEAbort()
                env[target.name] = new_val
                return
            if isinstance(target, CUnaryOp) and target.op == "*":
                pv = _eval_expr(target.operand)
                if pv[0] == "local_ref":
                    pv[1][pv[2]] = new_val
                    return
                if pv[0] == "mem_ptr":
                    addr_zc, cty = pv[1], pv[2]
                    if cty.ptr_depth > 0:
                        raise _PEAbort()
                    dst_ty = self.L.layout.scalar_zc_type(cty)
                    val_zc = _to_zc(new_val, dst_ty)
                    self._emit_store_scalar(addr_zc, cty, val_zc, dst_ty, pe_stmts)
                    return
                raise _PEAbort()
            if isinstance(target, CMember):
                faddr, fty = _resolve_mem_member(target)
                dst_ty = self.L.layout.scalar_zc_type(fty)
                val_zc = _to_zc(new_val, dst_ty)
                self._emit_store_scalar(faddr, fty, val_zc, dst_ty, pe_stmts)
                return
            raise _PEAbort()

        def _read_lvalue_and_ty(target: CExpr) -> Tuple[Tuple[Any, ...], str]:
            if isinstance(target, CIdent):
                if target.name not in env:
                    raise _PEAbort()
                v = env[target.name]
                ty = self.L.layout.scalar_zc_type(env_types[target.name])
                return v, ty
            if isinstance(target, CUnaryOp) and target.op == "*":
                pv = _eval_expr(target.operand)
                if pv[0] == "local_ref":
                    ty = self.L.layout.scalar_zc_type(pv[3])
                    return pv[1][pv[2]], ty
                if pv[0] == "mem_ptr":
                    return _load_mem(pv[1], pv[2]), self.L.layout.scalar_zc_type(pv[2])
                raise _PEAbort()
            if isinstance(target, CMember):
                faddr, fty = _resolve_mem_member(target)
                return _load_mem(faddr, fty), self.L.layout.scalar_zc_type(fty)
            raise _PEAbort()

        def _eval_bin_arith(op: str, lv: Tuple[Any, ...], rv: Tuple[Any, ...], ty_hint: Optional[str] = None) -> Tuple[Any, ...]:
            if lv[0] == "const" and rv[0] == "const":
                a, b = lv[1], rv[1]
                if op == "+":
                    r = a + b
                elif op == "-":
                    r = a - b
                elif op == "*":
                    r = a * b
                else:
                    raise _PEAbort()
                check_ty = ty_hint if ty_hint is not None else "i64"
                if not self._pe_int_fits(r, check_ty):
                    raise _PEAbort()
                return ("const", r)
            lt = lv[2] if lv[0] == "sym" else (ty_hint if ty_hint is not None else "i32")
            rt = rv[2] if rv[0] == "sym" else (ty_hint if ty_hint is not None else "i32")
            cty = _common_signed_ty(lt, rt)
            ls = _to_zc(lv, cty)
            rs = _to_zc(rv, cty)
            tmp = self.L.fresh("_pe")
            pe_stmts.append(f"{tmp}: {cty} := ({ls} {op} {rs})")
            return ("sym", tmp, cty)

        def _eval_expr(e: CExpr) -> Tuple[Any, ...]:
            step_budget[0] -= 1
            if step_budget[0] <= 0:
                raise _PEAbort()
            if isinstance(e, CIntLit):
                return ("const", int(e.value))
            if isinstance(e, CCharLit):
                return ("const", ord(e.value) if isinstance(e.value, str) else int(e.value))
            if isinstance(e, CIdent):
                if e.name == "NULL":
                    return ("null",)
                if e.name in env:
                    return env[e.name]
                cv = self.L.layout.eval_const(e)
                if cv is not None:
                    return ("const", cv)
                raise _PEAbort()
            if isinstance(e, CCast):
                if e.target_type.ptr_depth > 0 and self.L.layout.eval_const(e.expr) == 0:
                    return ("null",)
                iv = _eval_expr(e.expr)
                dst_ty = self.L.layout.scalar_zc_type(e.target_type)
                if iv[0] == "const":
                    if not self._pe_int_fits(iv[1], dst_ty):
                        raise _PEAbort()
                    return iv
                if iv[0] == "sym":
                    return ("sym", self._coerce(iv[1], iv[2], dst_ty), dst_ty)
                raise _PEAbort()
            if isinstance(e, CUnaryOp):
                if e.op == "&":
                    op = e.operand
                    if isinstance(op, CIdent) and op.name in env and op.name in env_types:
                        return ("local_ref", env, op.name, env_types[op.name])
                    if isinstance(op, CIndex):
                        bv = _eval_expr(op.base)
                        iv = _eval_expr(op.index)
                        if bv[0] == "arr" and iv[0] == "const" and iv[1] >= 0:
                            arr_nm, off, cur_ty = bv[1], bv[2], bv[3]
                            elem_sz = self._known_arrs[arr_nm][1]
                            return ("arr", arr_nm, off + iv[1] * elem_sz, cur_ty)
                    raise _PEAbort()
                if e.op == "*":
                    pv = _eval_expr(e.operand)
                    if pv[0] == "local_ref":
                        return pv[1][pv[2]]
                    if pv[0] == "mem_ptr":
                        return _load_mem(pv[1], pv[2])
                    raise _PEAbort()
                if e.op == "-":
                    ov = _eval_expr(e.operand)
                    if ov[0] == "const":
                        nv = -ov[1]
                        if not self._pe_int_fits(nv, "i32") and not self._pe_int_fits(nv, "i64"):
                            raise _PEAbort()
                        return ("const", nv)
                    if ov[0] == "sym":
                        tmp = self.L.fresh("_pe")
                        pe_stmts.append(f"{tmp}: {ov[2]} := (-{ov[1]})")
                        return ("sym", tmp, ov[2])
                    raise _PEAbort()
                if e.op == "!":
                    ov = _eval_expr(e.operand)
                    if ov[0] == "const":
                        return ("const", 1 if ov[1] == 0 else 0)
                    if _is_nonnull_ptr(ov):
                        return ("const", 0)
                    if ov[0] == "null":
                        return ("const", 1)
                    raise _PEAbort()
                if e.op in ("++", "--"):
                    cur_v, cty = _read_lvalue_and_ty(e.operand)
                    delta = ("const", 1)
                    new_v = _eval_bin_arith("+" if e.op == "++" else "-", cur_v, delta, ty_hint=cty)
                    _write_lvalue(e.operand, new_v)
                    return cur_v if e.is_postfix else new_v
                raise _PEAbort()
            if isinstance(e, CIndex):
                bv = _eval_expr(e.base)
                iv = _eval_expr(e.index)
                if bv[0] == "arr" and iv[0] == "const" and iv[1] >= 0:
                    arr_nm, off, cur_ty = bv[1], bv[2], bv[3]
                    elem_sz = self._known_arrs[arr_nm][1]
                    return ("arr", arr_nm, off + iv[1] * elem_sz, cur_ty)
                raise _PEAbort()
            if isinstance(e, CMember):
                bv = _eval_expr(e.base)
                if bv[0] == "arr":
                    arr_nm, off, cur_ty = bv[1], bv[2], bv[3]
                    bf = self.L.layout.bitfield_info(cur_ty, e.field)
                    if bf is None or bf[2] is not None:
                        raise _PEAbort()
                    new_off = off + bf[0]
                    fty = bf[1]
                    if fty.kind in ("struct", "union") and fty.ptr_depth == 0 and not fty.array_dims:
                        return ("arr", arr_nm, new_off, fty)
                    _e_ty, elem_sz, arr_len, fields = self._known_arrs[arr_nm]
                    eidx, sub_off = divmod(new_off, elem_sz)
                    if not (0 <= eidx < arr_len):
                        raise _PEAbort()
                    entry = fields.get((eidx, sub_off))
                    if entry is None:
                        raise _PEAbort()
                    if entry[0] == "const":
                        return ("const", entry[1])
                    return ("sym", entry[1], self.L.layout.scalar_zc_type(fty))
                if bv[0] == "mem_ptr":
                    faddr, fty = _resolve_mem_member(e)
                    if fty.kind in ("struct", "union") and fty.ptr_depth == 0 and not fty.array_dims:
                        return ("mem_ptr", faddr, fty, True)
                    return _load_mem(faddr, fty)
                raise _PEAbort()
            if isinstance(e, CBinOp):
                if e.op == "&&":
                    lv = _eval_expr(e.left)
                    if lv[0] == "const":
                        if lv[1] == 0:
                            return ("const", 0)
                        rv = _eval_expr(e.right)
                        if rv[0] == "const":
                            return ("const", 1 if rv[1] != 0 else 0)
                    raise _PEAbort()
                if e.op == "||":
                    lv = _eval_expr(e.left)
                    if lv[0] == "const":
                        if lv[1] != 0:
                            return ("const", 1)
                        rv = _eval_expr(e.right)
                        if rv[0] == "const":
                            return ("const", 1 if rv[1] != 0 else 0)
                    raise _PEAbort()
                lv = _eval_expr(e.left)
                rv = _eval_expr(e.right)
                if e.op in ("==", "!="):
                    if _is_nonnull_ptr(lv) and _is_null_val(rv):
                        return ("const", 0 if e.op == "==" else 1)
                    if _is_null_val(lv) and _is_nonnull_ptr(rv):
                        return ("const", 0 if e.op == "==" else 1)
                    if _is_null_val(lv) and _is_null_val(rv):
                        return ("const", 1 if e.op == "==" else 0)
                if lv[0] == "const" and rv[0] == "const":
                    a, b = lv[1], rv[1]
                    if e.op == "==":
                        return ("const", 1 if a == b else 0)
                    if e.op == "!=":
                        return ("const", 1 if a != b else 0)
                    if e.op == "<":
                        return ("const", 1 if a < b else 0)
                    if e.op == "<=":
                        return ("const", 1 if a <= b else 0)
                    if e.op == ">":
                        return ("const", 1 if a > b else 0)
                    if e.op == ">=":
                        return ("const", 1 if a >= b else 0)
                    if e.op in ("+", "-", "*"):
                        return _eval_bin_arith(e.op, lv, rv)
                    raise _PEAbort()
                if e.op in ("+", "-", "*"):
                    return _eval_bin_arith(e.op, lv, rv)
                raise _PEAbort()
            if isinstance(e, CAssign):
                if e.op == "=":
                    rv = _eval_expr(e.value)
                    _write_lvalue(e.target, rv)
                    return rv
                if e.op in ("+=", "-="):
                    cur_v, cty = _read_lvalue_and_ty(e.target)
                    rv = _eval_expr(e.value)
                    nv = _eval_bin_arith("+" if e.op == "+=" else "-", cur_v, rv, ty_hint=cty)
                    _write_lvalue(e.target, nv)
                    return nv
                raise _PEAbort()
            if isinstance(e, CCall) and isinstance(e.callee, CIdent):
                sub_fn = self.L.funcs.get(e.callee.name)
                if sub_fn is None or e.callee.name in self.L.fn_to_scc or len(e.args) != len(sub_fn.params):
                    raise _PEAbort()
                sub_args = [_eval_expr(a) for a in e.args]
                res = self._pe_exec_fn(sub_fn, sub_args, pe_stmts, step_budget, call_budget, depth + 1)
                return res if res is not None else ("const", 0)
            raise _PEAbort()

        def _exec_stmt(st: CStmt) -> Optional[Tuple[str, Any]]:
            step_budget[0] -= 1
            if step_budget[0] <= 0:
                raise _PEAbort()
            if isinstance(st, CEmptyStmt):
                return None
            if isinstance(st, CBreak):
                return ("_BREAK", None)
            if isinstance(st, CGoto):
                return ("_GOTO", st.label)
            if isinstance(st, CLabel):
                return _exec_stmt(st.stmt)
            if isinstance(st, CBlock):
                for s in st.stmts:
                    sig = _exec_stmt(s)
                    if sig is not None:
                        return sig
                return None
            if isinstance(st, CVarDecl):
                if getattr(st, "is_static", False):
                    raise _PEAbort()
                env_types[st.name] = st.type
                if st.init is not None:
                    env[st.name] = _eval_expr(st.init)
                else:
                    env[st.name] = ("const", 0)
                return None
            if isinstance(st, CExprStmt):
                _eval_expr(st.expr)
                return None
            if isinstance(st, CReturn):
                if st.value is None:
                    return ("_RET", None)
                return ("_RET", _eval_expr(st.value))
            if isinstance(st, CIf):
                cv = _eval_expr(st.cond)
                if cv[0] != "const":
                    raise _PEAbort()
                if cv[1] != 0:
                    return _exec_stmt(st.then_branch)
                if st.else_branch is not None:
                    return _exec_stmt(st.else_branch)
                return None
            if isinstance(st, CSwitch):
                sv = _eval_expr(st.expr)
                if sv[0] != "const":
                    raise _PEAbort()
                match_idx: Optional[int] = None
                def_idx: Optional[int] = None
                for ci, c in enumerate(st.cases):
                    if c.value is None or c.is_default:
                        def_idx = ci
                    else:
                        cv = self.L.layout.eval_const(c.value)
                        if cv is not None and cv == sv[1]:
                            match_idx = ci
                            break
                start_idx = match_idx if match_idx is not None else def_idx
                if start_idx is None:
                    return None
                for ci in range(start_idx, len(st.cases)):
                    case_obj = st.cases[ci]
                    for cs in case_obj.stmts:
                        sig = _exec_stmt(cs)
                        if sig is not None:
                            if sig[0] == "_BREAK":
                                return None
                            return sig
                    if not case_obj.falls_through:
                        return None
                return None
            raise _PEAbort()

        top_stmts = list(fn.body.stmts)
        idx = 0
        while idx < len(top_stmts):
            sig = _exec_stmt(top_stmts[idx])
            if sig is None:
                idx += 1
                continue
            if sig[0] == "_RET":
                return sig[1]
            if sig[0] == "_GOTO":
                lbl = sig[1]
                found: Optional[int] = None
                for j in range(idx + 1, len(top_stmts)):
                    if isinstance(top_stmts[j], CLabel) and top_stmts[j].name == lbl:
                        found = j
                        break
                if found is None:
                    raise _PEAbort()
                idx = found
                continue
            raise _PEAbort()
        return None

    def _marshal_varargs(self, extras: Sequence[CExpr]) -> Tuple[Optional[str], str]:
        if not extras:
            return None, "0u32"
        eval_ex = [self._emit_expr(ex) for ex in extras]
        va_sp = self.L.fresh("_vasp")
        va_ptr = self.L.fresh("_va")
        self.pre.append(f"{va_sp}: u32 := _m.sp")
        self.pre.append(f"{va_ptr}: u32 := _zc_flat_alloca({self.m_arg}, {len(extras) * 8}u32, 8u32)")
        for ei, (ev, et) in enumerate(eval_ex):
            if et in ("f32", "f64"):
                u64_val = f"f64_to_bits(f64({ev}))"
            elif et in ("i8", "i16", "i32", "i64"):
                u64_val = f"u64(i64({ev}))"
            elif et == "bool":
                u64_val = f"({ev} ? 1u64 : 0u64)"
            else:
                u64_val = f"u64({ev})"
            off_e = f"{va_ptr} +% {ei * 8}u32" if ei > 0 else va_ptr
            self.pre.append(f"mmu_st_u64({off_e}, {u64_val})")
        return va_sp, va_ptr

    def _emit_call(self, expr: CCall, sret_dest: Optional[str] = None) -> Tuple[str, str]:
        if isinstance(expr.callee, CIdent):
            cname = expr.callee.name
            wkind = self.L.inline_mmu_wire_helpers.get(cname) if cname not in self.vars else None
            if wkind is not None and expr.args:
                arg0 = expr.args[0]
                is_native = isinstance(arg0, CIdent) and arg0.name in self.vars and self.vars[arg0.name].native_array_len is not None
                if not is_native and self._is_u8_ptr_ctype(self._infer_ctype(arg0)):
                    if wkind == ("ld_u32",) and len(expr.args) == 1:
                        av, at = self._emit_expr(arg0)
                        return f"mmu_ld_u32({self._coerce(av, at, 'u32')})", "u32"
                    if wkind == ("st_u32",) and len(expr.args) == 2:
                        pv, pt = self._emit_expr(arg0)
                        vv, vt = self._emit_expr(expr.args[1])
                        self.pre.append(f"mmu_st_u32({self._coerce(pv, pt, 'u32')}, {self._coerce(vv, vt, 'u32')})")
                        return "0i32", "i32"
            _MATH_LITS = {
                "__builtin_nanf": ("(0.0f32 / 0.0f32)", "f32"),
                "__builtin_nan": ("(0.0 / 0.0)", "f64"),
                "__builtin_inff": ("(1.0f32 / 0.0f32)", "f32"),
                "__builtin_inf": ("(1.0 / 0.0)", "f64"),
                "__builtin_huge_valf": ("(1.0f32 / 0.0f32)", "f32"),
                "__builtin_huge_val": ("(1.0 / 0.0)", "f64"),
            }
            if cname in _MATH_LITS:
                return _MATH_LITS[cname]
            if cname in (
                "__builtin_isnan", "isnan",
                "__isnan", "__isnanf", "__isnand", "__isnanl",
                "__inline_isnanf", "__inline_isnand", "__inline_isnanl",
            ) and len(expr.args) == 1:
                av, _ = self._emit_expr(expr.args[0])
                return f"(if ({av}) != ({av}) {{ 1i32 }} else {{ 0i32 }})", "i32"
            if cname in (
                "__builtin_isinf", "__builtin_isinf_sign", "isinf",
                "__isinf", "__isinff", "__isinfd", "__isinfl",
                "__inline_isinff", "__inline_isinfd", "__inline_isinfl",
            ) and len(expr.args) == 1:
                av, _ = self._emit_expr(expr.args[0])
                t = self.L.fresh("_inf")
                self.pre.append(f"{t}: f64 := f64({av})")
                return f"(if ({t} != {t}) || (({t} - {t}) == 0.0) {{ 0i32 }} else {{ if {t} < 0.0 {{ -1i32 }} else {{ 1i32 }} }})", "i32"
            if cname in (
                "__builtin_isfinite", "isfinite",
                "__isfinite", "__isfinitef", "__isfinited", "__isfinitel",
                "__inline_isfinitef", "__inline_isfinited", "__inline_isfinitel",
            ) and len(expr.args) == 1:
                av, _ = self._emit_expr(expr.args[0])
                t = self.L.fresh("_fin")
                self.pre.append(f"{t}: f64 := f64({av})")
                return f"(if (({t} - {t}) == 0.0) {{ 1i32 }} else {{ 0i32 }})", "i32"
            if cname in (
                "__builtin_signbit", "signbit",
                "__signbit", "__signbitf", "__signbitd", "__signbitl",
                "__inline_signbitf", "__inline_signbitd", "__inline_signbitl",
            ) and len(expr.args) == 1:
                av, _ = self._emit_expr(expr.args[0])
                return f"i32(f64_to_bits(f64({av})) >> 63u64)", "i32"
            if cname in ("floor", "floorf") and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                r = f"_zc_flat_floor({self._coerce(av, at, 'f64')})"
                return (f"f32({r})", "f32") if cname == "floorf" else (r, "f64")
            if cname in ("ceil", "ceilf", "trunc", "truncf", "sqrt", "sqrtf", "exp", "expf", "log", "logf", "sin", "sinf", "cos", "cosf", "atan", "atanf", "acos", "acosf", "asin", "asinf") and len(expr.args) == 1:
                base_m = cname[:-1] if cname.endswith("f") else cname
                av, at = self._emit_expr(expr.args[0])
                r = f"_zc_flat_{base_m}({self._coerce(av, at, 'f64')})"
                return (f"f32({r})", "f32") if cname.endswith("f") else (r, "f64")
            if cname in ("pow", "powf", "fmod", "fmodf") and len(expr.args) == 2:
                base_m = cname[:-1] if cname.endswith("f") else cname
                av, at = self._emit_expr(expr.args[0])
                bv, bt = self._emit_expr(expr.args[1])
                r = f"_zc_flat_{base_m}({self._coerce(av, at, 'f64')}, {self._coerce(bv, bt, 'f64')})"
                return (f"f32({r})", "f32") if cname.endswith("f") else (r, "f64")
            if cname in ("ldexp", "ldexpf") and len(expr.args) == 2:
                av, at = self._emit_expr(expr.args[0])
                bv, bt = self._emit_expr(expr.args[1])
                r = f"_zc_flat_ldexp({self._coerce(av, at, 'f64')}, {self._coerce(bv, bt, 'i32')})"
                return (f"f32({r})", "f32") if cname.endswith("f") else (r, "f64")
            if cname in ("fmin", "fminf", "fmax", "fmaxf") and len(expr.args) == 2:
                fty = "f32" if cname.endswith("f") else "f64"
                av, at = self._emit_expr(expr.args[0])
                bv, bt = self._emit_expr(expr.args[1])
                ta = self.L.fresh("_fm1")
                tb = self.L.fresh("_fm2")
                self.pre.append(f"{ta}: {fty} := {self._coerce(av, at, fty)}")
                self.pre.append(f"{tb}: {fty} := {self._coerce(bv, bt, fty)}")
                op = "<" if cname.startswith("fmin") else ">"
                return f"(if {ta} {op} {tb} {{ {ta} }} else {{ {tb} }})", fty
            if cname == "strtod" and len(expr.args) == 2:
                sv, st = self._emit_expr(expr.args[0])
                ev, et = self._emit_expr(expr.args[1])
                return f"_zc_flat_strtod({self.m_arg}, {self._coerce(sv, st, 'u32')}, {self._coerce(ev, et, 'u32')})", "f64"
            if cname in ("strtol", "strtoul", "strtoll", "strtoull") and len(expr.args) == 3:
                sv, st = self._emit_expr(expr.args[0])
                ev, et = self._emit_expr(expr.args[1])
                bv, bt = self._emit_expr(expr.args[2])
                res = f"_zc_flat_strtol({self.m_arg}, {self._coerce(sv, st, 'u32')}, {self._coerce(ev, et, 'u32')}, {self._coerce(bv, bt, 'i32')})"
                if "u" in cname:
                    return f"u64({res})", "u64"
                return res, "i64"
            if cname in ("atoi", "atol", "atoll") and len(expr.args) == 1:
                sv, st = self._emit_expr(expr.args[0])
                res = f"_zc_flat_strtol({self.m_arg}, {self._coerce(sv, st, 'u32')}, 0u32, 10i32)"
                return (f"i32({res})", "i32") if cname == "atoi" else (res, "i64")
            if cname == "sprintf" and len(expr.args) >= 2 and isinstance(expr.args[1], CStrLit):
                return self._emit_sprintf(expr.args[0], None, expr.args[1].value, expr.args[2:])
            if cname == "snprintf" and len(expr.args) >= 3 and isinstance(expr.args[2], CStrLit):
                return self._emit_sprintf(expr.args[0], expr.args[1], expr.args[2].value, expr.args[3:])
            if cname == "__builtin_expect" and expr.args:
                return self._emit_expr(expr.args[0])
            if cname == "__builtin_unreachable":
                self.pre.append("mmu_trap()")
                return "0i32", "i32"
            if cname == "assert" and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                self.pre.append(f"if !({self._coerce(av, at, 'bool')}) {{ mmu_trap() }}")
                return "0i32", "i32"
            if cname == "__builtin_bswap16" and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                x = self._coerce(av, at, "u16")
                return f"((({x} & 0x00ffu16) << 8u16) | (({x} >> 8u16) & 0x00ffu16))", "u16"
            if cname == "__builtin_bswap32" and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                x = self._coerce(av, at, "u32")
                t = self.L.fresh("_bs32")
                self.pre.append(f"{t}: u32 := {x}")
                return f"((({t} & 0x000000ffu32) << 24u32) | (({t} & 0x0000ff00u32) << 8u32) | (({t} >> 8u32) & 0x0000ff00u32) | (({t} >> 24u32) & 0x000000ffu32))", "u32"
            if cname == "__builtin_bswap64" and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                x = self._coerce(av, at, "u64")
                t = self.L.fresh("_bs64")
                self.pre.append(f"{t}: u64 := {x}")
                return f"((({t} & 0xffu64) << 56u64) | ((({t} >> 8u64) & 0xffu64) << 48u64) | ((({t} >> 16u64) & 0xffu64) << 40u64) | ((({t} >> 24u64) & 0xffu64) << 32u64) | ((({t} >> 32u64) & 0xffu64) << 24u64) | ((({t} >> 40u64) & 0xffu64) << 16u64) | ((({t} >> 48u64) & 0xffu64) << 8u64) | (({t} >> 56u64) & 0xffu64))", "u64"
            if cname in ("__builtin_ctz", "__builtin_ctzl", "__builtin_ctzll") and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                bits = 32 if cname == "__builtin_ctz" else 64
                uty = "u32" if bits == 32 else "u64"
                t = self.L.fresh("_ctz")
                c = self.L.fresh("_ctzc")
                i = self.L.fresh("_ctzi")
                self.pre.append(f"{t}: {uty} := {self._coerce(av, at, uty)}")
                self.pre.append(f"{c}: i32 := 0i32")
                self.pre.append(f"for {i} in 0..{bits} {{ if (({t} >> {uty}({i})) & 1{uty}) != 0{uty} {{ stop }} {c} = {c} + 1i32 }}")
                return c, "i32"
            if cname in ("__builtin_clz", "__builtin_clzl", "__builtin_clzll") and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                bits = 32 if cname == "__builtin_clz" else 64
                uty = "u32" if bits == 32 else "u64"
                t = self.L.fresh("_clz")
                c = self.L.fresh("_clzc")
                i = self.L.fresh("_clzi")
                self.pre.append(f"{t}: {uty} := {self._coerce(av, at, uty)}")
                self.pre.append(f"{c}: i32 := 0i32")
                self.pre.append(f"for {i} in 0..{bits} {{ if (({t} >> {uty}({bits - 1} - {i})) & 1{uty}) != 0{uty} {{ stop }} {c} = {c} + 1i32 }}")
                return c, "i32"
            if cname in ("__builtin_popcount", "__builtin_popcountl", "__builtin_popcountll") and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                bits = 32 if cname == "__builtin_popcount" else 64
                uty = "u32" if bits == 32 else "u64"
                t = self.L.fresh("_pop")
                c = self.L.fresh("_popc")
                i = self.L.fresh("_popi")
                self.pre.append(f"{t}: {uty} := {self._coerce(av, at, uty)}")
                self.pre.append(f"{c}: i32 := 0i32")
                self.pre.append(f"for {i} in 0..{bits} {{ if (({t} >> {uty}({i})) & 1{uty}) != 0{uty} {{ {c} = {c} + 1i32 }} }}")
                return c, "i32"
            if cname in ("__assert_fail", "__assert", "__assert_rtn", "_wassert", "__builtin_trap", "__builtin_debugtrap"):
                self.pre.append("mmu_trap()")
                return "0i32", "i32"
            if cname == "__builtin_prefetch":
                for _pa in expr.args:
                    self._emit_expr(_pa)
                return "0i32", "i32"
            # Open declarative GNU / silicon dialect rewrite rules (zero hardcoded compiler edits)
            if cname not in self.L.funcs and cname not in self.vars and cname in self.L.dialect.gnu_rewrites:
                d_args: List[str] = []
                d_first_ty = "i32"
                for d_idx, d_ex in enumerate(expr.args):
                    dv, dt = self._emit_expr(d_ex)
                    if d_idx == 0:
                        d_first_ty = dt
                    if dt == "bool" and cname in ("likely", "unlikely", "WARN_ON", "WARN_ON_ONCE", "BUG_ON"):
                        dv = self._coerce(dv, dt, "i64")
                    d_args.append(dv)
                d_match = self.L.dialect.match_gnu_call(cname, d_args)
                if d_match is not None:
                    rendered, d_ty, d_helper = d_match
                    if d_helper:
                        self.L.dialect_helpers_needed.add(d_helper)
                    self.L.dialect_rewrites_used.append(cname)
                    if d_ty == "void":
                        self.pre.append(f"_ := ({rendered})" if "=" not in rendered else rendered)
                        return "0i32", "i32"
                    eff_ty = d_first_ty if d_ty == "auto" else d_ty
                    return rendered, eff_ty
            if cname in ("__builtin_add_overflow", "__builtin_sub_overflow", "__builtin_mul_overflow") and len(expr.args) == 3:
                av, at = self._emit_expr(expr.args[0])
                bv, bt = self._emit_expr(expr.args[1])
                pv, pt = self._emit_expr(expr.args[2])
                res_ct = self._infer_ctype(expr.args[2]).pointee()
                dst_zc = self.L.layout.scalar_zc_type(res_ct)
                if dst_zc not in ("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"):
                    raise CLiftError(f"unsupported target type `{dst_zc}` for `{cname}`", filename=self.L.unit.filename)
                op_kind = "add" if "add" in cname else ("sub" if "sub" in cname else "mul")
                wrap_op = "+%" if op_kind == "add" else ("-%" if op_kind == "sub" else "*%")
                st_fn = {"i8": "mmu_st_u8", "u8": "mmu_st_u8", "i16": "mmu_st_u16", "u16": "mmu_st_u16", "i32": "mmu_st_u32", "u32": "mmu_st_u32", "i64": "mmu_st_u64", "u64": "mmu_st_u64"}[dst_zc]
                dst_u = "u" + dst_zc[1:]
                rp = self.L.fresh("_ovp")
                ov = self.L.fresh("_ov")
                self.pre.append(f"{rp}: u32 := {self._coerce(pv, pt, 'u32')}")
                if dst_zc in ("u8", "u16", "u32", "u64"):
                    au = self.L.fresh("_ova")
                    bu = self.L.fresh("_ovb")
                    ru = self.L.fresh("_ovr")
                    self.pre.append(f"{au}: u64 := {self._coerce(av, at, 'u64')}")
                    self.pre.append(f"{bu}: u64 := {self._coerce(bv, bt, 'u64')}")
                    self.pre.append(f"{ru}: u64 := {au} {wrap_op} {bu}")
                    self.pre.append(f"{st_fn}({rp}, {dst_u}({ru}))")
                    if dst_zc == "u64":
                        if op_kind == "add":
                            self.pre.append(f"{ov}: bool := {ru} < {au}")
                        elif op_kind == "sub":
                            self.pre.append(f"{ov}: bool := {au} < {bu}")
                        else:
                            self.pre.append(f"{ov}: bool := ({au} != 0u64) && (({ru} / {au}) != {bu})")
                    else:
                        max_u = {"u8": "255u64", "u16": "65535u64", "u32": "4294967295u64"}[dst_zc]
                        if op_kind == "sub":
                            self.pre.append(f"{ov}: bool := {au} < {bu}")
                        else:
                            self.pre.append(f"{ov}: bool := {ru} > {max_u}")
                else:
                    ai = self.L.fresh("_ova")
                    bi = self.L.fresh("_ovb")
                    self.pre.append(f"{ai}: i64 := {self._coerce(av, at, 'i64')}")
                    self.pre.append(f"{bi}: i64 := {self._coerce(bv, bt, 'i64')}")
                    if dst_zc == "i64":
                        ru = self.L.fresh("_ovr")
                        self.pre.append(f"{ru}: u64 := u64({ai}) {wrap_op} u64({bi})")
                        self.pre.append(f"{st_fn}({rp}, {ru})")
                        i64_max = "9223372036854775807i64"
                        i64_min = "(-9223372036854775807i64 - 1i64)"
                        if op_kind == "add":
                            self.pre.append(f"{ov}: bool := (({bi} > 0i64) && ({ai} > ({i64_max} - {bi}))) || (({bi} < 0i64) && ({ai} < ({i64_min} - {bi})))")
                        elif op_kind == "sub":
                            self.pre.append(f"{ov}: bool := (({bi} < 0i64) && ({ai} > ({i64_max} + {bi}))) || (({bi} > 0i64) && ({ai} < ({i64_min} + {bi})))")
                        else:
                            self.pre.append(
                                f"{ov}: bool := if ({ai} == 0i64) || ({bi} == 0i64) {{ false }} else {{ "
                                f"if (({ai} == {i64_min}) && ({bi} == -1i64)) || (({bi} == {i64_min}) && ({ai} == -1i64)) {{ true }} "
                                f"else {{ (i64({ru}) / {ai}) != {bi} }} }}"
                            )
                    else:
                        ri = self.L.fresh("_ovr")
                        bin_op = "+" if op_kind == "add" else ("-" if op_kind == "sub" else "*")
                        min_i, max_i = {
                            "i8": ("(-128i64)", "127i64"),
                            "i16": ("(-32768i64)", "32767i64"),
                            "i32": ("(-2147483648i64)", "2147483647i64"),
                        }[dst_zc]
                        self.pre.append(f"{ri}: i64 := {ai} {bin_op} {bi}")
                        self.pre.append(f"{st_fn}({rp}, {dst_u}({ri}))")
                        self.pre.append(f"{ov}: bool := ({ri} < {min_i}) || ({ri} > {max_i})")
                return ov, "bool"
            if cname == "__atomic_load" and len(expr.args) == 3:
                pv, pt = self._emit_expr(expr.args[0])
                rv, rt = self._emit_expr(expr.args[1])
                pt_ct = self._infer_ctype(expr.args[0]).pointee()
                sz = max(1, self.L.layout.sizeof_type(pt_ct))
                self.pre.append(f"mmu_memcpy({self._coerce(rv, rt, 'u32')}, {self._coerce(pv, pt, 'u32')}, {sz}u64)")
                return "0i32", "i32"
            if cname == "__atomic_store" and len(expr.args) == 3:
                pv, pt = self._emit_expr(expr.args[0])
                vv, vt = self._emit_expr(expr.args[1])
                pt_ct = self._infer_ctype(expr.args[0]).pointee()
                sz = max(1, self.L.layout.sizeof_type(pt_ct))
                self.pre.append(f"mmu_memcpy({self._coerce(pv, pt, 'u32')}, {self._coerce(vv, vt, 'u32')}, {sz}u64)")
                return "0i32", "i32"
            if cname == "__atomic_load_n" and len(expr.args) == 2:
                pv, pt = self._emit_expr(expr.args[0])
                pt_ct = self._infer_ctype(expr.args[0]).pointee()
                ap = self.L.fresh("_atp")
                self.pre.append(f"{ap}: u32 := {self._coerce(pv, pt, 'u32')}")
                lv, lt = self._emit_load_scalar(ap, pt_ct)
                res_v = self.L.fresh("_atl")
                self.pre.append(f"{res_v}: {lt} := {lv}")
                return res_v, lt
            if cname == "__atomic_store_n" and len(expr.args) == 3:
                pv, pt = self._emit_expr(expr.args[0])
                vv, vt = self._emit_expr(expr.args[1])
                pt_ct = self._infer_ctype(expr.args[0]).pointee()
                ap = self.L.fresh("_atp")
                self.pre.append(f"{ap}: u32 := {self._coerce(pv, pt, 'u32')}")
                self._emit_store_scalar(ap, pt_ct, vv, vt, self.pre)
                return "0i32", "i32"
            if cname == "__atomic_exchange_n" and len(expr.args) == 3:
                pv, pt = self._emit_expr(expr.args[0])
                vv, vt = self._emit_expr(expr.args[1])
                pt_ct = self._infer_ctype(expr.args[0]).pointee()
                ap = self.L.fresh("_atp")
                old_v = self.L.fresh("_ato")
                self.pre.append(f"{ap}: u32 := {self._coerce(pv, pt, 'u32')}")
                lv, lt = self._emit_load_scalar(ap, pt_ct)
                self.pre.append(f"{old_v}: {lt} := {lv}")
                self._emit_store_scalar(ap, pt_ct, vv, vt, self.pre)
                return old_v, lt
            if cname == "__atomic_exchange" and len(expr.args) == 4:
                pv, pt = self._emit_expr(expr.args[0])
                vv, vt = self._emit_expr(expr.args[1])
                rv, rt = self._emit_expr(expr.args[2])
                pt_ct = self._infer_ctype(expr.args[0]).pointee()
                sz = max(1, self.L.layout.sizeof_type(pt_ct))
                ap = self.L.fresh("_atp")
                vp = self.L.fresh("_atv")
                rp = self.L.fresh("_atr")
                self.pre.append(f"{ap}: u32 := {self._coerce(pv, pt, 'u32')}")
                self.pre.append(f"{vp}: u32 := {self._coerce(vv, vt, 'u32')}")
                self.pre.append(f"{rp}: u32 := {self._coerce(rv, rt, 'u32')}")
                self.pre.append(f"mmu_memcpy({rp}, {ap}, {sz}u64)")
                self.pre.append(f"mmu_memcpy({ap}, {vp}, {sz}u64)")
                return "0i32", "i32"
            if cname in ("__atomic_compare_exchange_n", "__atomic_compare_exchange") and len(expr.args) == 6:
                pv, pt = self._emit_expr(expr.args[0])
                epv, ept = self._emit_expr(expr.args[1])
                dv, dt = self._emit_expr(expr.args[2])
                pt_ct = self._infer_ctype(expr.args[0]).pointee()
                sz = max(1, self.L.layout.sizeof_type(pt_ct))
                ap = self.L.fresh("_atp")
                ep = self.L.fresh("_ate")
                ok_v = self.L.fresh("_atok")
                self.pre.append(f"{ap}: u32 := {self._coerce(pv, pt, 'u32')}")
                self.pre.append(f"{ep}: u32 := {self._coerce(epv, ept, 'u32')}")
                if cname == "__atomic_compare_exchange_n":
                    cur_v = self.L.fresh("_atc")
                    exp_v = self.L.fresh("_atx")
                    clv, clt = self._emit_load_scalar(ap, pt_ct)
                    elv, elt = self._emit_load_scalar(ep, pt_ct)
                    self.pre.append(f"{cur_v}: {clt} := {clv}")
                    self.pre.append(f"{exp_v}: {elt} := {elv}")
                    self.pre.append(f"{ok_v}: bool := {cur_v} == {exp_v}")
                    self.pre.append(f"if {ok_v} {{")
                    self._emit_store_scalar(ap, pt_ct, dv, dt, self.pre, "    ")
                    self.pre.append("} else {")
                    self._emit_store_scalar(ep, pt_ct, cur_v, clt, self.pre, "    ")
                    self.pre.append("}")
                else:
                    dp = self.L.fresh("_atd")
                    self.pre.append(f"{dp}: u32 := {self._coerce(dv, dt, 'u32')}")
                    self.pre.append(f"{ok_v}: bool := mmu_memcmp({ap}, {ep}, {sz}u64) == 0i32")
                    self.pre.append(f"if {ok_v} {{")
                    self.pre.append(f"    mmu_memcpy({ap}, {dp}, {sz}u64)")
                    self.pre.append("} else {")
                    self.pre.append(f"    mmu_memcpy({ep}, {ap}, {sz}u64)")
                    self.pre.append("}")
                return ok_v, "bool"
            if cname in (
                "__atomic_fetch_add", "__atomic_fetch_sub", "__atomic_fetch_and",
                "__atomic_fetch_or", "__atomic_fetch_xor", "__atomic_fetch_nand",
                "__atomic_fetch_min", "__atomic_fetch_max",
            ) and len(expr.args) == 3:
                pv, pt = self._emit_expr(expr.args[0])
                vv, vt = self._emit_expr(expr.args[1])
                pt_ct = self._infer_ctype(expr.args[0]).pointee()
                ap = self.L.fresh("_atp")
                old_v = self.L.fresh("_ato")
                arg_v = self.L.fresh("_ata")
                new_v = self.L.fresh("_atn")
                self.pre.append(f"{ap}: u32 := {self._coerce(pv, pt, 'u32')}")
                lv, lt = self._emit_load_scalar(ap, pt_ct)
                self.pre.append(f"{old_v}: {lt} := {lv}")
                self.pre.append(f"{arg_v}: {lt} := {self._coerce(vv, vt, lt)}")
                ak = cname[len("__atomic_fetch_"):]
                if ak == "add":
                    nexpr = f"{old_v} +% {arg_v}"
                elif ak == "sub":
                    nexpr = f"{old_v} -% {arg_v}"
                elif ak == "and":
                    nexpr = f"{old_v} & {arg_v}"
                elif ak == "or":
                    nexpr = f"{old_v} | {arg_v}"
                elif ak == "xor":
                    nexpr = f"{old_v} ^ {arg_v}"
                elif ak == "nand":
                    nexpr = f"~({old_v} & {arg_v})"
                elif ak == "min":
                    nexpr = f"(({old_v} < {arg_v}) ? {old_v} : {arg_v})"
                else:
                    nexpr = f"(({old_v} > {arg_v}) ? {old_v} : {arg_v})"
                self.pre.append(f"{new_v}: {lt} := {nexpr}")
                self._emit_store_scalar(ap, pt_ct, new_v, lt, self.pre)
                return old_v, lt
            if cname in ("abs", "__builtin_abs", "labs", "llabs") and len(expr.args) == 1:
                ity = "i32" if cname in ("abs", "__builtin_abs") else "i64"
                av, at = self._emit_expr(expr.args[0])
                t = self.L.fresh("_abs")
                self.pre.append(f"{t}: {ity} := {self._coerce(av, at, ity)}")
                return f"(if {t} < 0{ity} {{ -{t} }} else {{ {t} }})", ity
            if cname in ("fabs", "__builtin_fabs", "fabsf", "__builtin_fabsf") and len(expr.args) == 1:
                fty = "f32" if "f" in cname and cname != "fabs" else "f64"
                av, at = self._emit_expr(expr.args[0])
                t = self.L.fresh("_fabs")
                self.pre.append(f"{t}: {fty} := {self._coerce(av, at, fty)}")
                z = "0.0f32" if fty == "f32" else "0.0"
                return f"(if {t} < {z} {{ -{t} }} else {{ {t} }})", fty
            if cname in ("tolower", "toupper") and cname not in self.L.funcs and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                t = self.L.fresh("_ch")
                self.pre.append(f"{t}: i32 := {self._coerce(av, at, 'i32')}")
                if cname == "tolower":
                    return f"(if {t} >= 65i32 && {t} <= 90i32 {{ {t} + 32i32 }} else {{ {t} }})", "i32"
                return f"(if {t} >= 97i32 && {t} <= 122i32 {{ {t} - 32i32 }} else {{ {t} }})", "i32"
            _CTYPE_PREDS = {
                "isalpha": "(({t} >= 65i32 && {t} <= 90i32) || ({t} >= 97i32 && {t} <= 122i32))",
                "isupper": "({t} >= 65i32 && {t} <= 90i32)",
                "islower": "({t} >= 97i32 && {t} <= 122i32)",
                "isdigit": "({t} >= 48i32 && {t} <= 57i32)",
                "isalnum": "(({t} >= 65i32 && {t} <= 90i32) || ({t} >= 97i32 && {t} <= 122i32) || ({t} >= 48i32 && {t} <= 57i32))",
                "isxdigit": "(({t} >= 48i32 && {t} <= 57i32) || ({t} >= 65i32 && {t} <= 70i32) || ({t} >= 97i32 && {t} <= 102i32))",
                "isspace": "({t} == 32i32 || ({t} >= 9i32 && {t} <= 13i32))",
                "isblank": "({t} == 32i32 || {t} == 9i32)",
                "iscntrl": "(({t} >= 0i32 && {t} <= 31i32) || {t} == 127i32)",
                "isprint": "({t} >= 32i32 && {t} <= 126i32)",
                "isgraph": "({t} >= 33i32 && {t} <= 126i32)",
                "ispunct": "(({t} >= 33i32 && {t} <= 47i32) || ({t} >= 58i32 && {t} <= 64i32) || ({t} >= 91i32 && {t} <= 96i32) || ({t} >= 123i32 && {t} <= 126i32))",
            }
            if cname in _CTYPE_PREDS and cname not in self.L.funcs and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                t = self.L.fresh("_ch")
                self.pre.append(f"{t}: i32 := {self._coerce(av, at, 'i32')}")
                return f"(if {_CTYPE_PREDS[cname].format(t=t)} {{ 1i32 }} else {{ 0i32 }})", "i32"
            if cname == "malloc" and len(expr.args) == 1:
                sv, st = self._emit_expr(expr.args[0])
                return f"_zc_flat_malloc({self.m_arg}, {self._coerce(sv, st, 'u64')})", "u32"
            if cname == "calloc" and len(expr.args) == 2:
                nv, nt = self._emit_expr(expr.args[0])
                sv, st = self._emit_expr(expr.args[1])
                return f"_zc_flat_calloc({self.m_arg}, {self._coerce(nv, nt, 'u64')}, {self._coerce(sv, st, 'u64')})", "u32"
            if cname == "realloc" and len(expr.args) == 2:
                pv, pt = self._emit_expr(expr.args[0])
                sv, st = self._emit_expr(expr.args[1])
                return f"_zc_flat_realloc({self.m_arg}, {self._coerce(pv, pt, 'u32')}, {self._coerce(sv, st, 'u64')})", "u32"
            if cname == "free" and len(expr.args) == 1:
                pv, pt = self._emit_expr(expr.args[0])
                self.pre.append(f"_zc_flat_free({self.m_arg}, {self._coerce(pv, pt, 'u32')})")
                return "0i32", "i32"
            if (cname == "__builtin_memcpy" or (cname == "memcpy" and cname not in self.L.funcs)) and len(expr.args) == 3:
                d, dt = self._emit_expr(expr.args[0])
                s, st = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_memcpy({self.m_arg}, {self._coerce(d, dt, 'u32')}, {self._coerce(s, st, 'u32')}, {self._coerce(n, nt, 'u64')})", "u32"
            if (cname == "__builtin_memmove" or (cname == "memmove" and cname not in self.L.funcs)) and len(expr.args) == 3:
                d, dt = self._emit_expr(expr.args[0])
                s, st = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_memmove({self.m_arg}, {self._coerce(d, dt, 'u32')}, {self._coerce(s, st, 'u32')}, {self._coerce(n, nt, 'u64')})", "u32"
            if (cname == "__builtin_memset" or (cname == "memset" and cname not in self.L.funcs)) and len(expr.args) == 3:
                d, dt = self._emit_expr(expr.args[0])
                v, vt = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_memset({self.m_arg}, {self._coerce(d, dt, 'u32')}, {self._coerce(v, vt, 'u8')}, {self._coerce(n, nt, 'u64')})", "u32"
            if (cname == "__builtin_memcmp" or (cname == "memcmp" and cname not in self.L.funcs)) and len(expr.args) == 3:
                a, at = self._emit_expr(expr.args[0])
                b, bt = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_memcmp({self.m_arg}, {self._coerce(a, at, 'u32')}, {self._coerce(b, bt, 'u32')}, {self._coerce(n, nt, 'u64')})", "i32"
            if cname == "strlen" and cname not in self.L.funcs and len(expr.args) == 1:
                s, st = self._emit_expr(expr.args[0])
                return f"_zc_flat_strlen({self.m_arg}, {self._coerce(s, st, 'u32')})", "u64"
            if cname == "strcmp" and cname not in self.L.funcs and len(expr.args) == 2:
                a, at = self._emit_expr(expr.args[0])
                b, bt = self._emit_expr(expr.args[1])
                return f"_zc_flat_strcmp({self.m_arg}, {self._coerce(a, at, 'u32')}, {self._coerce(b, bt, 'u32')})", "i32"
            if cname == "strncmp" and cname not in self.L.funcs and len(expr.args) == 3:
                a, at = self._emit_expr(expr.args[0])
                b, bt = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_strncmp({self.m_arg}, {self._coerce(a, at, 'u32')}, {self._coerce(b, bt, 'u32')}, {self._coerce(n, nt, 'u64')})", "i32"
            if cname == "strcpy" and cname not in self.L.funcs and len(expr.args) == 2:
                d, dt = self._emit_expr(expr.args[0])
                s, st = self._emit_expr(expr.args[1])
                return f"_zc_flat_strcpy({self.m_arg}, {self._coerce(d, dt, 'u32')}, {self._coerce(s, st, 'u32')})", "u32"
            if cname == "strncpy" and cname not in self.L.funcs and len(expr.args) == 3:
                d, dt = self._emit_expr(expr.args[0])
                s, st = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_strncpy({self.m_arg}, {self._coerce(d, dt, 'u32')}, {self._coerce(s, st, 'u32')}, {self._coerce(n, nt, 'u64')})", "u32"
            if cname == "strchr" and cname not in self.L.funcs and len(expr.args) == 2:
                s, st = self._emit_expr(expr.args[0])
                c, ct = self._emit_expr(expr.args[1])
                return f"_zc_flat_strchr({self.m_arg}, {self._coerce(s, st, 'u32')}, {self._coerce(c, ct, 'i32')})", "u32"
            if cname == "memchr" and cname not in self.L.funcs and len(expr.args) == 3:
                s, st = self._emit_expr(expr.args[0])
                c, ct = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_memchr({self.m_arg}, {self._coerce(s, st, 'u32')}, {self._coerce(c, ct, 'i32')}, {self._coerce(n, nt, 'u64')})", "u32"
            if cname in ("strspn", "strcspn") and cname not in self.L.funcs and len(expr.args) == 2:
                s, st = self._emit_expr(expr.args[0])
                acc, at = self._emit_expr(expr.args[1])
                return f"_zc_flat_{cname}({self.m_arg}, {self._coerce(s, st, 'u32')}, {self._coerce(acc, at, 'u32')})", "u64"
            if cname in ("strpbrk", "strstr") and cname not in self.L.funcs and len(expr.args) == 2:
                a, at = self._emit_expr(expr.args[0])
                b, bt = self._emit_expr(expr.args[1])
                return f"_zc_flat_{cname}({self.m_arg}, {self._coerce(a, at, 'u32')}, {self._coerce(b, bt, 'u32')})", "u32"
            if cname == "strcoll" and cname not in self.L.funcs and len(expr.args) == 2:
                a, at = self._emit_expr(expr.args[0])
                b, bt = self._emit_expr(expr.args[1])
                return f"_zc_flat_strcmp({self.m_arg}, {self._coerce(a, at, 'u32')}, {self._coerce(b, bt, 'u32')})", "i32"
            if cname in ("__errno_location", "__error", "_errno") and cname not in self.L.funcs:
                return f"{self.L.ensure_errno_addr()}u32", "u32"
            if cname == "__ctype_b_loc" and cname not in self.L.funcs:
                return f"{self.L.ensure_ctype_b_loc_addr()}u32", "u32"
            if cname == "localeconv" and cname not in self.L.funcs:
                return f"{self.L.ensure_lconv_addr()}u32", "u32"
            if cname == "setlocale" and cname not in self.L.funcs:
                for _a in expr.args:
                    _v, _ = self._emit_expr(_a)
                    self.pre.append(f"_ := {_v}")
                return f"{self.L.intern_str('C')}u32", "u32"
            if cname == "strerror" and cname not in self.L.funcs:
                for _a in expr.args:
                    _v, _ = self._emit_expr(_a)
                    self.pre.append(f"_ := {_v}")
                return f"{self.L.intern_str('error')}u32", "u32"
            if cname == "abort" and cname not in self.L.funcs:
                self.pre.append("mmu_trap()")
                return "0i32", "i32"
            if cname == "exit" and cname not in self.L.funcs:
                if expr.args:
                    _v, _ = self._emit_expr(expr.args[0])
                    self.pre.append(f"_ := {_v}")
                self.pre.append("mmu_trap()")
                return "0i32", "i32"
            if cname in ("frexp", "frexpf") and cname not in self.L.funcs and len(expr.args) == 2:
                xv, xt = self._emit_expr(expr.args[0])
                ep, ept = self._emit_expr(expr.args[1])
                r = f"_zc_flat_frexp({self.m_arg}, {self._coerce(xv, xt, 'f64')}, {self._coerce(ep, ept, 'u32')})"
                return (f"f32({r})", "f32") if cname == "frexpf" else (r, "f64")
            if cname in ("tan", "tanf", "log2", "log2f", "log10", "log10f") and cname not in self.L.funcs and len(expr.args) == 1:
                base_m = cname[:-1] if cname.endswith("f") else cname
                av, at = self._emit_expr(expr.args[0])
                r = f"_zc_flat_{base_m}({self._coerce(av, at, 'f64')})"
                return (f"f32({r})", "f32") if cname.endswith("f") else (r, "f64")
            if cname in ("atan2", "atan2f") and cname not in self.L.funcs and len(expr.args) == 2:
                yv, yt = self._emit_expr(expr.args[0])
                xv, xt = self._emit_expr(expr.args[1])
                r = f"_zc_flat_atan2({self._coerce(yv, yt, 'f64')}, {self._coerce(xv, xt, 'f64')})"
                return (f"f32({r})", "f32") if cname == "atan2f" else (r, "f64")
            if cname == "difftime" and cname not in self.L.funcs and len(expr.args) == 2:
                t1, t1t = self._emit_expr(expr.args[0])
                t0, t0t = self._emit_expr(expr.args[1])
                return f"({self._coerce(t1, t1t, 'f64')} - {self._coerce(t0, t0t, 'f64')})", "f64"
            if cname == "snprintf" and cname not in self.L.funcs and len(expr.args) >= 3 and not isinstance(expr.args[2], CStrLit):
                dv, dt = self._emit_expr(expr.args[0])
                cv, ct = self._emit_expr(expr.args[1])
                fv, ft = self._emit_expr(expr.args[2])
                extras = expr.args[3:]
                va_sp, va_ptr = self._marshal_varargs(extras)
                jt = self.L.fresh("_snpr")
                self.pre.append(f"{jt}: i32 := _zc_flat_snprintf_rt({self.m_arg}, {self._coerce(dv, dt, 'u32')}, {self._coerce(cv, ct, 'u64')}, {self._coerce(fv, ft, 'u32')}, {va_ptr})")
                if va_sp is not None:
                    self.pre.append(f"_m.sp = {va_sp}")
                return jt, "i32"
            if cname == "sprintf" and cname not in self.L.funcs and len(expr.args) >= 2 and not isinstance(expr.args[1], CStrLit):
                dv, dt = self._emit_expr(expr.args[0])
                fv, ft = self._emit_expr(expr.args[1])
                extras = expr.args[2:]
                va_sp, va_ptr = self._marshal_varargs(extras)
                jt = self.L.fresh("_spr")
                self.pre.append(f"{jt}: i32 := _zc_flat_snprintf_rt({self.m_arg}, {self._coerce(dv, dt, 'u32')}, 4096u64, {self._coerce(fv, ft, 'u32')}, {va_ptr})")
                if va_sp is not None:
                    self.pre.append(f"_m.sp = {va_sp}")
                return jt, "i32"
            if cname == "vsnprintf" and cname not in self.L.funcs and len(expr.args) == 4:
                dv, dt = self._emit_expr(expr.args[0])
                cv, ct = self._emit_expr(expr.args[1])
                fv, ft = self._emit_expr(expr.args[2])
                vv, vt = self._emit_expr(expr.args[3])
                return f"_zc_flat_snprintf_rt({self.m_arg}, {self._coerce(dv, dt, 'u32')}, {self._coerce(cv, ct, 'u64')}, {self._coerce(fv, ft, 'u32')}, {self._coerce(vv, vt, 'u32')})", "i32"
            if cname == "fprintf" and cname not in self.L.funcs and len(expr.args) >= 2:
                fpv, fpt = self._emit_expr(expr.args[0])
                fv, ft = self._emit_expr(expr.args[1])
                extras = expr.args[2:]
                va_sp, va_ptr = self._marshal_varargs(extras)
                jt = self.L.fresh("_fpr")
                self.pre.append(f"{jt}: i32 := _zc_flat_fprintf_rt({self.m_arg}, {self._coerce(fpv, fpt, 'u32')}, {self._coerce(fv, ft, 'u32')}, {va_ptr})")
                if va_sp is not None:
                    self.pre.append(f"_m.sp = {va_sp}")
                return jt, "i32"
            if cname == "vfprintf" and cname not in self.L.funcs and len(expr.args) == 3:
                fpv, fpt = self._emit_expr(expr.args[0])
                fv, ft = self._emit_expr(expr.args[1])
                vv, vt = self._emit_expr(expr.args[2])
                return f"_zc_flat_fprintf_rt({self.m_arg}, {self._coerce(fpv, fpt, 'u32')}, {self._coerce(fv, ft, 'u32')}, {self._coerce(vv, vt, 'u32')})", "i32"
            if cname == "fopen" and cname not in self.L.funcs and len(expr.args) == 2:
                pv, pt = self._emit_expr(expr.args[0])
                mv, mt = self._emit_expr(expr.args[1])
                return f"_zc_flat_fopen({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self.L.ensure_errno_addr()}u32, {self._coerce(pv, pt, 'u32')}, {self._coerce(mv, mt, 'u32')})", "u32"
            if cname == "freopen" and cname not in self.L.funcs and len(expr.args) == 3:
                pv, pt = self._emit_expr(expr.args[0])
                mv, mt = self._emit_expr(expr.args[1])
                fpv, fpt = self._emit_expr(expr.args[2])
                self.pre.append(f"_ := _zc_flat_fclose({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self._coerce(fpv, fpt, 'u32')})")
                return f"_zc_flat_fopen({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self.L.ensure_errno_addr()}u32, {self._coerce(pv, pt, 'u32')}, {self._coerce(mv, mt, 'u32')})", "u32"
            if cname == "fclose" and cname not in self.L.funcs and len(expr.args) == 1:
                fpv, fpt = self._emit_expr(expr.args[0])
                return f"_zc_flat_fclose({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self._coerce(fpv, fpt, 'u32')})", "i32"
            if cname == "fread" and cname not in self.L.funcs and len(expr.args) == 4:
                bv, bt = self._emit_expr(expr.args[0])
                sv, st = self._emit_expr(expr.args[1])
                nv, nt = self._emit_expr(expr.args[2])
                fpv, fpt = self._emit_expr(expr.args[3])
                return f"_zc_flat_fread({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self._coerce(bv, bt, 'u32')}, {self._coerce(sv, st, 'u64')}, {self._coerce(nv, nt, 'u64')}, {self._coerce(fpv, fpt, 'u32')})", "u64"
            if cname == "fwrite" and cname not in self.L.funcs and len(expr.args) == 4:
                bv, bt = self._emit_expr(expr.args[0])
                sv, st = self._emit_expr(expr.args[1])
                nv, nt = self._emit_expr(expr.args[2])
                fpv, fpt = self._emit_expr(expr.args[3])
                return f"_zc_flat_fwrite({self.m_arg}, {self._coerce(bv, bt, 'u32')}, {self._coerce(sv, st, 'u64')}, {self._coerce(nv, nt, 'u64')}, {self._coerce(fpv, fpt, 'u32')})", "u64"
            if cname in ("getc", "fgetc") and cname not in self.L.funcs and len(expr.args) == 1:
                fpv, fpt = self._emit_expr(expr.args[0])
                return f"_zc_flat_getc({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self._coerce(fpv, fpt, 'u32')})", "i32"
            if cname == "ungetc" and cname not in self.L.funcs and len(expr.args) == 2:
                cv, ct = self._emit_expr(expr.args[0])
                fpv, fpt = self._emit_expr(expr.args[1])
                return f"_zc_flat_ungetc({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self._coerce(cv, ct, 'i32')}, {self._coerce(fpv, fpt, 'u32')})", "i32"
            if cname == "fgets" and cname not in self.L.funcs and len(expr.args) == 3:
                bv, bt = self._emit_expr(expr.args[0])
                nv, nt = self._emit_expr(expr.args[1])
                fpv, fpt = self._emit_expr(expr.args[2])
                return f"_zc_flat_fgets({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self._coerce(bv, bt, 'u32')}, {self._coerce(nv, nt, 'i32')}, {self._coerce(fpv, fpt, 'u32')})", "u32"
            if cname == "fseek" and cname not in self.L.funcs and len(expr.args) == 3:
                fpv, fpt = self._emit_expr(expr.args[0])
                ov, ot = self._emit_expr(expr.args[1])
                wv, wt = self._emit_expr(expr.args[2])
                return f"_zc_flat_fseek({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self._coerce(fpv, fpt, 'u32')}, {self._coerce(ov, ot, 'i64')}, {self._coerce(wv, wt, 'i32')})", "i32"
            if cname == "ftell" and cname not in self.L.funcs and len(expr.args) == 1:
                fpv, fpt = self._emit_expr(expr.args[0])
                return f"_zc_flat_ftell({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self._coerce(fpv, fpt, 'u32')})", "i64"
            if cname == "feof" and cname not in self.L.funcs and len(expr.args) == 1:
                fpv, fpt = self._emit_expr(expr.args[0])
                return f"_zc_flat_feof({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self._coerce(fpv, fpt, 'u32')})", "i32"
            if cname == "ferror" and cname not in self.L.funcs and len(expr.args) == 1:
                fpv, fpt = self._emit_expr(expr.args[0])
                return f"_zc_flat_ferror({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self._coerce(fpv, fpt, 'u32')})", "i32"
            if cname == "clearerr" and cname not in self.L.funcs and len(expr.args) == 1:
                fpv, fpt = self._emit_expr(expr.args[0])
                self.pre.append(f"_zc_flat_clearerr({self.m_arg}, {self.L.ensure_file_tab_addr()}u32, {self._coerce(fpv, fpt, 'u32')})")
                return "0i32", "i32"
            if cname in ("fflush", "setvbuf") and cname not in self.L.funcs:
                for _a in expr.args:
                    _v, _ = self._emit_expr(_a)
                    self.pre.append(f"_ := {_v}")
                return "0i32", "i32"
            if cname in ("tmpfile", "tmpnam", "getenv") and cname not in self.L.funcs:
                for _a in expr.args:
                    _v, _ = self._emit_expr(_a)
                    self.pre.append(f"_ := {_v}")
                return "0u32", "u32"
            if cname in ("remove", "rename", "system") and cname not in self.L.funcs:
                for _a in expr.args:
                    _v, _ = self._emit_expr(_a)
                    self.pre.append(f"_ := {_v}")
                return "-1i32", "i32"
            if cname == "clock" and cname not in self.L.funcs:
                return "i64(now_ns() / 1000u64)", "i64"
            if cname == "time" and cname not in self.L.funcs and len(expr.args) == 1:
                tv, tt = self._emit_expr(expr.args[0])
                tu = self.L.fresh("_tp")
                rv = self.L.fresh("_ts")
                self.pre.append(f"{tu}: u32 := {self._coerce(tv, tt, 'u32')}")
                self.pre.append(f"{rv}: i64 := i64(now_ns() / 1000000000u64)")
                self.pre.append(f"if {tu} != 0u32 {{ mmu_st_u64({tu}, u64({rv})) }}")
                return rv, "i64"
            if cname in ("gmtime", "localtime") and cname not in self.L.funcs and len(expr.args) == 1:
                tpv, tpt = self._emit_expr(expr.args[0])
                tm_a = self.L.ensure_tm_addr()
                return f"_zc_flat_gmtime({self.m_arg}, {tm_a}u32, i64(mmu_ld_u64({self._coerce(tpv, tpt, 'u32')})))", "u32"
            if cname == "mktime" and cname not in self.L.funcs and len(expr.args) == 1:
                tpv, tpt = self._emit_expr(expr.args[0])
                return f"_zc_flat_mktime({self.m_arg}, {self._coerce(tpv, tpt, 'u32')})", "i64"
            if cname == "strftime" and cname not in self.L.funcs and len(expr.args) == 4:
                dv, dt = self._emit_expr(expr.args[0])
                cv, ct = self._emit_expr(expr.args[1])
                fv, ft = self._emit_expr(expr.args[2])
                tpv, tpt = self._emit_expr(expr.args[3])
                return f"_zc_flat_strftime({self.m_arg}, {self._coerce(dv, dt, 'u32')}, {self._coerce(cv, ct, 'u64')}, {self._coerce(fv, ft, 'u32')}, {self._coerce(tpv, tpt, 'u32')})", "u64"
            if cname == "printf" and expr.args and isinstance(expr.args[0], CStrLit):
                return self._emit_printf(expr.args[0].value, expr.args[1:])
            if cname == "sscanf" and len(expr.args) >= 2 and isinstance(expr.args[1], CStrLit):
                return self._emit_sscanf(expr.args[0], expr.args[1].value, expr.args[2:])
            if cname in ("__builtin_va_start", "va_start") and len(expr.args) >= 1:
                ap_ex = expr.args[0]
                if isinstance(ap_ex, CIdent) and ap_ex.name in self.vars and not self.vars[ap_ex.name].in_mem:
                    self.pre.append(f"{self.vars[ap_ex.name].zc_name} = _va_base")
                else:
                    ap_a, _ = self._emit_addr(ap_ex)
                    self.pre.append(f"mmu_st_u32({ap_a}, _va_base)")
                return "0i32", "i32"
            if cname in ("__builtin_va_end", "va_end"):
                return "0i32", "i32"
            if cname in ("__builtin_va_copy", "va_copy") and len(expr.args) >= 2:
                sv, st = self._emit_expr(expr.args[1])
                s_u32 = self._coerce(sv, st, "u32")
                ap_ex = expr.args[0]
                if isinstance(ap_ex, CIdent) and ap_ex.name in self.vars and not self.vars[ap_ex.name].in_mem:
                    self.pre.append(f"{self.vars[ap_ex.name].zc_name} = {s_u32}")
                else:
                    ap_a, _ = self._emit_addr(ap_ex)
                    self.pre.append(f"mmu_st_u32({ap_a}, {s_u32})")
                return "0i32", "i32"
            if cname in ("__builtin_va_arg", "va_arg") and len(expr.args) == 2:
                ap_ex = expr.args[0]
                t_arg = expr.args[1]
                target_ty = t_arg.target_type if isinstance(t_arg, CCast) else CType.prim("i64")
                zc_ty = self.L.layout.scalar_zc_type(target_ty)
                cur_v = self.L.fresh("_vacur")
                raw_v = self.L.fresh("_varaw")
                if isinstance(ap_ex, CIdent) and ap_ex.name in self.vars and not self.vars[ap_ex.name].in_mem:
                    ap_nm = self.vars[ap_ex.name].zc_name
                    self.pre.append(f"{cur_v}: u32 := {ap_nm}")
                    self.pre.append(f"{ap_nm} = {cur_v} +% 8u32")
                else:
                    ap_a, _ = self._emit_addr(ap_ex)
                    self.pre.append(f"{cur_v}: u32 := mmu_ld_u32({ap_a})")
                    self.pre.append(f"mmu_st_u32({ap_a}, {cur_v} +% 8u32)")
                self.pre.append(f"{raw_v}: u64 := mmu_ld_u64({cur_v})")
                if zc_ty == "f64":
                    return f"f64_from_bits({raw_v})", "f64"
                if zc_ty == "f32":
                    return f"f32(f64_from_bits({raw_v}))", "f32"
                if zc_ty in ("i8", "i16", "i32", "i64"):
                    return f"{zc_ty}(i64({raw_v}))", zc_ty
                if zc_ty == "bool":
                    return f"({raw_v} != 0u64)", "bool"
                return f"{zc_ty}({raw_v})", zc_ty
            if cname in ("longjmp", "_longjmp") and len(expr.args) == 2:
                ev, et = self._emit_expr(expr.args[0])
                vv, vt = self._emit_expr(expr.args[1])
                env_u32 = self._coerce(ev, et, "u32")
                val_i32 = self._coerce(vv, vt, "i32")
                self.pre.append(f"_m.jmp_target = {env_u32}")
                self.pre.append(f"_m.jmp_val = ({val_i32} == 0i32) ? 1i32 : {val_i32}")
                self.pre.extend(self._emit_unwind_stmt())
                return "0i32", "i32"
            # Devirtualize calls through specialized constant function-pointer parameters
            if cname in self.const_fn_params:
                cname = self.const_fn_params[cname]
            if cname in self.L.funcs:
                callee = self.L.funcs[cname]
                if (
                    sret_dest is None
                    and cname != "main"
                    and cname not in self.L.fn_to_scc
                    and cname not in self.L.may_longjmp
                    and cname not in self.L.setjmp_callers
                    and not callee.is_variadic
                    and self._known_arrs
                ):
                    pe_res = self._try_partial_eval_call(expr, cname)
                    if pe_res is not None:
                        return pe_res
                if self.scc_arm is not None and cname in self.L.fn_to_scc and self.L.fn_to_scc[cname][0] == self.scc_arm[0]:
                    scc_may_lj = cname in self.L.may_longjmp
                    args_out = [self.m_arg, "(_zc_fuel - 1u64)"]
                    for k, p_def in enumerate(callee.params):
                        if k < len(expr.args):
                            av, at = self._emit_expr(expr.args[k])
                            pt = self.L.layout.scalar_zc_type(p_def.type)
                            args_out.append(self._coerce(av, at, pt))
                        else:
                            args_out.append(self._zero_val(self.L.layout.scalar_zc_type(p_def.type)))
                    va_sp: Optional[str] = None
                    if callee.is_variadic:
                        va_sp, va_base = self._marshal_varargs(expr.args[len(callee.params):])
                        args_out.append(va_base)
                    orig_rt = self.L.layout.scalar_zc_type(callee.ret_type)
                    call_s = f"_zcscc_{_safe_id(cname)}({', '.join(args_out)})"
                    if orig_rt == "void":
                        self.pre.append(call_s)
                        if va_sp is not None:
                            self.pre.append(f"_m.sp = {va_sp}")
                        if scc_may_lj:
                            self._append_unwind_check()
                        return "0i32", "i32"
                    if scc_may_lj or va_sp is not None:
                        jt = self.L.fresh("_jc")
                        self.pre.append(f"{jt}: {orig_rt} := {call_s}")
                        if va_sp is not None:
                            self.pre.append(f"_m.sp = {va_sp}")
                        if scc_may_lj:
                            _ptr_g = jt if (callee.ret_type.ptr_depth > 0 and orig_rt == "u32") else None
                            self._append_unwind_check(_ptr_g)
                        return jt, orig_rt
                    return call_s, orig_rt
                # Request closed-world specialization for constant fn-ptr and immutable struct vtable params
                call_zc_name = _safe_id(cname)
                if cname != "main" and cname not in self.L.fn_to_scc and cname not in self.L.self_rec_funcs and not callee.is_variadic:
                    fp_idxs = self.L.fnptr_param_indices(cname)
                    vt_idxs = self.L.vtable_param_indices(cname)
                    if fp_idxs or vt_idxs:
                        spec_map: Dict[int, str] = {}
                        for k in sorted(fp_idxs):
                            if k < len(expr.args):
                                a_k = expr.args[k]
                                while isinstance(a_k, CCast):
                                    a_k = a_k.expr
                                if isinstance(a_k, CUnaryOp) and a_k.op == "&" and isinstance(a_k.operand, CIdent):
                                    a_k = a_k.operand
                                if isinstance(a_k, CIdent):
                                    tgt = self.const_fn_params.get(a_k.name, a_k.name)
                                    if tgt in self.L.funcs and tgt != "main":
                                        spec_map[k] = f"fn:{tgt}"
                        for k in sorted(vt_idxs):
                            if k < len(expr.args) and k not in spec_map:
                                a_k = expr.args[k]
                                while isinstance(a_k, CCast):
                                    a_k = a_k.expr
                                if isinstance(a_k, CUnaryOp) and a_k.op == "&" and isinstance(a_k.operand, CIdent):
                                    gnm = a_k.operand.name
                                    if gnm in self.L.const_vtable_globals:
                                        spec_map[k] = f"vt:{gnm}"
                                elif isinstance(a_k, CIdent) and a_k.name in self.const_vtable_params:
                                    spec_map[k] = f"vt:{self.const_vtable_params[a_k.name]}"
                        if spec_map:
                            call_zc_name = self.L.request_fnptr_spec(cname, tuple(sorted(spec_map.items())))
                args_out = [self.m_arg]
                if callee.ret_type.kind in ("struct", "union") and callee.ret_type.ptr_depth == 0 and not callee.ret_type.array_dims and cname not in self.L.fn_to_scc:
                    if sret_dest is not None:
                        args_out.append(sret_dest)
                    else:
                        sr_sz = max(1, self.L.layout.sizeof_type(callee.ret_type))
                        sr_al = max(1, self.L.layout.align_of(callee.ret_type))
                        sr_var = self.L.fresh("_sret_buf")
                        self.pre.append(f"{sr_var}: u32 := _zc_flat_alloca({self.m_arg}, {sr_sz}u32, {sr_al}u32)")
                        args_out.append(sr_var)
                b_info = self.L.bounded_rec_params.get(cname) if cname in self.L.self_rec_funcs else None
                if cname in self.L.self_rec_funcs and b_info is None:
                    args_out.append("(_zc_fuel - 1u64)" if cname == self.fn.name else "4096u64")
                n_fixed = len(callee.params) if callee.is_variadic else len(expr.args)
                for ai in range(min(n_fixed, len(expr.args))):
                    a = expr.args[ai]
                    if b_info is not None and ai == b_info[0]:
                        bp_idx, b_ty, b_lim, _b_st, _b_rd = b_info
                        if cname == self.fn.name:
                            bp_nm = _safe_id(self.fn.params[bp_idx].name)
                            args_out.append(f"(_aara_{bp_nm} - 1{b_ty})")
                            continue
                        c_arg = self.L.layout.eval_const(a)
                        if c_arg is not None:
                            args_out.append(f"{b_lim - c_arg}{b_ty}")
                            continue
                        av, at = self._emit_expr(a)
                        args_out.append(f"({b_lim}{b_ty} - {self._coerce(av, at, b_ty)})")
                        continue
                    if (cname, ai) in self.L.native_array_params and isinstance(a, CIdent) and a.name in self.vars and self.vars[a.name].native_array_len is not None:
                        av_slot = self.vars[a.name]
                        args_out.append(av_slot.zc_name if av_slot.is_native_array_param else f"&{av_slot.zc_name}")
                        continue
                    if (cname, ai) in self.L.ref_scalar_params:
                        if (
                            isinstance(a, CUnaryOp)
                            and a.op == "&"
                            and isinstance(a.operand, CIdent)
                            and a.operand.name in self.vars
                        ):
                            args_out.append(f"&{self.vars[a.operand.name].zc_name}")
                            continue
                        if (
                            isinstance(a, CIdent)
                            and a.name in self.vars
                            and self.vars[a.name].is_ref_scalar
                        ):
                            args_out.append(f"&{self.vars[a.name].zc_name}")
                            continue
                    av, at = self._emit_expr(a)
                    pt = self.L.layout.scalar_zc_type(callee.params[ai].type) if ai < len(callee.params) else at
                    args_out.append(self._coerce(av, at, pt))
                va_sp: Optional[str] = None
                if callee.is_variadic:
                    extras = expr.args[len(callee.params):]
                    if not extras:
                        args_out.append("0u32")
                    else:
                        eval_ex = [self._emit_expr(ex) for ex in extras]
                        va_sp = self.L.fresh("_vasp")
                        va_ptr = self.L.fresh("_va")
                        self.pre.append(f"{va_sp}: u32 := _m.sp")
                        self.pre.append(f"{va_ptr}: u32 := _zc_flat_alloca({self.m_arg}, {len(extras) * 8}u32, 8u32)")
                        for ei, (ev, et) in enumerate(eval_ex):
                            if et in ("f32", "f64"):
                                u64_val = f"f64_to_bits(f64({ev}))"
                            elif et in ("i8", "i16", "i32", "i64"):
                                u64_val = f"u64(i64({ev}))"
                            elif et == "bool":
                                u64_val = f"({ev} ? 1u64 : 0u64)"
                            else:
                                u64_val = f"u64({ev})"
                            off_e = f"{va_ptr} +% {ei * 8}u32" if ei > 0 else va_ptr
                            self.pre.append(f"mmu_st_u64({off_e}, {u64_val})")
                        args_out.append(va_ptr)
                rt = self.L.layout.scalar_zc_type(callee.ret_type)
                need_unwind = cname in self.L.may_longjmp
                rbc = (
                    self.L.rec_base_cases.get(cname)
                    if (cname == self.fn.name and sret_dest is None and len(expr.args) == len(callee.params) and not need_unwind and not callee.is_variadic)
                    else None
                )
                if rbc is not None:
                    pidx, p_ty, guard_c, ret_c = rbc
                    arg_base = 1 + (1 if (cname in self.L.self_rec_funcs and b_info is None) else 0)
                    if pidx + arg_base < len(args_out):
                        rc_tmp = self.L.fresh("_rc")
                        self.pre.append(f"{rc_tmp}: {p_ty} := {args_out[pidx + arg_base]}")
                        args_out[pidx + arg_base] = rc_tmp
                        call_s = f"{call_zc_name}({', '.join(args_out)})"
                        if rt == "void" and ret_c is None:
                            self.pre.append(f"if {rc_tmp} != {guard_c} {{ {call_s} }}")
                            return "0i32", "i32"
                        if rt != "void" and ret_c is not None:
                            res_tmp = self.L.fresh("_rcr")
                            self.pre.append(f"{res_tmp}: {rt} := (({rc_tmp} == {guard_c}) ? {ret_c} : {call_s})")
                            return res_tmp, rt
                call_s = f"{call_zc_name}({', '.join(args_out)})"
                if rt == "void":
                    self.pre.append(call_s)
                    if va_sp is not None:
                        self.pre.append(f"_m.sp = {va_sp}")
                    if need_unwind:
                        self._append_unwind_check()
                    return "0i32", "i32"
                if va_sp is not None or need_unwind:
                    jt = self.L.fresh("_jc")
                    self.pre.append(f"{jt}: {rt} := {call_s}")
                    if va_sp is not None:
                        self.pre.append(f"_m.sp = {va_sp}")
                    if need_unwind:
                        _ptr_g = jt if (callee.ret_type.ptr_depth > 0 and rt == "u32") else None
                        self._append_unwind_check(_ptr_g)
                    return jt, rt
                return call_s, rt
            if self.L.extern_mode == "abi" and cname not in self.vars and cname not in self.L.globals:
                args_eval = [self._emit_expr(a) for a in expr.args]
                ext_safe, ext_params, ext_ret, ext_var = self.L.ensure_extern_fn_stub(
                    cname, [t for _, t in args_eval]
                )
                is_wrapped = (
                    ext_var
                    or cname in _ZC_EXTERN_COLLIDE
                    or cname in _RESERVED_ZC
                    or cname.startswith("_zc_")
                    or ext_safe != cname
                )
                if ext_var:
                    for av, _at in args_eval:
                        self.pre.append(f"_ := {av}")
                    self.pre.append(f"_ := _zc_ext_{ext_safe}()")
                    return (self._zero_val(ext_ret), ext_ret) if ext_ret != "void" else ("0i32", "i32")
                if len(args_eval) == len(ext_params):
                    c_args = [self._coerce(av, at, pt) for (av, at), (_, pt) in zip(args_eval, ext_params)]
                    callee_zc = f"_zc_ext_{ext_safe}" if is_wrapped else cname
                    call_s = f"{callee_zc}({', '.join(c_args)})"
                    if ext_ret == "void":
                        self.pre.append(call_s)
                        return "0i32", "i32"
                    return call_s, ext_ret
                for av, _at in args_eval:
                    self.pre.append(f"_ := {av}")
                self.pre.append("mmu_trap()")
                return (self._zero_val(ext_ret), ext_ret) if ext_ret != "void" else ("0i32", "i32")
        # Devirtualize `cb->fld(...)` when `cb` is a specialized immutable const vtable param
        if (
            isinstance(expr.callee, CMember)
            and expr.callee.is_arrow
            and isinstance(expr.callee.base, CIdent)
            and expr.callee.base.name in self.const_vtable_params
        ):
            vmap = self.L.const_vtable_globals.get(self.const_vtable_params[expr.callee.base.name], {})
            if expr.callee.field in vmap:
                tgt = vmap[expr.callee.field]
                if tgt is not None and tgt in self.L.funcs:
                    return self._emit_call(CCall(callee=CIdent(tgt), args=expr.args))
                if tgt is None:
                    self.pre.append("mmu_trap()")
                    callee_ct = self._infer_ctype(expr.callee)
                    ret_zc = self.L.layout.scalar_zc_type(callee_ct.ret) if (callee_ct is not None and callee_ct.ret is not None) else "i32"
                    return (self._zero_val(ret_zc), ret_zc) if ret_zc != "void" else ("0i32", "i32")
        # Also devirtualize `(*fp)(...)` when `fp` is a specialized const_fn_param
        if isinstance(expr.callee, CUnaryOp) and expr.callee.op == "*" and isinstance(expr.callee.operand, CIdent):
            pn = expr.callee.operand.name
            if pn in self.const_fn_params and self.const_fn_params[pn] in self.L.funcs:
                return self._emit_call(CCall(callee=CIdent(self.const_fn_params[pn]), args=expr.args))
        # Indirect call via `u32` function tag
        tag_v, tag_t = self._emit_expr(expr.callee)
        tag_u32 = self._coerce(tag_v, tag_t, "u32")
        args_eval = [self._emit_expr(a) for a in expr.args]
        callee_ct = self._infer_ctype(expr.callee)
        want_ret = self.L.layout.scalar_zc_type(callee_ct.ret) if (callee_ct is not None and callee_ct.ret is not None) else None
        cands, _ind_unk = self.L._indirect_call_cands(
            self.fn.name,
            expr,
            callee_ct,
            want_ret_void=(want_ret == "void") if want_ret is not None else None,
        )
        ind_may_lj = _ind_unk or any(fn in self.L.may_longjmp for fn in cands)
        ret_zc = want_ret if want_ret is not None else (self.L.layout.scalar_zc_type(self.L.funcs[cands[0]].ret_type) if cands else "i32")
        tmp = self.L.fresh("_fndisp")
        builtin_arms: List[Tuple[int, str]] = []
        ab = self.L.addr_taken_builtins
        if len(args_eval) == 1 and ret_zc != "void" and "malloc" in ab:
            a0, t0 = args_eval[0]
            cs = f"_zc_flat_malloc({self.m_arg}, {self._coerce(a0, t0, 'u64')})"
            builtin_arms.append((1000001, f"{tmp} = {self._coerce(cs, 'u32', ret_zc)}"))
        if len(args_eval) == 2 and ret_zc != "void":
            a0, t0 = args_eval[0]
            a1, t1 = args_eval[1]
            if "calloc" in ab:
                cs_c = f"_zc_flat_calloc({self.m_arg}, {self._coerce(a0, t0, 'u64')}, {self._coerce(a1, t1, 'u64')})"
                builtin_arms.append((1000002, f"{tmp} = {self._coerce(cs_c, 'u32', ret_zc)}"))
            if "realloc" in ab:
                cs_r = f"_zc_flat_realloc({self.m_arg}, {self._coerce(a0, t0, 'u32')}, {self._coerce(a1, t1, 'u64')})"
                builtin_arms.append((1000003, f"{tmp} = {self._coerce(cs_r, 'u32', ret_zc)}"))
        if len(args_eval) == 1 and ret_zc == "void" and "free" in ab:
            a0, t0 = args_eval[0]
            builtin_arms.append((1000004, f"_zc_flat_free({self.m_arg}, {self._coerce(a0, t0, 'u32')})"))
        if not cands and not builtin_arms:
            self.pre.append(f"_ := {tag_u32}")
            self.pre.append("mmu_trap()")
            return (self._zero_val(ret_zc), ret_zc) if ret_zc != "void" else ("0i32", "i32")
        if ret_zc != "void":
            self.pre.append(f"{tmp}: {ret_zc} := {self._zero_val(ret_zc)}")
        arm_entries: List[Tuple[int, str]] = []
        for fn_nm in cands:
            cf = self.L.funcs[fn_nm]
            if self.scc_arm is not None and fn_nm in self.L.fn_to_scc and self.L.fn_to_scc[fn_nm][0] == self.scc_arm[0]:
                c_args = [self.m_arg, "(_zc_fuel - 1u64)"]
                for k, p_def in enumerate(cf.params):
                    pt = self.L.layout.scalar_zc_type(p_def.type)
                    if k < len(args_eval):
                        av, at = args_eval[k]
                        c_args.append(self._coerce(av, at, pt))
                    else:
                        c_args.append(self._zero_val(pt))
                if cf.is_variadic:
                    c_args.append("0u32")
                cf_rt = self.L.layout.scalar_zc_type(cf.ret_type)
                cs = f"_zcscc_{_safe_id(fn_nm)}({', '.join(c_args)})"
                cs_is_nonvoid = cf_rt != "void"
                ap = ""
            else:
                c_args = [self.m_arg]
                if cf.ret_type.kind in ("struct", "union") and cf.ret_type.ptr_depth == 0 and not cf.ret_type.array_dims and fn_nm not in self.L.fn_to_scc:
                    sr_sz = max(1, self.L.layout.sizeof_type(cf.ret_type))
                    sr_al = max(1, self.L.layout.align_of(cf.ret_type))
                    sr_var = self.L.fresh("_isret_buf")
                    ap = f"{sr_var}: u32 := _zc_flat_alloca({self.m_arg}, {sr_sz}u32, {sr_al}u32); "
                    c_args.append(sr_var)
                else:
                    ap = ""
                for ai, (av, at) in enumerate(args_eval):
                    c_args.append(self._coerce(av, at, self.L.layout.scalar_zc_type(cf.params[ai].type)))
                cs = f"{_safe_id(fn_nm)}({', '.join(c_args)})"
                cs_is_nonvoid = self.L.layout.scalar_zc_type(cf.ret_type) != "void"
            if ret_zc != "void":
                arm_entries.append((self.L.fn_tags[fn_nm], f"{ap}{tmp} = {self._coerce(cs, self.L.layout.scalar_zc_type(cf.ret_type), ret_zc)}"))
            else:
                arm_entries.append((self.L.fn_tags[fn_nm], f"{ap}_ := {cs}" if cs_is_nonvoid else f"{ap}{cs}"))
        arm_entries.extend(builtin_arms)
        if len(arm_entries) == 1:
            t_id, t_body = arm_entries[0]
            self.pre.append(f"if {tag_u32} == {t_id}u32 {{ {t_body} }} else {{ mmu_trap() }}")
        else:
            self.pre.append(f"switch {tag_u32} {{")
            for t_id, t_body in arm_entries:
                self.pre.append(f"    {t_id}u32 => {{ {t_body} }}")
            self.pre.append("    _ => { mmu_trap() }")
            self.pre.append("}")
        if ind_may_lj:
            self._append_unwind_check()
        return (tmp, ret_zc) if ret_zc != "void" else ("0i32", "i32")

    def _append_printf_to_buf(self, fb: str, fmt: str, args: Sequence[CExpr]) -> None:
        i = 0
        arg_idx = 0
        lit_buf: List[str] = []

        def _flush() -> None:
            if lit_buf:
                txt = "".join(lit_buf).replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
                self.pre.append(f'_ := fmt_push_bytes(&{fb}, b"{txt}")')
                lit_buf.clear()

        while i < len(fmt):
            if fmt[i] == "%" and i + 1 < len(fmt):
                _flush()
                j = i + 1
                while j < len(fmt) and fmt[j] in "0123456789.-+hlLz":
                    j += 1
                spec = fmt[j] if j < len(fmt) else ""
                if spec == "%":
                    lit_buf.append("%")
                    i = j + 1
                    continue
                if arg_idx < len(args):
                    av, at = self._emit_expr(args[arg_idx])
                    arg_idx += 1
                    if spec in ("d", "i"):
                        self.pre.append(f"_ := fmt_push_i64(&{fb}, i64({av}))")
                    elif spec == "u":
                        self.pre.append(f"_ := fmt_push_u64(&{fb}, u64({av}))")
                    elif spec in ("x", "X"):
                        width_s = "".join(ch for ch in fmt[i + 1 : j] if ch.isdigit())
                        min_d = int(width_s) if width_s else 1
                        if spec == "X":
                            hx0 = self.L.fresh("_hx0")
                            hxi = self.L.fresh("_hxi")
                            self.pre.append(f"{hx0}: i64 := {fb}.len")
                            self.pre.append(f"_ := fmt_push_hex(&{fb}, u64({av}), {min_d}i64)")
                            self.pre.append(f"for {hxi} in {hx0}..{fb}.len {{ if {fb}.data[{hxi}] >= 97u8 && {fb}.data[{hxi}] <= 102u8 {{ {fb}.data[{hxi}] = {fb}.data[{hxi}] - 32u8 }} }}")
                        else:
                            self.pre.append(f"_ := fmt_push_hex(&{fb}, u64({av}), {min_d}i64)")
                    elif spec in ("f", "F", "e", "E", "g", "G"):
                        f_spec = fmt[i + 1 : j]
                        prec = 6
                        if "." in f_spec:
                            p_str = "".join(ch for ch in f_spec.split(".", 1)[1] if ch.isdigit())
                            if p_str:
                                prec = int(p_str)
                        mode_map = {"f": 0, "e": 1, "g": 2, "E": 3, "G": 4, "F": 5}
                        f_mode = mode_map[spec]
                        self.pre.append(f"_ := _zc_flat_fmt_f64(&{fb}, f64({av}), {prec}i64, {f_mode}i32)")
                    elif spec == "p":
                        self._emit_fmt_ptr(fb, av)
                    elif spec == "c":
                        self.pre.append(f"_ := fmt_push_byte(&{fb}, u8({av}))")
                    elif spec == "s":
                        sa = self._coerce(av, at, "u32")
                        sl = self.L.fresh("_slen")
                        si = self.L.fresh("_si")
                        self.pre.append(f"{sl}: u64 := _zc_flat_strlen({self.m_arg}, {sa})")
                        self.pre.append(f"for {si} in 0u64..{sl} {{ _ := fmt_push_byte(&{fb}, mmu_ld_u8({sa} +% u32({si}))) }}")
                i = j + 1
            else:
                lit_buf.append(fmt[i])
                i += 1
        _flush()

    def _emit_fmt_ptr(self, fb: str, av: str) -> None:
        # Flat mode has no 64-bit host addresses; format the u32 MMU offset deterministically as "(nil)" or "0x<hex>".
        pv = self.L.fresh("_pv")
        self.pre.append(f"{pv}: u64 := u64({av})")
        self.pre.append(
            f"if {pv} == 0u64 {{ _ := fmt_push_byte(&{fb}, 40u8); _ := fmt_push_byte(&{fb}, 110u8); _ := fmt_push_byte(&{fb}, 105u8); _ := fmt_push_byte(&{fb}, 108u8); _ := fmt_push_byte(&{fb}, 41u8) }} "
            f"else {{ _ := fmt_push_byte(&{fb}, 48u8); _ := fmt_push_byte(&{fb}, 120u8); _ := fmt_push_hex(&{fb}, {pv}, 1i64) }}"
        )

    def _get_fn_fmt_buf(self) -> str:
        if self._fn_fmt_buf is None:
            self._fn_fmt_buf = self.L.fresh("_fb")
        return self._fn_fmt_buf

    def _emit_printf(self, fmt: str, args: Sequence[CExpr]) -> Tuple[str, str]:
        fb = self._get_fn_fmt_buf()
        self.pre.append(f"fmt_reset(&{fb})")
        self._append_printf_to_buf(fb, fmt, args)
        self.pre.append(f"_ := stdout_write({fb}.data[0..{fb}.len])")
        return "0i32", "i32"

    def _emit_sprintf(self, dst_expr: CExpr, max_expr: Optional[CExpr], fmt: str, args: Sequence[CExpr]) -> Tuple[str, str]:
        dv, dt = self._emit_expr(dst_expr)
        daddr = self._coerce(dv, dt, "u32")
        # Fast path: direct u8[24] formatting for pure single-integer format strings (avoids 8 KiB FmtBuf!)
        if len(args) == 1 and fmt in (
            "%d", "%i", "%ld", "%lld", "%u", "%lu", "%llu",
            "%x", "%lx", "%llx", "%X", "%lX", "%llX",
        ):
            av, at = self._emit_expr(args[0])
            lim = "u64(4096i32)"
            if max_expr is not None:
                mv, mt = self._emit_expr(max_expr)
                lim = self._coerce(mv, mt, "u64")
            ib = self.L.fresh("_ib")
            il = self.L.fresh("_il")
            ii = self.L.fresh("_ii")
            iv = self.L.fresh("_iv")
            icp = self.L.fresh("_icp")
            self.pre.append(f"{ib}: u8[24] := uninit")
            self.pre.append(f"{il}: u32 := 0u32")
            if fmt in ("%d", "%i", "%ld", "%lld"):
                in_neg = self.L.fresh("_ineg")
                self.pre.append(f"{in_neg}: bool := i64({av}) < 0i64")
                self.pre.append(f"{iv}: u64 := {in_neg} ? (0u64 -% u64(i64({av}))) : u64(i64({av}))")
                self.pre.append(f"if {iv} == 0u64 {{ {ib}[0] = 48u8; {il} = 1u32 }} else {{ for _k in 0..24 {{ if {iv} == 0u64 {{ stop }} {ib}[{il}] = u8(48u64 + ({iv} % 10u64)); {iv} = {iv} / 10u64; {il} = {il} +% 1u32 }} }}")
                self.pre.append(f"if {in_neg} {{ {ib}[{il}] = 45u8; {il} = {il} +% 1u32 }}")
            elif fmt in ("%u", "%lu", "%llu"):
                self.pre.append(f"{iv}: u64 := u64({av})")
                self.pre.append(f"if {iv} == 0u64 {{ {ib}[0] = 48u8; {il} = 1u32 }} else {{ for _k in 0..24 {{ if {iv} == 0u64 {{ stop }} {ib}[{il}] = u8(48u64 + ({iv} % 10u64)); {iv} = {iv} / 10u64; {il} = {il} +% 1u32 }} }}")
            else:
                alpha_hi = "55u64" if fmt.endswith("X") else "87u64"
                dig = self.L.fresh("_dig")
                self.pre.append(f"{iv}: u64 := u64({av})")
                self.pre.append(f"if {iv} == 0u64 {{ {ib}[0] = 48u8; {il} = 1u32 }} else {{ for _k in 0..24 {{ if {iv} == 0u64 {{ stop }} {dig}: u64 := {iv} & 15u64; {ib}[{il}] = u8(({dig} < 10u64) ? (48u64 + {dig}) : ({alpha_hi} + {dig})); {iv} = {iv} >> 4u64; {il} = {il} +% 1u32 }} }}")
            self.pre.append(f"{icp}: u64 := ({lim} > 0u64) ? ((u64({il}) < ({lim} -% 1u64)) ? u64({il}) : ({lim} -% 1u64)) : 0u64")
            self.pre.append(f"for {ii} in 0u64..{icp} {{ mmu_st_u8({daddr} +% u32({ii}), {ib}[{il} -% 1u32 -% u32({ii})]) }}")
            self.pre.append(f"if {lim} > 0u64 {{ mmu_st_u8({daddr} +% u32({icp}), 0u8) }}")
            return f"i32({il})", "i32"
        fb = self._get_fn_fmt_buf()
        self.pre.append(f"fmt_reset(&{fb})")
        i = 0
        arg_idx = 0
        lit_buf: List[str] = []

        def _flush() -> None:
            if lit_buf:
                txt = "".join(lit_buf).replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
                self.pre.append(f'_ := fmt_push_bytes(&{fb}, b"{txt}")')
                lit_buf.clear()

        while i < len(fmt):
            if fmt[i] == "%" and i + 1 < len(fmt):
                _flush()
                j = i + 1
                while j < len(fmt) and fmt[j] in "0123456789.-+hlLz*":
                    if fmt[j] == "*" and arg_idx < len(args):
                        _w, _ = self._emit_expr(args[arg_idx])
                        arg_idx += 1
                    j += 1
                spec = fmt[j] if j < len(fmt) else ""
                if spec == "%":
                    lit_buf.append("%")
                    i = j + 1
                    continue
                if arg_idx < len(args):
                    av, at = self._emit_expr(args[arg_idx])
                    arg_idx += 1
                    if spec in ("d", "i"):
                        self.pre.append(f"_ := fmt_push_i64(&{fb}, i64({av}))")
                    elif spec == "u":
                        self.pre.append(f"_ := fmt_push_u64(&{fb}, u64({av}))")
                    elif spec in ("x", "X"):
                        width_s = "".join(ch for ch in fmt[i + 1 : j] if ch.isdigit())
                        min_d = int(width_s) if width_s else 1
                        if spec == "X":
                            hx0 = self.L.fresh("_hx0")
                            hxi = self.L.fresh("_hxi")
                            self.pre.append(f"{hx0}: i64 := {fb}.len")
                            self.pre.append(f"_ := fmt_push_hex(&{fb}, u64({av}), {min_d}i64)")
                            self.pre.append(f"for {hxi} in {hx0}..{fb}.len {{ if {fb}.data[{hxi}] >= 97u8 && {fb}.data[{hxi}] <= 102u8 {{ {fb}.data[{hxi}] = {fb}.data[{hxi}] - 32u8 }} }}")
                        else:
                            self.pre.append(f"_ := fmt_push_hex(&{fb}, u64({av}), {min_d}i64)")
                    elif spec in ("f", "F", "e", "E", "g", "G"):
                        f_spec = fmt[i + 1 : j]
                        prec = 6
                        if "." in f_spec:
                            p_str = "".join(ch for ch in f_spec.split(".", 1)[1] if ch.isdigit())
                            if p_str:
                                prec = int(p_str)
                        mode_map = {"f": 0, "e": 1, "g": 2, "E": 3, "G": 4, "F": 5}
                        f_mode = mode_map[spec]
                        self.pre.append(f"_ := _zc_flat_fmt_f64(&{fb}, f64({av}), {prec}i64, {f_mode}i32)")
                    elif spec == "p":
                        self._emit_fmt_ptr(fb, av)
                    elif spec == "c":
                        self.pre.append(f"_ := fmt_push_byte(&{fb}, u8({av}))")
                    elif spec == "s":
                        sa = self._coerce(av, at, "u32")
                        sl = self.L.fresh("_slen")
                        si = self.L.fresh("_si")
                        self.pre.append(f"{sl}: u64 := _zc_flat_strlen({self.m_arg}, {sa})")
                        self.pre.append(f"for {si} in 0u64..{sl} {{ _ := fmt_push_byte(&{fb}, mmu_ld_u8({sa} +% u32({si}))) }}")
                i = j + 1
            else:
                lit_buf.append(fmt[i])
                i += 1
        _flush()
        lim = "u64(4096i32)"
        if max_expr is not None:
            mv, mt = self._emit_expr(max_expr)
            lim = self._coerce(mv, mt, "u64")
        cp = self.L.fresh("_scp")
        ci = self.L.fresh("_sci")
        self.pre.append(f"{cp}: u64 := ({lim} > 0u64) ? ((u64({fb}.len) < ({lim} -% 1u64)) ? u64({fb}.len) : ({lim} -% 1u64)) : 0u64")
        self.pre.append(f"for {ci} in 0u64..{cp} {{ mmu_st_u8({daddr} +% u32({ci}), {fb}.data[{ci}]) }}")
        self.pre.append(f"if {lim} > 0u64 {{ mmu_st_u8({daddr} +% u32({cp}), 0u8) }}")
        return f"i32({fb}.len)", "i32"

    def _emit_sscanf(self, src_expr: CExpr, fmt: str, args: Sequence[CExpr]) -> Tuple[str, str]:
        sv, st = self._emit_expr(src_expr)
        pos = self.L.fresh("_ss_pos")
        ok = self.L.fresh("_ss_ok")
        cnt = self.L.fresh("_ss_cnt")
        self.pre.append(f"{pos}: u32 := {self._coerce(sv, st, 'u32')}")
        self.pre.append(f"{ok}: bool := true")
        self.pre.append(f"{cnt}: i32 := 0i32")
        i = 0
        arg_idx = 0
        while i < len(fmt):
            ch = fmt[i]
            if ch.isspace():
                lp = self.L.fresh("_ss_ws")
                self.pre.append(f"if {ok} {{ for {lp} in 0..4096 {{ _ch: u8 := mmu_ld_u8({pos}); if _ch != 32u8 && _ch != 9u8 && _ch != 10u8 && _ch != 13u8 {{ stop }} {pos} = {pos} +% 1u32 }} }}")
                while i < len(fmt) and fmt[i].isspace():
                    i += 1
                continue
            if ch != "%":
                self.pre.append(f"if {ok} {{ if mmu_ld_u8({pos}) == {ord(ch)}u8 {{ {pos} = {pos} +% 1u32 }} else {{ {ok} = false }} }}")
                i += 1
                continue
            j = i + 1
            width_s = ""
            while j < len(fmt) and fmt[j].isdigit():
                width_s += fmt[j]
                j += 1
            is_long = False
            while j < len(fmt) and fmt[j] in ("l", "h", "z"):
                if fmt[j] == "l":
                    is_long = True
                j += 1
            spec = fmt[j] if j < len(fmt) else ""
            if spec == "%":
                self.pre.append(f"if {ok} {{ if mmu_ld_u8({pos}) == 37u8 {{ {pos} = {pos} +% 1u32 }} else {{ {ok} = false }} }}")
                i = j + 1
                continue
            max_w = int(width_s) if width_s else 64
            if arg_idx < len(args):
                dv, dt = self._emit_expr(args[arg_idx])
                daddr = self._coerce(dv, dt, "u32")
                arg_idx += 1
                if spec in ("d", "i", "u", "x", "X"):
                    base = 16 if spec in ("x", "X") else 10
                    lp = self.L.fresh("_ss_ws2")
                    acc = self.L.fresh("_ss_acc")
                    neg = self.L.fresh("_ss_neg")
                    digs = self.L.fresh("_ss_dig")
                    k = self.L.fresh("_ss_k")
                    self.pre.append(f"if {ok} {{")
                    self.pre.append(f"    for {lp} in 0..4096 {{ _ch: u8 := mmu_ld_u8({pos}); if _ch != 32u8 && _ch != 9u8 && _ch != 10u8 && _ch != 13u8 {{ stop }} {pos} = {pos} +% 1u32 }}")
                    self.pre.append(f"    {neg}: bool := false")
                    self.pre.append(f"    if mmu_ld_u8({pos}) == 45u8 {{ {neg} = true; {pos} = {pos} +% 1u32 }} else if mmu_ld_u8({pos}) == 43u8 {{ {pos} = {pos} +% 1u32 }}")
                    if base == 16:
                        self.pre.append(f"    if mmu_ld_u8({pos}) == 48u8 && (mmu_ld_u8({pos} +% 1u32) == 120u8 || mmu_ld_u8({pos} +% 1u32) == 88u8) {{ {pos} = {pos} +% 2u32 }}")
                    self.pre.append(f"    {acc}: u64 := 0u64")
                    self.pre.append(f"    {digs}: i32 := 0i32")
                    self.pre.append(f"    for {k} in 0..{max_w} {{")
                    self.pre.append(f"        _c: u8 := mmu_ld_u8({pos})")
                    self.pre.append(f"        _d: u64 := 255u64")
                    self.pre.append(f"        if _c >= 48u8 && _c <= 57u8 {{ _d = u64(_c - 48u8) }}")
                    if base == 16:
                        self.pre.append(f"        else if _c >= 97u8 && _c <= 102u8 {{ _d = u64(_c - 87u8) }}")
                        self.pre.append(f"        else if _c >= 65u8 && _c <= 70u8 {{ _d = u64(_c - 55u8) }}")
                    self.pre.append(f"        if _d >= {base}u64 {{ stop }}")
                    self.pre.append(f"        {acc} = {acc} * {base}u64 + _d")
                    self.pre.append(f"        {digs} = {digs} + 1i32")
                    self.pre.append(f"        {pos} = {pos} +% 1u32")
                    self.pre.append(f"    }}")
                    self.pre.append(f"    if {digs} == 0i32 {{ {ok} = false }} else {{")
                    if is_long:
                        if spec in ("u", "x", "X"):
                            self.pre.append(f"        mmu_st_u64({daddr}, {acc})")
                        else:
                            self.pre.append(f"        mmu_st_u64({daddr}, u64(({neg}) ? (-i64({acc})) : i64({acc})))")
                    else:
                        if spec in ("u", "x", "X"):
                            self.pre.append(f"        mmu_st_u32({daddr}, u32({acc}))")
                        else:
                            self.pre.append(f"        mmu_st_u32({daddr}, u32(({neg}) ? (-i32({acc})) : i32({acc})))")
                    self.pre.append(f"        {cnt} = {cnt} + 1i32")
                    self.pre.append(f"    }}")
                    self.pre.append(f"}}")
                elif spec == "c":
                    self.pre.append(f"if {ok} {{ if mmu_ld_u8({pos}) == 0u8 {{ {ok} = false }} else {{ mmu_st_u8({daddr}, mmu_ld_u8({pos})); {pos} = {pos} +% 1u32; {cnt} = {cnt} + 1i32 }} }}")
                elif spec in ("f", "F", "e", "E", "g", "G", "a", "A"):
                    sp0 = self.L.fresh("_ss_sp")
                    ep = self.L.fresh("_ss_ep")
                    fv = self.L.fresh("_ss_fv")
                    np = self.L.fresh("_ss_np")
                    self.pre.append(f"if {ok} {{")
                    self.pre.append(f"    {sp0}: u32 := _m.sp")
                    self.pre.append(f"    {ep}: u32 := _zc_flat_alloca({self.m_arg}, 4u32, 4u32)")
                    self.pre.append(f"    {fv}: f64 := _zc_flat_strtod({self.m_arg}, {pos}, {ep})")
                    self.pre.append(f"    {np}: u32 := mmu_ld_u32({ep})")
                    self.pre.append(f"    _m.sp = {sp0}")
                    self.pre.append(f"    if {np} == {pos} {{ {ok} = false }} else {{")
                    if is_long:
                        self.pre.append(f"        mmu_st_f64({daddr}, {fv})")
                    else:
                        self.pre.append(f"        mmu_st_f32({daddr}, f32({fv}))")
                    self.pre.append(f"        {pos} = {np}")
                    self.pre.append(f"        {cnt} = {cnt} + 1i32")
                    self.pre.append(f"    }}")
                    self.pre.append(f"}}")
                elif spec == "s":
                    lp = self.L.fresh("_ss_ws3")
                    k = self.L.fresh("_ss_sk")
                    slen = self.L.fresh("_ss_sl")
                    self.pre.append(f"if {ok} {{")
                    self.pre.append(f"    for {lp} in 0..4096 {{ _ch: u8 := mmu_ld_u8({pos}); if _ch != 32u8 && _ch != 9u8 && _ch != 10u8 && _ch != 13u8 {{ stop }} {pos} = {pos} +% 1u32 }}")
                    self.pre.append(f"    {slen}: u32 := 0u32")
                    self.pre.append(f"    for {k} in 0..{max_w} {{")
                    self.pre.append(f"        _c: u8 := mmu_ld_u8({pos})")
                    self.pre.append(f"        if _c == 0u8 || _c == 32u8 || _c == 9u8 || _c == 10u8 || _c == 13u8 {{ stop }}")
                    self.pre.append(f"        mmu_st_u8({daddr} +% {slen}, _c)")
                    self.pre.append(f"        {slen} = {slen} +% 1u32")
                    self.pre.append(f"        {pos} = {pos} +% 1u32")
                    self.pre.append(f"    }}")
                    self.pre.append(f"    if {slen} == 0u32 {{ {ok} = false }} else {{ mmu_st_u8({daddr} +% {slen}, 0u8); {cnt} = {cnt} + 1i32 }}")
                    self.pre.append(f"}}")
                else:
                    self.pre.append(f"{ok} = false")
            i = j + 1
        return cnt, "i32"


_IDENT_SCAN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_PRESERVED_STATIC_PREFIXES = (
    "__kstrtab_",
    "__ksymtab_",
    "___ksymtab",
    "__UNIQUE_ID_",
    "__initcall_",
    "__exitcall_",
    "__kprobe_blacklist",
    "_kprobe_blacklist",
    "__setup_",
    "__param_",
)
_PRESERVED_ATTR_TOKENS = ("used", "section", "alias", "constructor", "destructor")


def _is_preserved_static_decl(decl: Any) -> bool:
    """Return True if a static function or global must be kept as a linker/ABI root."""
    if getattr(decl, "link_section", ""):
        return True
    if getattr(decl, "is_used", False):
        return True
    if getattr(decl, "is_constructor", False) or getattr(decl, "is_destructor", False):
        return True
    if getattr(decl, "alias", ""):
        return True
    name = getattr(decl, "name", "") or ""
    if any(name.startswith(pfx) for pfx in _PRESERVED_STATIC_PREFIXES):
        return True
    for attr in getattr(decl, "attrs", ()) or ():
        attr_l = str(attr).lower()
        if any(tok in attr_l for tok in _PRESERVED_ATTR_TOKENS):
            return True
    return False


def prune_dead_static_inlines_with_stats(
    unit: CLiftUnit,
    *,
    keep_names: Optional[Set[str]] = None,
) -> Tuple[CLiftUnit, Dict[str, int]]:
    """Conservative C11 Mark-and-Sweep AST tree-shaker.

    Roots:
    - All non-static functions and globals (plus `main`).
    - All static symbols with `used`, `section`, `alias`, `constructor`, or `destructor`
      (and Linux kernel export/kprobe/initcall table prefixes).
    - Any symbol referenced in file-level asm (when present on `unit`).
    - Any name in `keep_names`.

    Transitive closure:
    - Calls, address-taken callbacks, struct/global initializers, types/enums/typedefs,
      and inline-asm operand identifiers.
    """
    extra_keep = set(keep_names) if keep_names else set()

    funcs_by_name: Dict[str, List[CFuncDecl]] = {}
    for fn in unit.functions:
        funcs_by_name.setdefault(fn.name, []).append(fn)

    globals_by_name: Dict[str, List[CGlobalVar]] = {}
    for gv in unit.globals:
        globals_by_name.setdefault(gv.name, []).append(gv)

    structs_by_name: Dict[str, List[CStructDecl]] = {}
    for sd in unit.structs:
        structs_by_name.setdefault(sd.name, []).append(sd)

    unions_by_name: Dict[str, List[CUnionDecl]] = {}
    for ud in unit.unions:
        unions_by_name.setdefault(ud.name, []).append(ud)

    enums_by_name: Dict[str, List[CEnumDecl]] = {}
    enum_item_to_enum: Dict[str, List[str]] = {}
    for ed in unit.enums:
        enums_by_name.setdefault(ed.name, []).append(ed)
        for item in ed.items:
            enum_item_to_enum.setdefault(item.name, []).append(ed.name)

    typedefs_by_name: Dict[str, List[Any]] = {}
    for td in unit.typedefs:
        typedefs_by_name.setdefault(td.name, []).append(td)

    marked_funcs: Set[str] = set()
    marked_globals: Set[str] = set()
    marked_structs: Set[str] = set()
    marked_unions: Set[str] = set()
    marked_enums: Set[str] = set()
    marked_typedefs: Set[str] = set()

    func_work: List[str] = []
    global_work: List[str] = []
    struct_work: List[str] = []
    union_work: List[str] = []
    enum_work: List[str] = []
    typedef_work: List[str] = []

    def _mark_func(name: str) -> None:
        if name in funcs_by_name and name not in marked_funcs:
            marked_funcs.add(name)
            func_work.append(name)

    def _mark_global(name: str) -> None:
        if name in globals_by_name and name not in marked_globals:
            marked_globals.add(name)
            global_work.append(name)

    def _mark_struct(name: str) -> None:
        if name in structs_by_name and name not in marked_structs:
            marked_structs.add(name)
            struct_work.append(name)

    def _mark_union(name: str) -> None:
        if name in unions_by_name and name not in marked_unions:
            marked_unions.add(name)
            union_work.append(name)

    def _mark_enum(name: str) -> None:
        if name in enums_by_name and name not in marked_enums:
            marked_enums.add(name)
            enum_work.append(name)

    def _mark_typedef(name: str) -> None:
        if name in typedefs_by_name and name not in marked_typedefs:
            marked_typedefs.add(name)
            typedef_work.append(name)

    def _mark_ident(name: str) -> None:
        if not name:
            return
        _mark_func(name)
        _mark_global(name)
        if name in enum_item_to_enum:
            for en_name in enum_item_to_enum[name]:
                _mark_enum(en_name)
        _mark_typedef(name)

    def _mark_type(ty: Optional[CType]) -> None:
        if ty is None:
            return
        if ty.kind == "struct" and ty.name:
            _mark_struct(ty.name)
        elif ty.kind == "union" and ty.name:
            _mark_union(ty.name)
        elif ty.kind == "enum" and ty.name:
            _mark_enum(ty.name)
        if ty.name and ty.name in typedefs_by_name:
            _mark_typedef(ty.name)
        if ty.c_name:
            for tok in _IDENT_SCAN_RE.findall(ty.c_name):
                if tok in typedefs_by_name:
                    _mark_typedef(tok)
                if tok in structs_by_name and ty.kind == "struct":
                    _mark_struct(tok)
                if tok in unions_by_name and ty.kind == "union":
                    _mark_union(tok)
                if tok in enums_by_name and ty.kind == "enum":
                    _mark_enum(tok)
        for f in ty.inline_fields:
            _mark_type(f.type)
        for p in ty.params:
            _mark_type(p)
        if ty.ret is not None:
            _mark_type(ty.ret)
        if ty.typeof_expr is not None:
            _mark_expr(ty.typeof_expr)

    def _mark_expr(expr: Optional[CExpr]) -> None:
        if expr is None:
            return
        stack: List[CExpr] = [expr]
        while stack:
            e = stack.pop()
            if isinstance(e, CIdent):
                _mark_ident(e.name)
            elif isinstance(e, CUnaryOp):
                stack.append(e.operand)
            elif isinstance(e, CBinOp):
                stack.append(e.left)
                stack.append(e.right)
            elif isinstance(e, CAssign):
                stack.append(e.target)
                stack.append(e.value)
            elif isinstance(e, CCast):
                _mark_type(e.target_type)
                stack.append(e.expr)
            elif isinstance(e, CCall):
                stack.append(e.callee)
                stack.extend(e.args)
            elif isinstance(e, CMember):
                stack.append(e.base)
            elif isinstance(e, CIndex):
                stack.append(e.base)
                stack.append(e.index)
            elif isinstance(e, CTernary):
                stack.append(e.cond)
                stack.append(e.then_expr)
                stack.append(e.else_expr)
            elif isinstance(e, CComma):
                stack.extend(e.exprs)
            elif isinstance(e, CInitList):
                if e.target_type is not None:
                    _mark_type(e.target_type)
                stack.extend(e.items)
            elif isinstance(e, (CSizeof, CAlignof)):
                if e.target_type is not None:
                    _mark_type(e.target_type)
                if e.expr is not None:
                    stack.append(e.expr)
            elif isinstance(e, COffsetof):
                _mark_type(e.target_type)
            elif isinstance(e, CBuiltinTypesCompatible):
                _mark_type(e.type_a)
                _mark_type(e.type_b)
            elif isinstance(e, CBuiltinChooseExpr):
                stack.append(e.cond)
                stack.append(e.then_expr)
                stack.append(e.else_expr)
            elif isinstance(e, CStmtExpr):
                _mark_stmt(e.block)

    def _mark_stmt(stmt: Optional[CStmt]) -> None:
        for st in _walk_stmts(stmt):
            if isinstance(st, CVarDecl):
                _mark_type(st.type)
                _mark_expr(st.init)
            elif isinstance(st, CExprStmt):
                _mark_expr(st.expr)
            elif isinstance(st, CReturn):
                _mark_expr(st.value)
            elif isinstance(st, CIf):
                _mark_expr(st.cond)
            elif isinstance(st, (CWhile, CDoWhile)):
                _mark_expr(st.cond)
            elif isinstance(st, CFor):
                if isinstance(st.init, CExpr):
                    _mark_expr(st.init)
                _mark_expr(st.cond)
                _mark_expr(st.step)
            elif isinstance(st, CSwitch):
                _mark_expr(st.expr)
                for c in st.cases:
                    if c.value is not None:
                        _mark_expr(c.value)
            elif isinstance(st, CGotoExpr):
                _mark_expr(st.target)
            elif isinstance(st, CAsmStmt):
                for tok in _IDENT_SCAN_RE.findall(st.raw_body or ""):
                    _mark_ident(tok)
                for tok in _IDENT_SCAN_RE.findall(st.template or ""):
                    _mark_ident(tok)

    # Seed roots
    for fn in unit.functions:
        if not fn.is_static or fn.name == "main" or fn.name in extra_keep or _is_preserved_static_decl(fn):
            _mark_func(fn.name)
    for gv in unit.globals:
        if not gv.is_static or gv.name in extra_keep or _is_preserved_static_decl(gv):
            _mark_global(gv.name)
    for nm in extra_keep:
        _mark_ident(nm)
    for file_asm in getattr(unit, "file_asms", ()) or ():
        txt = file_asm if isinstance(file_asm, str) else f"{getattr(file_asm, 'template', '')} {getattr(file_asm, 'raw_body', '')}"
        for tok in _IDENT_SCAN_RE.findall(txt):
            _mark_ident(tok)
            if tok in structs_by_name:
                _mark_struct(tok)
            if tok in unions_by_name:
                _mark_union(tok)
            if tok in enums_by_name:
                _mark_enum(tok)

    # Transitive closure
    while func_work or global_work or struct_work or union_work or enum_work or typedef_work:
        while func_work:
            fn_name = func_work.pop()
            for fn in funcs_by_name[fn_name]:
                _mark_type(fn.ret_type)
                for p in fn.params:
                    _mark_type(p.type)
                if fn.body is not None:
                    _mark_stmt(fn.body)
        while global_work:
            gv_name = global_work.pop()
            for gv in globals_by_name[gv_name]:
                _mark_type(gv.type)
                if gv.init is not None:
                    _mark_expr(gv.init)
        while struct_work:
            st_name = struct_work.pop()
            for sd in structs_by_name[st_name]:
                for f in sd.fields:
                    _mark_type(f.type)
        while union_work:
            un_name = union_work.pop()
            for ud in unions_by_name[un_name]:
                for f in ud.fields:
                    _mark_type(f.type)
        while enum_work:
            en_name = enum_work.pop()
            for ed in enums_by_name[en_name]:
                for item in ed.items:
                    if item.value is not None:
                        _mark_expr(item.value)
        while typedef_work:
            td_name = typedef_work.pop()
            for td in typedefs_by_name[td_name]:
                _mark_type(td.target)

    # Sweep preserving original order
    kept_funcs = tuple(fn for fn in unit.functions if fn.name in marked_funcs)
    kept_globals = tuple(gv for gv in unit.globals if gv.name in marked_globals)
    kept_structs = tuple(sd for sd in unit.structs if sd.name in marked_structs)
    kept_unions = tuple(ud for ud in unit.unions if ud.name in marked_unions)
    kept_enums = tuple(ed for ed in unit.enums if ed.name in marked_enums)
    kept_typedefs = tuple(td for td in unit.typedefs if td.name in marked_typedefs)

    pruned = CLiftUnit(
        filename=unit.filename,
        includes=unit.includes,
        macro_consts=unit.macro_consts,
        fn_macros=unit.fn_macros,
        typedefs=kept_typedefs,
        enums=kept_enums,
        structs=kept_structs,
        unions=kept_unions,
        globals=kept_globals,
        functions=kept_funcs,
        plain_char_unsigned=unit.plain_char_unsigned,
    )
    stats: Dict[str, int] = {
        "funcs_before": len(unit.functions),
        "funcs_after": len(kept_funcs),
        "funcs_pruned": len(unit.functions) - len(kept_funcs),
        "globals_before": len(unit.globals),
        "globals_after": len(kept_globals),
        "globals_pruned": len(unit.globals) - len(kept_globals),
        "structs_before": len(unit.structs),
        "structs_after": len(kept_structs),
        "unions_before": len(unit.unions),
        "unions_after": len(kept_unions),
        "enums_before": len(unit.enums),
        "enums_after": len(kept_enums),
        "typedefs_before": len(unit.typedefs),
        "typedefs_after": len(kept_typedefs),
    }
    return pruned, stats


def prune_dead_static_inlines(
    unit: CLiftUnit,
    *,
    keep_names: Optional[Set[str]] = None,
) -> CLiftUnit:
    """Conservative C11 Mark-and-Sweep AST tree-shaker (drops unreachable static inlines/types)."""
    pruned, _stats = prune_dead_static_inlines_with_stats(unit, keep_names=keep_names)
    return pruned


def lift_c_flat_source(
    source: str,
    *,
    filename: str = "<input>",
    preprocess: bool = False,
    dialect_paths: Optional[Sequence[str]] = None,
    extern_mode: str = "strict",
    abi: str = "flat32",
    prune: bool = False,
) -> str:
    if abi == "native64":
        from zclang.c_lift_native64 import lift_c_native64_source
        return lift_c_native64_source(source, filename=filename, emit="zc", prune=True)
    unit = parse_c_source(source, filename=filename)
    if prune:
        unit = prune_dead_static_inlines(unit)
    return FlatLifter(unit, dialect_paths=dialect_paths, extern_mode=extern_mode).lift()


def lift_c_flat_file(
    path: str,
    *,
    preprocess: bool = True,
    defines: Sequence[str] = (),
    include_dirs: Sequence[str] = (),
    dialect_paths: Optional[Sequence[str]] = None,
    extern_mode: str = "strict",
    abi: str = "flat32",
    prune: bool = False,
) -> str:
    if abi == "native64":
        from zclang.c_lift_native64 import lift_c_native64_file
        return lift_c_native64_file(
            path,
            preprocess=preprocess,
            defines=defines,
            include_dirs=include_dirs,
            emit="zc",
            prune=True,
        )
    unit = parse_c_file(path, preprocess=preprocess, defines=defines, include_dirs=include_dirs)
    if prune:
        unit = prune_dead_static_inlines(unit)
    return FlatLifter(unit, dialect_paths=dialect_paths, extern_mode=extern_mode).lift()


def lift_c_flat_units(
    units: Sequence[CLiftUnit],
    extern_mode: str = "abi",
    dialect_paths: Optional[Sequence[str]] = None,
    abi: str = "flat32",
    prune: bool = False,
) -> str:
    merged = _merge_c_units(units)
    if abi == "native64":
        from zclang.c_lift_native64 import lift_c_native64_unit
        return lift_c_native64_unit(merged, emit="zc", prune=True)
    if prune:
        merged = prune_dead_static_inlines(merged)
    return FlatLifter(merged, dialect_paths=dialect_paths, extern_mode=extern_mode).lift()
