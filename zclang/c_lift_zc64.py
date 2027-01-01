"""Type-directed C -> ZC translation for `--abi=native64 --format zc`.

The output keeps the C ABI (same symbol names, raw pointers, C function pointers),
so a translated file can replace the original object file. Every function body is
one `raw { ... }` block: the translation is faithful, it does not make the C safer.

Fail-closed: any construct without an exact translation raises `ZC64Error`, and no
function with a body is ever left out of the output.

Conventions:
  * pointer struct fields are stored as `u64` (ZC forbids raw pointers in structs);
  * a local struct lives in a `u64[N]` buffer and is used through a pointer;
  * C loops become `for _ in 0u64..U64_MAX` with an explicit `stop`.
"""

from __future__ import annotations

from dataclasses import dataclass, fields, is_dataclass
import re
from typing import Dict, List, Optional, Set, Tuple

from zclang.c_lift_native64 import _extract_kernel_directives
from zclang.c_lift_ast import (
    CAssign, CBinOp, CBlock, CBreak, CCall, CCast, CCharLit, CComma, CContinue,
    CDoWhile, CEmptyStmt, CExpr, CExprStmt, CFor, CFuncDecl, CIdent, CIf, CIndex,
    CInitList, CIntLit, CLiftUnit, CMember, CReturn, CStmt, CTernary, CType,
    CUnaryOp, CVarDecl, CWhile,
)

FOREVER = "0u64..18446744073709551615u64"

_INT_BITS = {
    "i8": (8, True), "u8": (8, False), "i16": (16, True), "u16": (16, False),
    "i32": (32, True), "u32": (32, False), "i64": (64, True), "u64": (64, False),
}

_ZC_RESERVED = frozenset(
    "enum struct fn pub extern import let mut own erased shared if else while for in "
    "match return break continue impl const parallel region vararray chan true false "
    "as bool unit ptr void cstr and or not switch stop next cold hot packed pipe none "
    "raw comptime cimport csource link contract flags uninit table phase view type "
    "defer guard with try stack incremental opaque soa par".split()
)


class ZC64Error(NotImplementedError):
    """A C construct that has no exact ZC translation yet."""


@dataclass(frozen=True)
class Ty:
    """`int` / `bool` / `void` / `struct` / `fn`, plus pointer depth."""

    base: str
    ptr: int = 0
    const: bool = False
    name: str = ""
    params: Tuple["Ty", ...] = ()
    ret: Optional["Ty"] = None

    @property
    def is_int(self) -> bool:
        return self.ptr == 0 and self.base in _INT_BITS

    @property
    def is_fnptr(self) -> bool:
        return self.base == "fn"

    @property
    def is_address(self) -> bool:
        return self.ptr > 0 or self.is_fnptr

    def zc(self) -> str:
        if self.is_fnptr:
            if self.ptr != 1:
                raise ZC64Error("pointer to function pointer is not supported")
            ps = ", ".join(p.zc() for p in self.params)
            ret = "" if self.ret is None or self.ret.base == "void" and not self.ret.ptr else f" -> {self.ret.zc()}"
            return f"*fn({ps}){ret}"
        if self.base == "struct":
            core = self.name
        else:
            core = self.base
        if self.ptr:
            return f"{'const ' if self.const else ''}{'*' * self.ptr}{core}"
        return core

    def deref(self) -> "Ty":
        if not self.ptr or self.is_fnptr:
            raise ZC64Error(f"cannot dereference `{self.zc()}`")
        return Ty(self.base, self.ptr - 1, self.const if self.ptr > 1 else False, self.name)


INT = Ty("i32")
U64 = Ty("u64")
BOOL = Ty("bool")
VOID = Ty("void")


def _from_ctype(ct: CType) -> Ty:
    if ct.array_dims:
        raise ZC64Error("array types are not supported yet")
    if ct.kind == "fn_ptr" or ct.params or ct.ret is not None:
        return Ty(
            "fn", max(ct.ptr_depth, 1),
            params=tuple(_from_ctype(p) for p in ct.params),
            ret=_from_ctype(ct.ret) if ct.ret is not None else VOID,
        )
    kind = {"usize": "u64", "isize": "i64"}.get(ct.kind, ct.kind)
    if kind == "struct":
        if not ct.name:
            raise ZC64Error("anonymous struct types are not supported")
        return Ty("struct", ct.ptr_depth, ct.is_const, ct.name)
    if kind not in _INT_BITS and kind not in ("bool", "void"):
        raise ZC64Error(f"C type kind `{ct.kind}` is not supported yet")
    return Ty(kind, ct.ptr_depth, ct.is_const)


def _walk(node):
    if isinstance(node, (tuple, list)):
        for item in node:
            yield from _walk(item)
        return
    if not isinstance(node, (CExpr, CStmt)) or not is_dataclass(node):
        return
    yield node
    for f in fields(node):
        yield from _walk(getattr(node, f.name))


def _ident(name: str) -> str:
    return name + "_" if name in _ZC_RESERVED else name


def _lit(value: int, ty: Ty) -> str:
    bits, signed = _INT_BITS[ty.base]
    value &= (1 << bits) - 1
    if signed and value >= 1 << (bits - 1):
        value -= 1 << bits
    return f"{value}{ty.base}"


def _promote(t: Ty) -> Ty:
    if t.base == "bool" or (t.is_int and _INT_BITS[t.base][0] < 32):
        return INT
    return t


def _common(a: Ty, b: Ty) -> Ty:
    """C usual arithmetic conversions for integer operands."""
    a, b = _promote(a), _promote(b)
    (wa, sa), (wb, sb) = _INT_BITS[a.base], _INT_BITS[b.base]
    if sa == sb:
        return a if wa >= wb else b
    s, u = (a, b) if sa else (b, a)
    return u if _INT_BITS[u.base][0] >= _INT_BITS[s.base][0] else s


class _Fn:
    """Translation state for one function."""

    def __init__(self, tr: "Translator", fn: CFuncDecl) -> None:
        self.tr = tr
        self.fn = fn
        self.ret = _from_ctype(fn.ret_type)
        self.scope: Dict[str, Ty] = {}
        self.struct_locals: Set[str] = set()
        self.pre: List[str] = []
        self.out: List[str] = []
        self.depth = 0

    def emit(self, line: str) -> None:
        self.out.append("    " * self.depth + line)

    def flush(self) -> None:
        for line in self.pre:
            self.emit(line)
        self.pre = []

    # -- conversions ---------------------------------------------------

    def cast(self, s: str, src: Ty, dst: Ty, literal: Optional[int] = None) -> str:
        if literal is not None and dst.is_int:
            return _lit(literal, dst)
        if src.zc() == dst.zc():
            return s
        if dst.base == "bool" and not dst.ptr:
            return self.truth(s, src)
        if dst.is_int:
            if src.base == "bool" and not src.ptr:
                return f"{dst.base}({s})"
            if src.is_address:
                addr = f"({s} as u64)"
                return addr if dst.base == "u64" else f"{dst.base}{addr}"
            return f"{dst.base}({s})"
        if dst.is_address:
            if literal is not None:
                return f"({_lit(literal, U64)} as {dst.zc()})"
            if src.is_int:
                return f"({self.cast(s, src, U64)} as {dst.zc()})"
            if src.is_address:
                if src.is_fnptr or dst.is_fnptr or (src.const and not dst.const):
                    return f"(({s} as u64) as {dst.zc()})"
                return f"({s} as {dst.zc()})"
        raise ZC64Error(f"no conversion from `{src.zc()}` to `{dst.zc()}` in `{self.fn.name}`")

    def truth(self, s: str, ty: Ty) -> str:
        if ty.base == "bool" and not ty.ptr:
            return s
        if ty.is_address:
            return f"(({s} as u64) != 0u64)"
        return f"({s} != {_lit(0, ty)})"

    def value(self, e: CExpr, dst: Ty) -> str:
        s, t, lit = self.expr(e)
        return self.cast(s, t, dst, lit)

    def cond(self, e: CExpr) -> str:
        if isinstance(e, CUnaryOp) and e.op == "!":
            return f"!({self.cond(e.operand)})"
        if isinstance(e, CBinOp) and e.op in ("&&", "||"):
            left = self.cond(e.left)
            return f"({left} {e.op} {self.guarded(e.right)})"
        s, t, _ = self.expr(e)
        return self.truth(s, t)

    def guarded(self, e: CExpr) -> str:
        """Right side of `&&` / `||`: hoisting a side effect would break short-circuit."""
        before = len(self.pre)
        s = self.cond(e)
        if len(self.pre) != before:
            raise ZC64Error(f"side effect in a short-circuit operand in `{self.fn.name}`")
        return s

    def branch(self, e: CExpr, dst: Ty) -> str:
        before = len(self.pre)
        s = self.value(e, dst)
        if len(self.pre) != before:
            raise ZC64Error(f"side effect in a `?:` branch in `{self.fn.name}`")
        return s

    # -- expressions: returns (zc, type, literal value or None) ---------

    def expr(self, e: CExpr) -> Tuple[str, Ty, Optional[int]]:
        if isinstance(e, CIntLit):
            ty = Ty("u64" if e.value > 0xFFFFFFFF or e.bit_width >= 64 else ("u32" if e.is_unsigned else "i32"))
            return _lit(e.value, ty), ty, e.value
        if isinstance(e, CCharLit):
            return _lit(e.value, INT), INT, e.value
        if isinstance(e, CIdent):
            if e.name in self.scope:
                ty = self.scope[e.name]
                return _ident(e.name), ty, None
            raise ZC64Error(f"`{e.name}` is not a local or a parameter in `{self.fn.name}` (globals are not supported yet)")
        if isinstance(e, CBinOp):
            return self.binop(e)
        if isinstance(e, CUnaryOp):
            return self.unary(e)
        if isinstance(e, CAssign):
            return self.assign(e), self.expr(e.target)[1], None
        if isinstance(e, CCast):
            if e.target_type.kind == "void" and not e.target_type.ptr_depth:
                s, _, _ = self.expr(e.expr)
                return s, VOID, None
            dst = _from_ctype(e.target_type)
            s, t, lit = self.expr(e.expr)
            if dst.is_int and lit is not None:
                return _lit(lit, dst), dst, lit
            if dst.is_address and lit is not None:
                return self.cast(s, t, dst, lit), dst, None
            return self.cast(s, t, dst), dst, None
        if isinstance(e, CCall):
            return self.call(e)
        if isinstance(e, CIndex):
            s, t = self.element(e.base, e.index)
            return f"raw_read({s})", t.deref(), None
        if isinstance(e, CMember):
            ptr, field_ty = self.member_base(e)
            read = f"raw_read({ptr}).{_ident(e.field)}"
            if field_ty.is_address:
                return f"({read} as {field_ty.zc()})", field_ty, None
            return read, field_ty, None
        if isinstance(e, CTernary):
            c = self.cond(e.cond)
            _, t1, l1 = self.peek(e.then_expr)
            _, t2, l2 = self.peek(e.else_expr)
            if t1.is_address:
                dst = t1
            elif t2.is_address:
                dst = t2
            else:
                dst = _common(t1, t2)
            return f"if {c} {{ {self.branch(e.then_expr, dst)} }} else {{ {self.branch(e.else_expr, dst)} }}", dst, None
        if isinstance(e, CComma):
            for sub in e.exprs[:-1]:
                self.effect(sub)
            return self.expr(e.exprs[-1])
        raise ZC64Error(f"unsupported C expression {type(e).__name__} in `{self.fn.name}`")

    def peek(self, e: CExpr) -> Tuple[str, Ty, Optional[int]]:
        saved = list(self.pre)
        result = self.expr(e)
        self.pre = saved
        return result

    def element(self, base: CExpr, index: CExpr) -> Tuple[str, Ty]:
        s, t, _ = self.expr(base)
        i, it, lit = self.expr(index)
        if not t.ptr or t.is_fnptr:
            raise ZC64Error(f"indexing a non-pointer in `{self.fn.name}`")
        off = self.cast(i, it, U64, lit)
        return f"ptr_add({s}, {off})", t

    def offset(self, s: str, t: Ty, off: str) -> str:
        """`pointer + off`, with GNU byte arithmetic on `void *`."""
        if t.base == "void" and t.ptr == 1:
            byte = Ty("u8", 1, t.const)
            return f"(ptr_add({self.cast(s, t, byte)}, {off}) as {t.zc()})"
        return f"ptr_add({s}, {off})"

    def binop(self, e: CBinOp) -> Tuple[str, Ty, Optional[int]]:
        op = e.op
        if op in ("&&", "||"):
            left = self.cond(e.left)
            return f"({left} {op} {self.guarded(e.right)})", BOOL, None
        ls, lt, ll = self.expr(e.left)
        rs, rt, rl = self.expr(e.right)
        if op in ("==", "!=", "<", "<=", ">", ">="):
            if lt.is_address or rt.is_address:
                a = _lit(ll, U64) if ll is not None else self.cast(ls, lt, U64)
                b = _lit(rl, U64) if rl is not None else self.cast(rs, rt, U64)
            else:
                c = _common(lt, rt)
                a, b = self.cast(ls, lt, c, ll), self.cast(rs, rt, c, rl)
            return f"({a} {op} {b})", BOOL, None
        if lt.is_address or rt.is_address:
            if op == "+" and lt.ptr and not rt.is_address:
                return self.offset(ls, lt, self.cast(rs, rt, U64, rl)), lt, None
            if op == "-" and lt.ptr and not rt.is_address:
                return self.offset(ls, lt, f"(0u64 -% {self.cast(rs, rt, U64, rl)})"), lt, None
            raise ZC64Error(f"pointer operator `{op}` is not supported in `{self.fn.name}`")
        if op in ("<<", ">>"):
            c = _promote(lt)
            shift = self.cast(rs, rt, Ty("u32"), rl)
            return f"({self.cast(ls, lt, c, ll)} {op} {shift})", c, None
        c = _common(lt, rt)
        a, b = self.cast(ls, lt, c, ll), self.cast(rs, rt, c, rl)
        if op in ("+", "-", "*") and not _INT_BITS[c.base][1]:
            op += "%"
        elif op not in ("+", "-", "*", "/", "%", "&", "|", "^"):
            raise ZC64Error(f"operator `{op}` is not supported in `{self.fn.name}`")
        return f"({a} {op} {b})", c, None

    def unary(self, e: CUnaryOp) -> Tuple[str, Ty, Optional[int]]:
        if e.op in ("++", "--"):
            _, t, _ = self.peek(e.operand)
            name = None
            if e.is_postfix:
                name = self.tr.fresh("_old")
                s, _, _ = self.expr(e.operand)
                self.pre.append(f"{name} := {s}")
            one = CIntLit(value=1, raw="1")
            new = self.assign(CAssign(op="+=" if e.op == "++" else "-=", target=e.operand, value=one))
            return (name or new), t, None
        if e.op == "!":
            return f"!({self.cond(e.operand)})", BOOL, None
        if e.op == "&":
            if isinstance(e.operand, CIdent) and e.operand.name in self.struct_locals:
                return _ident(e.operand.name), Ty("struct", 1, False, self.scope[e.operand.name].name), None
            raise ZC64Error(f"address-of is only supported on local structs (in `{self.fn.name}`)")
        s, t, lit = self.expr(e.operand)
        if e.op == "*":
            return f"raw_read({s})", t.deref(), None
        t2 = _promote(t)
        v = self.cast(s, t, t2, lit)
        if e.op == "-":
            if _INT_BITS[t2.base][1]:
                return f"(-{v})", t2, None if lit is None else -lit
            return f"({_lit(0, t2)} -% {v})", t2, None if lit is None else -lit
        if e.op == "~":
            return f"(~{v})", t2, None
        if e.op == "+":
            return v, t2, lit
        raise ZC64Error(f"unary `{e.op}` is not supported in `{self.fn.name}`")

    def assign(self, e: CAssign) -> str:
        """Queue the store in `self.pre`; return the expression that reads the target back."""
        value: CExpr = e.value
        if e.op != "=":
            value = CBinOp(op=e.op[:-1], left=e.target, right=e.value)
        t = e.target
        if isinstance(t, CIdent):
            _, ty, _ = self.expr(t)
            v = self.value(value, ty)
            self.pre.append(f"{_ident(t.name)} = {v}")
            return _ident(t.name)
        if isinstance(t, CUnaryOp) and t.op == "*":
            ptr, pty, _ = self.expr(t.operand)
        elif isinstance(t, CIndex):
            s, pty = self.element(t.base, t.index)
            ptr = s
        else:
            raise ZC64Error(f"unsupported assignment target in `{self.fn.name}`")
        v = self.value(value, pty.deref())
        if "ptr_add" in ptr:
            tmp = self.tr.fresh("_p")
            self.pre.append(f"{tmp} := {ptr}")
            ptr = tmp
        self.pre.append(f"raw_write({ptr}, {v})")
        return f"raw_read({ptr})"

    def member_base(self, e: CMember) -> Tuple[str, Ty]:
        if e.is_arrow:
            s, t, _ = self.expr(e.base)
            if t.base != "struct" or t.ptr != 1:
                raise ZC64Error(f"`->` on a non struct pointer in `{self.fn.name}`")
            name = t.name
        elif isinstance(e.base, CIdent) and e.base.name in self.struct_locals:
            s, name = _ident(e.base.name), self.scope[e.base.name].name
        else:
            raise ZC64Error(f"unsupported member access in `{self.fn.name}`")
        struct_fields = self.tr.struct_fields(name)
        if e.field not in struct_fields:
            raise ZC64Error(f"unknown field `{name}.{e.field}`")
        return s, struct_fields[e.field]

    def call(self, e: CCall) -> Tuple[str, Ty, Optional[int]]:
        callee = e.callee
        if isinstance(callee, CIdent) and callee.name not in self.scope:
            if callee.name == "__builtin_expect" and len(e.args) == 2:
                return self.expr(e.args[0])
            target = self.tr.defined.get(callee.name)
            if target is None:
                raise ZC64Error(f"call to `{callee.name}`, which is not defined in this file, is not supported yet")
            params = [_from_ctype(p.type) for p in target.params]
            ret = _from_ctype(target.ret_type)
            head = _ident(callee.name)
        else:
            s, t, _ = self.expr(callee)
            if not t.is_fnptr:
                raise ZC64Error(f"call through a non function pointer in `{self.fn.name}`")
            params, ret = list(t.params), t.ret or VOID
            head = s if re.fullmatch(r"\w+", s) else f"({s})"
        if len(params) != len(e.args):
            raise ZC64Error(f"argument count mismatch calling `{head}`")
        args = ", ".join(self.value(a, p) for a, p in zip(e.args, params))
        return f"{head}({args})", ret, None

    # -- statements ------------------------------------------------------

    def effect(self, e: CExpr) -> None:
        """An expression evaluated for its side effects only."""
        if isinstance(e, CAssign):
            self.assign(e)
        elif isinstance(e, CUnaryOp) and e.op in ("++", "--"):
            one = CIntLit(value=1, raw="1")
            self.assign(CAssign(op="+=" if e.op == "++" else "-=", target=e.operand, value=one))
        elif isinstance(e, CComma):
            for sub in e.exprs:
                self.effect(sub)
        elif isinstance(e, CCall):
            s, _, _ = self.call(e)
            self.pre.append(s)
        elif isinstance(e, CCast) and e.target_type.kind == "void" and not e.target_type.ptr_depth:
            if isinstance(e.expr, CIdent):
                self.pre.append(f"_ := {self.expr(e.expr)[0]}")
            else:
                self.effect(e.expr)
        else:
            raise ZC64Error(f"unsupported expression statement {type(e).__name__} in `{self.fn.name}`")

    def block(self, st: CStmt) -> None:
        self.depth += 1
        outer = dict(self.scope)
        for sub in st.stmts if isinstance(st, CBlock) else (st,):
            self.stmt(sub)
        self.scope = outer
        self.depth -= 1

    def declare(self, st: CVarDecl) -> None:
        if st.is_static:
            raise ZC64Error(f"static local `{st.name}` in `{self.fn.name}` is not supported yet")
        ty = _from_ctype(st.type)
        name = _ident(st.name)
        if ty.base == "struct" and not ty.ptr:
            self.declare_struct(st, ty)
            return
        if st.init is None:
            init = "false" if ty.base == "bool" and not ty.ptr else self.cast("0", INT, ty, 0)
        else:
            init = self.value(st.init, ty)
        self.flush()
        self.scope[st.name] = ty
        self.emit(f"{name}: {ty.zc()} := {init}")

    def declare_struct(self, st: CVarDecl, ty: Ty) -> None:
        struct_fields = self.tr.struct_fields(ty.name)
        words = len(struct_fields)  # upper bound: no field is wider than 8 bytes
        name = _ident(st.name)
        items: Dict[str, CExpr] = {}
        if st.init is not None:
            if not isinstance(st.init, CInitList):
                raise ZC64Error(f"struct `{st.name}` needs a brace initializer")
            names = list(struct_fields)
            for i, item in enumerate(st.init.items):
                d = st.init.designators[i] if st.init.designators else None
                items[d.lstrip(".") if d else names[i]] = item
        values = []
        for fname, fty in struct_fields.items():
            if fname in items:
                v = self.value(items[fname], fty)
                if fty.is_address:
                    v = f"({v} as u64)"
            else:
                v = "0u64" if fty.is_address else ("false" if fty.base == "bool" else _lit(0, fty))
            values.append(f"{_ident(fname)}: {v}")
        self.flush()
        self.scope[st.name] = ty
        self.struct_locals.add(st.name)
        self.emit(f"{name}_mem: u64[{words}] := [0u64; {words}]")
        self.emit(f"{name} := as_ptr({name}_mem) as *{ty.name}")
        self.emit(f"raw_write({name}, {ty.name} {{ {', '.join(values)} }})")

    def loop(self, cond: Optional[CExpr], body: CStmt, step: Optional[CExpr], test_first: bool) -> None:
        has_continue = any(isinstance(n, CContinue) for n in _walk(body))
        late = step is not None or (cond is not None and not test_first)
        flag = None
        if has_continue and late:
            flag = self.tr.fresh("_again")
            self.emit(f"{flag} := false")
        self.emit(f"for _ in {FOREVER} {{")
        self.depth += 1
        if flag:
            self.emit(f"if {flag} {{")
            self.depth += 1
            if step is not None:
                self.effect(step)
                self.flush()
            if cond is not None and not test_first:
                self.stop_unless(cond)
            self.depth -= 1
            self.emit("}")
            self.emit(f"{flag} = true")
        if cond is not None and test_first:
            self.stop_unless(cond)
        self.depth -= 1
        self.block(body)
        self.depth += 1
        if not flag:
            if step is not None:
                self.effect(step)
                self.flush()
            if cond is not None and not test_first:
                self.stop_unless(cond)
        self.depth -= 1
        self.emit("}")

    def stop_unless(self, cond: CExpr) -> None:
        c = self.cond(cond)
        self.flush()
        self.emit(f"if !({c}) {{")
        self.emit("    stop")
        self.emit("}")

    def stmt(self, st: CStmt) -> None:
        if isinstance(st, CEmptyStmt):
            return
        if isinstance(st, CBlock):
            for sub in st.stmts:
                self.stmt(sub)
        elif isinstance(st, CVarDecl):
            self.declare(st)
        elif isinstance(st, CExprStmt):
            self.effect(st.expr)
            self.flush()
        elif isinstance(st, CReturn):
            if st.value is None:
                self.emit("return")
            elif self.ret.base == "void" and not self.ret.ptr:
                self.effect(st.value)
                self.flush()
                self.emit("return")
            else:
                v = self.value(st.value, self.ret)
                self.flush()
                self.emit(f"return {v}")
        elif isinstance(st, CBreak):
            self.emit("stop")
        elif isinstance(st, CContinue):
            self.emit("next")
        elif isinstance(st, CIf):
            self.if_chain(st, "if")
        elif isinstance(st, CWhile):
            self.loop(st.cond, st.body, None, True)
        elif isinstance(st, CDoWhile):
            self.loop(st.cond, st.body, None, False)
        elif isinstance(st, CFor):
            if isinstance(st.init, CStmt):
                self.stmt(st.init)
            elif st.init is not None:
                self.effect(st.init)
                self.flush()
            self.loop(st.cond, st.body, st.step, True)
        else:
            raise ZC64Error(f"unsupported C statement {type(st).__name__} in `{self.fn.name}`")

    def if_chain(self, st: CIf, head: str) -> None:
        c = self.cond(st.cond)
        self.flush()
        self.emit(f"{head} {c} {{")
        self.block(st.then_branch)
        other = st.else_branch
        if other is None:
            self.emit("}")
            return
        if isinstance(other, CIf):
            mark, saved = len(self.out), self.pre
            self.if_chain(other, "} else if")
            # A side effect in the nested condition cannot sit between `}` and `else`.
            if not self.out[mark].lstrip().startswith("} else if"):
                del self.out[mark:]
                self.pre = saved
                self.emit("} else {")
                self.depth += 1
                self.if_chain(other, "if")
                self.depth -= 1
                self.emit("}")
            return
        self.emit("} else {")
        self.block(other)
        self.emit("}")

    # -- function --------------------------------------------------------

    def translate(self) -> List[str]:
        fn = self.fn
        if fn.is_variadic:
            raise ZC64Error(f"variadic function `{fn.name}` is not supported yet")
        assigned = set()
        for node in _walk(fn.body):
            target = None
            if isinstance(node, CAssign):
                target = node.target
            elif isinstance(node, CUnaryOp) and node.op in ("++", "--"):
                target = node.operand
            if isinstance(target, CIdent):
                assigned.add(target.name)
        params = []
        for p in fn.params:
            ty = _from_ctype(p.type)
            self.scope[p.name] = ty
            params.append(f"{'mut ' if p.name in assigned else ''}{_ident(p.name)}: {ty.zc()}")
        ret = "" if self.ret.base == "void" and not self.ret.ptr else f" -> {self.ret.zc()}"
        vis = 'pub extern "C" ' if self.tr.emits_symbol(fn) else ""
        if fn.link_section:
            self.emit(f'#[link_section(section = "{fn.link_section}")]')
        self.emit(f"{vis}fn {_ident(fn.name)}({', '.join(params)}){ret} {{")
        self.depth += 1
        self.emit("raw {")
        self.block(fn.body)
        self.emit("}")
        self.depth -= 1
        self.emit("}")
        return self.out


# Attributes that change what the linker or loader does with a function.
_LINKAGE_ATTR_RE = re.compile(
    r"__attribute(?:__)?\s*\(\s*\(\s*(?:__)?(weak|weakref|alias|ifunc|constructor|destructor|naked|visibility)\b"
)
_USED_ATTR_RE = re.compile(r"__attribute(?:__)?\s*\(\s*\([^;{]*?\b(?:__)?used(?:__)?\b")


class Translator:
    def __init__(self, unit: CLiftUnit, source: str = "") -> None:
        self.unit = unit
        self.source_lines = source.splitlines()
        self.directives = _extract_kernel_directives(source)[1]
        self.defined = {f.name: f for f in unit.functions if f.body is not None}
        self.structs = {s.name: s for s in unit.structs if not s.is_forward and s.name}
        self.used_structs: Dict[str, Dict[str, Ty]] = {}
        self._seq = 0

    def fresh(self, prefix: str) -> str:
        self._seq += 1
        return f"{prefix}{self._seq}"

    def struct_fields(self, name: str) -> Dict[str, Ty]:
        if name not in self.used_structs:
            decl = self.structs.get(name)
            if decl is None:
                raise ZC64Error(f"struct `{name}` has no definition in this file")
            out: Dict[str, Ty] = {}
            for f in decl.fields:
                if f.bitfield_width is not None or not f.name:
                    raise ZC64Error(f"bitfields and anonymous members are not supported (`{name}`)")
                out[f.name] = _from_ctype(f.type)
                if out[f.name].base == "struct" and not out[f.name].ptr:
                    raise ZC64Error(f"nested struct `{name}.{f.name}` is not supported yet")
            self.used_structs[name] = out
        return self.used_structs[name]

    def check_linkage(self, fn) -> None:
        """Fail on a linkage attribute that the ZC output would silently lose."""
        match = _LINKAGE_ATTR_RE.search(self.header_of(fn.span))
        if match:
            raise ZC64Error(f"attribute `{match.group(1)}` on `{fn.name}` is not supported yet")

    def exported(self) -> List[str]:
        """Symbols the C source passed to `EXPORT_SYMBOL*`."""
        return self.addressable()

    def addressable(self) -> List[str]:
        """Functions named by `__ADDRESSABLE`, which is what `EXPORT_SYMBOL` expands to."""
        names: List[str] = []
        for g in self.unit.globals:
            if g.name.startswith("__UNIQUE_ID___addressable_"):
                for node in _walk(g.init):
                    if isinstance(node, CIdent) and node.name in self.defined:
                        names.append(node.name)
        return names

    def header_of(self, span) -> str:
        """Source text of a definition up to its body, for attributes the AST drops."""
        first = max(0, span.line - 3)
        header = "\n".join(self.source_lines[first : span.line + 3]).split("{", 1)[0]
        return header.split(";")[-1]

    def emits_symbol(self, fn) -> bool:
        """False for `static`, and for GNU89 `extern inline` which never makes one."""
        if fn.is_static:
            return False
        return not (fn.is_extern and fn.is_inline and "gnu_inline" in self.header_of(fn.span))

    def live_functions(self) -> Set[str]:
        """Functions the object file needs: external ones and what they reach."""
        todo = [
            name for name, f in self.defined.items()
            if self.emits_symbol(f) or _USED_ATTR_RE.search(self.header_of(f.span))
        ]
        todo += self.addressable()
        live: Set[str] = set()
        while todo:
            name = todo.pop()
            if name not in live:
                live.add(name)
                todo += [
                    n.name for n in _walk(self.defined[name].body)
                    if isinstance(n, CIdent) and n.name in self.defined
                ]
        return live

    def check_module_level(self) -> None:
        """Only functions are translated: fail on anything else the object would lose."""
        for g in self.unit.globals:
            if g.name.startswith("__UNIQUE_ID___addressable_") or g.is_register or g.asm_reg:
                continue  # export marker, or a name for a CPU register: no storage
            defined = g.init is not None or not g.is_extern
            if defined and (not g.is_static or g.link_section):
                raise ZC64Error(f"global variable `{g.name}` is not supported yet")
        if any(".initcall" in line for line in self.source_lines):
            raise ZC64Error("initcalls are not supported yet")

    def translate(self) -> str:
        bodies: List[str] = []
        self.check_module_level()
        live = self.live_functions()
        for fn in self.unit.functions:
            if fn.body is not None and fn.name in live:
                self.check_linkage(fn)
                bodies.extend(_Fn(self, fn).translate())
                bodies.append("")
        head = [
            "// Generated by zclang.c_lift_zc64 from C (--abi=native64).",
            "// Faithful translation: same symbols and ABI, bodies are `raw` like the C they come from.",
        ]
        head += [f"// {macro}({args})" for macro, args in self.directives]
        head += [f"// export: {name}" for name in self.exported()]
        head.append("")
        for name, struct_fields in self.used_structs.items():
            head.append(f"extern struct {name} {{")
            for fname, ty in struct_fields.items():
                if ty.is_address:
                    head.append(f"    {_ident(fname)}: u64,  // {ty.zc()}")
                else:
                    head.append(f"    {_ident(fname)}: {ty.zc()},")
            head.append("}")
            head.append("")
        return "\n".join(head + bodies).rstrip() + "\n"


def translate_unit(unit: CLiftUnit, *, source: str = "") -> str:
    return Translator(unit, source).translate()
