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

from dataclasses import dataclass, fields, is_dataclass, replace
import re
from typing import Callable, Dict, List, Optional, Set, Tuple

from zclang.c_lift_native64 import _extract_kernel_directives
from zclang.c_lift_layout import DataObject, LayoutError, ask as ask_layout, compile_data, read_object, string_at
from zclang.c_lift_ast import (
    CAsmStmt, CAssign, CBinOp, CBlock, CBreak, CCall, CCast, CCharLit, CComma, CContinue,
    CDoWhile, CEmptyStmt, CExpr, CExprStmt, CFor, CFuncDecl, CGoto, CIdent, CIf, CIndex,
    CBaseTypeNode, CCase, CGlobalVar, CInitList, CIntLit, CLabel, CLiftUnit, CMember, CPtrNode, CReturn, CStmt,
    CSizeof, CStmtExpr, CStrLit, CSwitch, CTernary, CType,
    COffsetof, CUnaryOp, CVarDecl, CWhile,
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
    volatile: bool = False  # what the pointer points at; ZC has no such type, only accesses
    count: int = 0  # a local array of `count` such elements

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
        if self.ptr:  # `const` is what the C type ends on: it belongs to the last `*`
            return f"{'*' * (self.ptr - 1)}{'const ' if self.const else ''}*{core}"
        return core

    def deref(self) -> "Ty":
        if not self.ptr or self.is_fnptr:
            raise ZC64Error(f"cannot dereference `{self.zc()}`")
        return Ty(self.base, self.ptr - 1, self.const if self.ptr > 1 else False, self.name)


INT = Ty("i32")
U64 = Ty("u64")
BOOL = Ty("bool")
VOID = Ty("void")


_OUT, _IN = Ty("void", 1), Ty("void", 1, True)
# GCC builtins with a fixed signature. Their names are reserved, so declaring
# them `extern` with that signature still gets the compiler's own expansion.
_BUILTINS: Dict[str, Tuple[Tuple[Ty, ...], Ty]] = {
    "__builtin_unreachable": ((), VOID),
    "__builtin_trap": ((), VOID),
    "__builtin_bswap16": ((Ty("u16"),), Ty("u16")),
    "__builtin_bswap32": ((Ty("u32"),), Ty("u32")),
    "__builtin_bswap64": ((U64,), U64),
    "__builtin_memcpy": ((_OUT, _IN, U64), _OUT),
    "__builtin_memmove": ((_OUT, _IN, U64), _OUT),
    "__builtin_memset": ((_OUT, INT, U64), _OUT),
    "__builtin_memcmp": ((_IN, _IN, U64), INT),
    "__builtin_prefetch": ((_IN,), VOID),
    "__builtin_isdigit": ((INT,), INT),
    **{f"__builtin_{op}{size}": ((ty,), INT)
       for op in ("clz", "ctz", "popcount")
       for size, ty in (("", Ty("u32")), ("l", U64), ("ll", U64))},
    **{f"__builtin_ffs{size}": ((ty,), INT)
       for size, ty in (("", INT), ("l", Ty("i64")), ("ll", Ty("i64")))},
}
_OVERFLOW_BUILTINS = {f"__builtin_{op}_overflow": op for op in ("add", "sub", "mul")}


def _from_ctype(ct: CType, enums: Optional[Dict[str, str]] = None) -> Ty:
    if ct.array_dims:
        raise ZC64Error("array types are not supported yet")
    # Both change what an access means; a plain load or store would be wrong.
    # Supported: a pointer to a volatile scalar, accessed with `volatile_read`.
    volatile = ct.is_volatile
    if volatile and (any(ct.ptr_volatile) or ct.ptr_depth != 1 or ct.kind in ("struct", "fn_ptr")):
        raise ZC64Error("`volatile` is only supported behind one pointer to a scalar")
    if ct.address_space or any(ct.ptr_address_space):
        raise ZC64Error("named address spaces are not supported yet")
    if ct.kind == "fn_ptr" or ct.params or ct.ret is not None:
        return Ty(
            "fn", max(ct.ptr_depth, 1),
            params=tuple(_from_ctype(p, enums) for p in ct.params),
            ret=_from_ctype(ct.ret, enums) if ct.ret is not None else VOID,
        )
    kind = {"usize": "u64", "isize": "i64"}.get(ct.kind, ct.kind)
    if kind == "enum":
        kind = (enums or {}).get(ct.name, "u32")
    if kind in ("struct", "union"):
        if not ct.name:
            raise ZC64Error("anonymous struct types are not supported")
        return Ty("struct", ct.ptr_depth, ct.is_const, ct.name)
    if kind not in _INT_BITS and kind not in ("bool", "void"):
        raise ZC64Error(f"C type kind `{ct.kind}` is not supported yet")
    return Ty(kind, ct.ptr_depth, ct.is_const, volatile=volatile)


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


def _static_truth(e) -> Optional[bool]:
    """Truth of a condition known without running anything, else None."""
    if isinstance(e, (CIntLit, CCharLit)):
        return e.value != 0
    if isinstance(e, CUnaryOp) and e.op == "!":
        v = _static_truth(e.operand)
        return None if v is None else not v
    if isinstance(e, CCall) and isinstance(e.callee, CIdent):
        if e.callee.name == "__builtin_constant_p" and len(e.args) == 1:
            return isinstance(e.args[0], (CIntLit, CCharLit))
        if e.callee.name == "__builtin_expect" and len(e.args) == 2:
            return _static_truth(e.args[0])
    if isinstance(e, CBinOp) and e.op in ("&&", "||"):
        stop = e.op == "||"
        a = _static_truth(e.left)
        if a is stop:
            return stop
        # An unknown left side still has to run, whatever the right side says.
        return None if a is None else _static_truth(e.right)
    return None


def _prune(node):
    """Drop the branches C never takes: GCC emits nothing for them either.

    A branch holding a label or a `case` stays, since a jump can still enter it.
    """
    if isinstance(node, (tuple, list)):
        return type(node)(_prune(item) for item in node)
    if not isinstance(node, (CExpr, CStmt)) or not is_dataclass(node):
        return node
    changes = {}
    for f in fields(node):
        old = getattr(node, f.name)
        new = _prune(old)
        if new is not old and new != old:
            changes[f.name] = new
    if changes:
        node = replace(node, **changes)
    if isinstance(node, (CIf, CTernary)):
        v = _static_truth(node.cond)
        if v is not None:
            if isinstance(node, CIf):
                taken, dropped = node.then_branch, node.else_branch
            else:
                taken, dropped = node.then_expr, node.else_expr
            if not v:
                taken, dropped = dropped, taken
            if not any(isinstance(n, (CLabel, CCase)) for n in _walk(dropped)):
                return taken if taken is not None else CEmptyStmt(span=node.span)
    return node


_C_ESCAPES = {"n": "\n", "t": "\t", "r": "\r", "a": "\a", "b": "\b", "f": "\f", "v": "\v",
              "\\": "\\", '"': '"', "'": "'", "?": "?"}
_C_ESCAPE_RE = re.compile(r"\\(x[0-9A-Fa-f]+|[0-7]{1,3}|.)", re.S)


def _zc_string(c_source: str) -> str:
    """The text of a C string literal (escapes still written out), as a ZC literal."""
    def decode(m: "re.Match[str]") -> str:
        esc = m.group(1)
        if esc[0] == "x" and len(esc) > 1:
            return chr(int(esc[1:], 16))
        if esc[0] in "01234567":
            return chr(int(esc, 8))
        return _C_ESCAPES[esc]

    # Work on bytes: a character typed as such in the source stands for its UTF-8 bytes.
    return _zc_bytes(_C_ESCAPE_RE.sub(decode, c_source.encode("utf-8").decode("latin-1")))


def _zc_bytes(text: str) -> str:
    """A ZC string literal holding these bytes (one per character of `text`).

    ZC strings are text, stored as UTF-8, so other byte sequences have no spelling.
    """
    try:
        text = text.encode("latin-1").decode("utf-8")
    except UnicodeError:
        raise ZC64Error("string with bytes that are not UTF-8 is not supported yet") from None
    out = []
    for ch in text:
        if ch in ('"', "\\"):
            out.append("\\" + ch)
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif 32 <= ord(ch) < 127 or ord(ch) > 127:
            out.append(ch)
        else:
            out.append(f"\\x{ord(ch):02x}")
    return '"' + "".join(out) + '"'


def _is_zero(e: CExpr) -> bool:
    """`0`, or braces that only hold zeros."""
    if isinstance(e, CInitList):
        return all(_is_zero(item) for item in e.items)
    return isinstance(e, CIntLit) and e.value == 0


def _is_test(e: CExpr) -> bool:
    """True if C gives `e` the type `int` for being a truth value."""
    if isinstance(e, CBinOp):
        return e.op in ("==", "!=", "<", ">", "<=", ">=", "&&", "||")
    return isinstance(e, CUnaryOp) and e.op == "!"


def _renamed(node, old: str, new: str):
    """`node` with every use of the identifier `old` naming `new`."""
    if isinstance(node, tuple):
        out = tuple(_renamed(x, old, new) for x in node)
        return node if all(a is b for a, b in zip(node, out)) else out
    if isinstance(node, CIdent):
        return replace(node, name=new) if node.name == old else node
    if not isinstance(node, (CExpr, CStmt)) or not is_dataclass(node):
        return node
    changes = {}
    for f in fields(node):
        value = getattr(node, f.name)
        other = _renamed(value, old, new)
        if other is not value:
            changes[f.name] = other
    return replace(node, **changes) if changes else node


def _own_jumps(node, kind):
    """The `break`s (or `continue`s) in `node` that leave the construct around it."""
    if isinstance(node, (tuple, list)):
        for item in node:
            yield from _own_jumps(item, kind)
        return
    if not isinstance(node, (CExpr, CStmt)):
        return
    if isinstance(node, kind):
        yield node
    if isinstance(node, (CFor, CWhile, CDoWhile)) or kind is CBreak and isinstance(node, CSwitch):
        return
    for f in fields(node):
        yield from _own_jumps(getattr(node, f.name), kind)


def _without_last_break(stmts):
    """The arm without the `break` it ends on, which ends it anyway."""
    if not stmts:
        return ()
    last = stmts[-1]
    if isinstance(last, CBreak):
        return stmts[:-1]
    if isinstance(last, CBlock):
        return stmts[:-1] + (replace(last, stmts=_without_last_break(last.stmts)),)
    return stmts


def _nested_or_apart(a, b) -> bool:
    (s1, e1), (s2, e2) = sorted((a[:2], b[:2]))
    return s1 == s2 or e1 <= s2 or e2 <= e1


def _arms(st: CSwitch) -> List[Tuple[list, bool, tuple, bool]]:
    """`(case values, is default, statements, runs into the next arm)` for each arm."""
    arms, values, default = [], [], False
    for case in st.cases:
        if case.is_default:
            default = True
        else:
            values.append(case.value)
        if case.falls_through and all(isinstance(x, CEmptyStmt) for x in case.stmts):
            continue  # a label stacked on the next one, `fallthrough;` included
        arms.append((values, default, tuple(case.stmts), case.falls_through))
        values, default = [], False
    if values or default:
        arms.append((values, default, (), False))
    return arms


def _is_if_chain(arms) -> bool:
    """True if no arm reaches the next and `break` only ever ends an arm."""
    return not any(falls for *_, falls in arms[:-1]) and not any(
        any(_own_jumps(_without_last_break(stmts), CBreak)) for _, _, stmts, _ in arms
    )


def _surely_returns(st) -> bool:
    """True if ZC can see that `st` returns on every path.

    C also gets there by an endless loop, a `switch` or a call that never comes
    back. ZC does not know about those and wants a value after them.
    """
    if isinstance(st, CLabel):
        return st.stmt is not None and _surely_returns(st.stmt)
    if isinstance(st, CReturn):
        return True
    if isinstance(st, CBlock):
        return bool(st.stmts) and _surely_returns(st.stmts[-1])
    if isinstance(st, CIf):
        return st.else_branch is not None and _surely_returns(st.then_branch) and _surely_returns(st.else_branch)
    if isinstance(st, CSwitch):
        arms = _arms(st)
        return (
            _is_if_chain(arms)
            and any(default for _, default, _, _ in arms)
            and all(stmts and _surely_returns(stmts[-1]) for _, _, stmts, _ in arms)
        )
    return False


# Pointer work and asm; everything else the translator writes is checked code.
_RAW_ONLY = r"\b(?:addr_of|raw_read|raw_write|volatile_read|volatile_write|ptr_add|as_ptr|asm|asm_volatile|null)\b|\bas \*|\bas const \*"


_PLAIN_NAME_RE = re.compile(r"[A-Za-z_]\w*")


def _has_side_effect(e: CExpr) -> bool:
    return any(
        isinstance(n, (CCall, CAssign, CStmtExpr)) or isinstance(n, CUnaryOp) and n.op in ("++", "--")
        for n in _walk(e)
    )


def _ident(name: str) -> str:
    return name + "_" if name in _ZC_RESERVED else name


def _require_symbol(name: str) -> None:
    """Other files link against this name, so it cannot be renamed around a keyword."""
    if name in _ZC_RESERVED:
        raise ZC64Error(f"`{name}` is a ZC keyword and cannot be a C symbol yet")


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
        self.fn = fn = replace(fn, body=tr.hoist_statics(fn.name, fn.body))
        self.ret = tr.by_value(tr.ty(fn.ret_type))
        self.scope: Dict[str, Ty] = {}
        self.struct_locals: Set[str] = set()
        self.pre: List[str] = []
        self.out: List[str] = []
        self.depth = 0
        self.unchecked = False  # something only `raw` allows, which the text may not show
        # The loops standing for C loops, `switch`es and `goto`s, innermost last:
        # `["loop", label once needed]`, `["switch", label]`, `["goto", label, C label, word]`.
        self.exits: List[list] = []
        self.targets = {n.label for n in _walk(fn.body) if isinstance(n, CGoto)}
        self.retries = False  # a backward `goto` left a loop ZC cannot see through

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
                self.unchecked = True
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
            self.unchecked = True
            return f"(({s} as u64) != 0u64)"
        return f"({s} != {_lit(0, ty)})"

    def value(self, e: CExpr, dst: Ty) -> str:
        s, t, lit = self.expr(e)
        return self.cast(s, t, dst, lit)

    def offset_of(self, e: COffsetof) -> int:
        """`offsetof(T, a.b)`, from the layout the C compiler gave `T`."""
        ty, offset = self.ctype(e.target_type), 0
        for name in e.field.split("."):
            if ty.base != "struct" or ty.ptr or not _PLAIN_NAME_RE.fullmatch(name):
                raise ZC64Error(f"unsupported `offsetof(.., {e.field})` in `{self.fn.name}`")
            agg = self.tr.aggregate(ty.name)
            member = agg.members.get(name)
            if member is None or member.bitfield:
                raise ZC64Error(f"unsupported `offsetof(.., {e.field})` in `{self.fn.name}`")
            offset += member.offset
            if name != e.field.split(".")[-1]:
                ty = self.tr.member_type(agg, name)
        return offset

    def size_of(self, e: CSizeof) -> int:
        """LP64 size of a scalar or pointer; aggregates are refused, not guessed."""
        if e.target_type is not None:
            if e.target_type.array_dims:
                raise ZC64Error(f"`sizeof` of an array is not supported yet (in `{self.fn.name}`)")
            ct = e.target_type
            if ct.kind == "struct" and not (ct.name or ct.inline_fields or ct.ptr_depth):
                return 0  # GNU C: an empty struct, as in the kernel's `__must_be_array`
            ty = self.ctype(e.target_type)
        else:
            named = e.expr
            array = self.local_array(named)
            if array is not None:
                return array.count * self.size_of(CSizeof(expr=CIndex(base=named, index=CIntLit(value=0, raw="0"))))
            if isinstance(named, CIdent) and named.name not in self.scope:
                g = self.tr.globals.get(named.name)
                if g is not None and g.type.array_dims:
                    var = self.tr.use_global(named.name)
                    if not var.length:
                        raise ZC64Error(f"`sizeof` of an array of unknown size in `{self.fn.name}`")
                    if var.ty.is_address:
                        return var.length * 8
                    if var.ty.base == "struct":
                        return var.length * self.tr.aggregate(var.ty.name).size
                    return var.length * _INT_BITS[var.ty.base][0] // 8
            saved = list(self.pre)
            if isinstance(named, CMember):  # a whole array or struct member
                _, struct_name, _ = self.member_base(named)
                self.pre = saved
                member = self.tr.aggregate(struct_name).members.get(named.field)
                if member is None or member.bitfield:
                    raise ZC64Error(f"unsupported `sizeof` in `{self.fn.name}`")
                return member.size
            ty = self.expr(named)[1]  # sizeof does not evaluate its operand
            self.pre = saved
        if ty.ptr or ty.is_fnptr:
            return 8
        if ty.base == "bool" or ty.base == "void":
            return 1  # GNU C: sizeof(void) is 1
        if ty.base in _INT_BITS:
            return _INT_BITS[ty.base][0] // 8
        if ty.base == "struct":
            return self.tr.aggregate(ty.name).size
        raise ZC64Error(f"`sizeof` of `{ty.zc()}` is not supported yet (in `{self.fn.name}`)")

    def constant_of(self, e: CExpr) -> Optional[int]:
        """Value of a condition GCC folds, so that only the branch it keeps is translated."""
        if isinstance(e, (CIntLit, CCharLit)):
            return e.value
        if isinstance(e, CSizeof):
            return self.size_of(e)
        if isinstance(e, CUnaryOp) and e.op == "!":
            v = self.constant_of(e.operand)
            return None if v is None else int(not v)
        if isinstance(e, CCall) and isinstance(e.callee, CIdent):
            if e.callee.name == "__builtin_constant_p" and len(e.args) == 1:
                return int(isinstance(e.args[0], (CIntLit, CCharLit)))
            if e.callee.name == "__builtin_expect" and len(e.args) == 2:
                return self.constant_of(e.args[0])
        if not isinstance(e, CBinOp):
            return None
        a = self.constant_of(e.left)
        if e.op in ("&&", "||"):
            if a is None:
                return None
            if bool(a) == (e.op == "||"):
                return int(e.op == "||")
            b = self.constant_of(e.right)
            return None if b is None else int(bool(b))
        compare = {"==": int.__eq__, "!=": int.__ne__, "<": int.__lt__, ">": int.__gt__,
                   "<=": int.__le__, ">=": int.__ge__}.get(e.op)
        if compare is None or a is None:
            return None
        b = self.constant_of(e.right)
        # Negative constants would need C's signed/unsigned conversion: leave those to run.
        return None if b is None or a < 0 or b < 0 else int(compare(a, b))

    def cond(self, e: CExpr) -> str:
        known = self.constant_of(e)
        if known is not None:
            return "true" if known else "false"
        if isinstance(e, CUnaryOp) and e.op == "!":
            return f"!({self.cond(e.operand)})"
        if isinstance(e, CBinOp) and e.op in ("&&", "||"):
            return self.short_circuit(self.cond(e.left), e.op, e.right)
        s, t, _ = self.expr(e)
        return self.truth(s, t)

    def aside(self, produce: Callable[[], object]) -> Tuple[object, List[str]]:
        """What `produce` returns, and the statements it needs run first, kept apart."""
        saved, self.pre = self.pre, []
        result = produce()
        needed, self.pre = self.pre, saved
        return result, needed

    def either(self, test: str, then: List[str], other: List[str]) -> None:
        """Queue `if test { then } else { other }`."""
        self.pre += [f"if {test} {{", *("    " + line for line in then)]
        if other:
            self.pre += ["} else {", *("    " + line for line in other)]
        self.pre.append("}")

    def short_circuit(self, left: str, op: str, e: CExpr) -> str:
        """`left && e` or `left || e`: what `e` changes, it changes only when reached."""
        right, needed = self.aside(lambda: self.cond(e))
        if not needed:
            return f"({left} {op} {right})"
        result = self.tr.fresh("_c")
        self.pre.append(f"{result}: bool := {left}")
        self.either(result if op == "&&" else f"!{result}", [*needed, f"{result} = {right}"], [])
        return result

    # -- expressions: returns (zc, type, literal value or None) ---------

    def expr(self, e: CExpr) -> Tuple[str, Ty, Optional[int]]:
        if isinstance(e, CIntLit):
            ty = Ty("u64" if e.value > 0xFFFFFFFF or e.bit_width >= 64 else ("u32" if e.is_unsigned else "i32"))
            return _lit(e.value, ty), ty, e.value
        if isinstance(e, CCharLit):
            return _lit(e.value, INT), INT, e.value
        if isinstance(e, CSizeof):
            size = self.size_of(e)
            return _lit(size, U64), U64, size
        if isinstance(e, COffsetof):
            offset = self.offset_of(e)
            return _lit(offset, U64), U64, offset
        if isinstance(e, CIdent):
            if e.name in self.scope:
                ty = self.scope[e.name]
                if ty.count:  # decays to a pointer to its first element
                    first = Ty(ty.base, ty.ptr + 1, False, ty.name)
                    s = f"as_ptr({_ident(e.name)})"
                    return (f"({s} as {first.zc()})" if ty.is_address else s), first, None
                if e.name in self.struct_locals:  # the ZC name is a pointer to it
                    return f"raw_read({_ident(e.name)})", ty, None
                return _ident(e.name), ty, None
            if e.name in self.tr.globals:
                return self.global_value(e.name)
            if e.name in self.tr.enum_values:
                value = self.tr.enum_values[e.name]
                ty = INT if -(1 << 31) <= value < (1 << 31) else Ty("i64" if value < (1 << 63) else "u64")
                return _lit(value, ty), ty, value
            if e.name == "__func__":
                return self.expr(CStrLit(value=self.fn.name))
            if e.name in self.tr.defined or e.name in self.tr.prototypes:
                return self.function_value(e.name)
            raise ZC64Error(f"`{e.name}` is not a local, a parameter or a global in `{self.fn.name}`")
        if isinstance(e, CStrLit):
            # C strings are `char *`, though writing through one is undefined.
            char = "u8" if self.tr.unit.plain_char_unsigned else "i8"
            return f"(addr_of({_zc_bytes(e.value)}) as *{char})", Ty(char, 1), None
        if isinstance(e, CBinOp):
            return self.binop(e)
        if isinstance(e, CUnaryOp):
            return self.unary(e)
        if isinstance(e, CAssign):
            return self.assign(e), self.peek(e.target)[1], None  # typing it must not run it again
        if isinstance(e, CCast):
            if e.target_type.kind == "void" and not e.target_type.ptr_depth:
                s, _, _ = self.expr(e.expr)
                return s, VOID, None
            dst = self.ctype(e.target_type)
            s, t, lit = self.expr(e.expr)
            if dst.is_int and lit is not None:
                return _lit(lit, dst), dst, lit
            if dst.is_address and lit is not None:
                return self.cast(s, t, dst, lit), dst, None
            return self.cast(s, t, dst), dst, None
        if isinstance(e, CCall):
            return self.call(e)
        if isinstance(e, CStmtExpr):
            return self.statement_expr(e)
        if isinstance(e, CIndex):
            array = self.local_array(e.base)
            if array is not None:
                ty = replace(array, count=0)
                read = self.slot(e)
                return (f"({read} as {ty.zc()})" if ty.is_address else read), ty, None
            s, t = self.element(e.base, e.index)
            return self.load(s, t), t.deref(), None
        if isinstance(e, CMember):
            return self.member_value(e)
        if isinstance(e, CTernary):
            known = self.constant_of(e.cond)
            if known is not None:
                taken, dropped = (e.then_expr, e.else_expr) if known else (e.else_expr, e.then_expr)
                s, t, lit = self.expr(taken)
                # The dead arm still takes part in the result type; a cast states it.
                if isinstance(dropped, CCast) and t.is_int:
                    dst = _common(t, self.ctype(dropped.target_type))
                    return self.cast(s, t, dst, lit), dst, lit
                return s, t, lit
            c = self.cond(e.cond)
            _, t1, l1 = self.peek(e.then_expr)
            _, t2, l2 = self.peek(e.else_expr)
            if t1.is_address or t1.base == "struct":
                dst = t1
            elif t2.is_address:
                dst = t2
            else:
                dst = _common(t1, t2)
            a, first = self.aside(lambda: self.value(e.then_expr, dst))
            b, second = self.aside(lambda: self.value(e.else_expr, dst))
            if not first and not second:
                # Parenthesised: ZC does not parse a bare `if` as an operand.
                return f"(if {c} {{ {a} }} else {{ {b} }})", dst, None
            result = self.tr.fresh("_t")
            self.pre.append(f"{result}: {dst.zc()}")  # each arm assigns it
            self.either(c, [*first, f"{result} = {a}"], [*second, f"{result} = {b}"])
            return result, dst, None
        if isinstance(e, CComma):
            for sub in e.exprs[:-1]:
                self.effect(sub)
            return self.expr(e.exprs[-1])
        if isinstance(e, CInitList) and e.target_type is not None and not e.target_type.array_dims:
            ty = self.ctype(e.target_type)
            if ty.base == "struct" and not ty.ptr:
                return self.compound(e, ty), ty, None
        raise ZC64Error(f"unsupported C expression {type(e).__name__} in `{self.fn.name}`")

    def peek(self, e: CExpr) -> Tuple[str, Ty, Optional[int]]:
        saved = list(self.pre)
        result = self.expr(e)
        self.pre = saved
        return result

    def statement_expr(self, e: CStmtExpr) -> Tuple[str, Ty, Optional[int]]:
        """`({ ...; v })` becomes a ZC block expression, which scopes the same way."""
        stmts = e.block.stmts
        tail = stmts[-1].expr if stmts and isinstance(stmts[-1], CExprStmt) else None
        saved = self.out, self.pre, dict(self.scope), set(self.struct_locals), self.depth
        self.out, self.pre, self.depth = [], [], 1
        for sub in stmts[:-1] if tail is not None else stmts:
            self.stmt(sub)
        value, ty = "", VOID
        if isinstance(tail, CCast) and tail.target_type.kind == "void" and not tail.target_type.ptr_depth:
            self.effect(tail)
        elif tail is not None and self.is_effect_only(tail):
            self.effect(tail)
        elif tail is not None:
            value, ty, _ = self.expr(tail)
        self.flush()
        body = self.out
        self.out, self.pre, self.scope, self.struct_locals, self.depth = saved
        if not value:
            self.pre += ["{", *body, "}"]
            return "", VOID, None
        tmp = self.tr.fresh("_v")
        self.pre += [f"{tmp}: {ty.zc()} := {{", *body, f"    {value}", "}"]
        return tmp, ty, None

    def is_effect_only(self, e: CExpr) -> bool:
        """A `void` call (or a nested block of them) has no value to hand back."""
        if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name not in self.scope:
            target = self.tr.defined.get(e.callee.name) or self.tr.prototypes.get(e.callee.name)
            return bool(target) and target.ret_type.kind == "void" and not target.ret_type.ptr_depth
        return False

    def ctype(self, ct: CType) -> Ty:
        """Like `Translator.ty`, with `typeof` resolved against the locals in scope."""
        if ct.kind != "typeof":
            return self.tr.ty(ct)
        inner = ct.declarator
        depth = 0
        while isinstance(inner, CPtrNode):
            inner, depth = inner.inner, depth + 1
        if not isinstance(inner, CBaseTypeNode) or inner.typeof_expr is None:
            raise ZC64Error(f"unsupported `typeof` in `{self.fn.name}`")
        named = inner.typeof_expr
        if isinstance(named, CIdent) and named.name in self.scope:
            base = self.scope[named.name]
        else:
            _, base, _ = self.peek(named)
        volatile = inner.is_volatile or base.volatile
        # `READ_ONCE(p)` reads the pointer `p` itself through `volatile typeof(p) *`.
        pointer_object = inner.is_volatile and not base.volatile and depth == 1 and base.ptr and not base.is_fnptr
        if volatile and not pointer_object and (base.ptr + depth != 1 or base.base in ("struct", "fn")):
            raise ZC64Error("`volatile` is only supported behind one pointer to a scalar")
        # On a pointer type, `const typeof(p)` makes the pointer const, not what it
        # points at; ZC's `const` would say the latter.
        const = base.const or inner.is_const and not base.ptr
        return Ty(base.base, base.ptr + depth, const, base.name, base.params, base.ret, volatile)

    def global_value(self, name: str) -> Tuple[str, Ty, Optional[int]]:
        var = self.tr.use_global(name)
        if var.is_object:
            s, ty = self.tr.object_pointer(name)
            return (s, ty, None) if var.length is not None else (f"raw_read({s})", var.ty, None)
        if var.length is not None:  # an array decays to a pointer to its first element
            return f"as_ptr({var.name})", Ty(var.ty.base, 1, not var.mutable), None
        if var.ty.is_address:
            return f"({var.name} as {var.ty.zc()})", var.ty, None
        return var.name, var.ty, None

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

    def difference(self, ls: str, lt: Ty, rs: str, rt: Ty) -> Tuple[str, Ty, None]:
        """`p - q` counts elements, as a `ptrdiff_t`; on `void *` it counts bytes."""
        element = lt.deref()
        if element.ptr or element.is_fnptr:
            size = 8
        elif element.base == "struct":
            size = self.tr.aggregate(element.name).size
        elif element.base == "void":
            size = 1
        else:
            size = 1 if element.base == "bool" else _INT_BITS[element.base][0] // 8
        a, b = self.cast(ls, lt, U64), self.cast(rs, rt, U64)
        result = f"i64({a} -% {b})"
        if size != 1:
            result = f"({result} / {size}i64)"
        return result, Ty("i64"), None

    def binop(self, e: CBinOp) -> Tuple[str, Ty, Optional[int]]:
        op = e.op
        if op in ("&&", "||"):
            return self.short_circuit(self.cond(e.left), op, e.right), BOOL, None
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
            if op == "+" and rt.ptr and not lt.is_address:
                return self.offset(rs, rt, self.cast(ls, lt, U64, ll)), rt, None
            if op == "-" and lt.ptr and rt.ptr and not lt.is_fnptr:
                return self.difference(ls, lt, rs, rt)
            if op == "-" and lt.ptr and not rt.is_address:
                return self.offset(ls, lt, f"(0u64 -% {self.cast(rs, rt, U64, rl)})"), lt, None
            raise ZC64Error(f"pointer operator `{op}` is not supported in `{self.fn.name}`")
        if op in ("<<", ">>"):
            c = _promote(lt)
            shift = self.cast(rs, rt, Ty("u32"), rl)
            return f"({self.cast(ls, lt, c, ll)} {op} {shift})", c, None
        c = _common(lt, rt)
        a, b = self.cast(ls, lt, c, ll), self.cast(rs, rt, c, rl)
        if op in ("+", "-", "*"):
            # Signed too: kernel C is built with -fno-strict-overflow and wraps,
            # where ZC's plain operators would trap.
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
            return self.address_of(e.operand)
        s, t, lit = self.expr(e.operand)
        if e.op == "*":
            return self.load(s, t), t.deref(), None
        t2 = _promote(t)
        v = self.cast(s, t, t2, lit)
        if e.op == "-":
            if lit is not None and _INT_BITS[t2.base][1]:
                return _lit(-lit, t2), t2, -lit
            return f"({_lit(0, t2)} -% {v})", t2, None if lit is None else -lit
        if e.op == "~":
            return f"(~{v})", t2, None
        if e.op == "+":
            return v, t2, lit
        raise ZC64Error(f"unary `{e.op}` is not supported in `{self.fn.name}`")

    def evaluate_once(self, t: CExpr) -> CExpr:
        """`a[i++] += v` reads and writes the same slot: compute it a single time."""
        if isinstance(t, CIndex) and not _has_side_effect(t.base):
            part = "index"
        elif isinstance(t, CUnaryOp) and t.op == "*":
            part = "operand"
        else:
            raise ZC64Error(f"side effect in the target of a compound assignment in `{self.fn.name}`")
        s, ty, _ = self.expr(getattr(t, part))
        name = self.tr.fresh("_at")
        self.pre.append(f"{name} := {s}")
        self.scope[name] = ty
        return replace(t, **{part: CIdent(name=name)})

    def address_of(self, e: CExpr) -> Tuple[str, Ty, Optional[int]]:
        def pointer_to(t: Ty) -> Ty:
            if t.is_fnptr:
                raise ZC64Error(f"address of a function pointer is not supported yet (in `{self.fn.name}`)")
            return Ty(t.base, t.ptr + 1, t.const, t.name)

        if isinstance(e, CIdent) and e.name not in self.scope and e.name not in self.tr.globals \
                and (e.name in self.tr.defined or e.name in self.tr.prototypes):
            return self.function_value(e.name)  # `&f` is `f`
        if isinstance(e, CIdent) and e.name in self.scope:
            ty = self.scope[e.name]
            if e.name in self.struct_locals:
                return _ident(e.name), pointer_to(ty), None
            return f"as_ptr({_ident(e.name)})", pointer_to(ty), None
        if isinstance(e, CIdent) and e.name in self.tr.globals:
            var = self.tr.use_global(e.name)
            if var.length is None and var.is_object:
                s, ty = self.tr.object_pointer(e.name)
                return s, ty, None
            if var.length is None:
                s = f"as_ptr({var.name})"
                ty = replace(pointer_to(var.ty), const=not var.mutable)
                return (f"({s} as {ty.zc()})" if var.ty.is_address else s), ty, None
        if isinstance(e, CMember):
            ptr, field_ty, count, const = self.field_ptr(e)
            pt = pointer_to(field_ty)
            if field_ty.is_address:
                # The field is stored as u64: say what it points at. ZC has no
                # spelling for "only the outer pointer is const", so go through u64.
                ptr = f"({ptr} as u64)" if const else ptr
                return f"({ptr} as {pt.zc()})", pt, None
            return ptr, replace(pt, const=const or pt.const), None
        if isinstance(e, CIndex):
            s, t = self.element(e.base, e.index)
            return s, t, None
        if isinstance(e, CUnaryOp) and e.op == "*":
            return self.expr(e.operand)
        raise ZC64Error(f"unsupported address-of in `{self.fn.name}`")

    def assign(self, e: CAssign) -> str:
        """Queue the store in `self.pre`; return the expression that reads the target back."""
        if e.op != "=" and _has_side_effect(e.target):
            e = replace(e, target=self.evaluate_once(e.target))
        value: CExpr = e.value
        if e.op != "=":
            value = CBinOp(op=e.op[:-1], left=e.target, right=e.value)
        t = e.target
        if isinstance(t, CIdent) and t.name not in self.scope and t.name in self.tr.globals:
            var = self.tr.use_global(t.name)
            if var.length is not None:
                raise ZC64Error(f"cannot assign to `{t.name}` in `{self.fn.name}`")
            v = self.value(value, var.ty)
            if var.is_object:
                self.pre.append(f"raw_write({self.tr.object_pointer(t.name)[0]}, {v})")
                return self.global_value(t.name)[0]
            self.pre.append(f"{var.name} = {f'({v}) as u64' if var.ty.is_address else v}")
            return self.global_value(t.name)[0]
        if isinstance(t, CIdent):
            read, ty, _ = self.expr(t)
            v = self.value(value, ty)
            if t.name in self.struct_locals:
                self.pre.append(f"raw_write({_ident(t.name)}, {v})")
            else:
                self.pre.append(f"{_ident(t.name)} = {v}")
            return read
        if isinstance(t, CIndex) and self.local_array(t.base) is not None:
            ty = replace(self.local_array(t.base), count=0)
            v = self.value(value, ty)
            target = self.slot(t)
            self.pre.append(f"{target} = {f'({v}) as u64' if ty.is_address else v}")
            return f"({target} as {ty.zc()})" if ty.is_address else target
        if isinstance(t, CUnaryOp) and t.op == "*":
            ptr, pty, _ = self.expr(t.operand)
        elif isinstance(t, CIndex):
            s, pty = self.element(t.base, t.index)
            ptr = s
        elif isinstance(t, CMember):
            ptr, field_ty, count, _ = self.field_ptr(t)
            if count is not None:
                raise ZC64Error(f"assigning a whole array member is not supported (in `{self.fn.name}`)")
            if field_ty.is_address:
                v = self.value(value, field_ty)
                self.pre.append(f"raw_write({ptr}, ({v}) as u64)")
                return f"(raw_read({ptr}) as {field_ty.zc()})"
            pty = Ty(field_ty.base, 1, False, field_ty.name)
        else:
            raise ZC64Error(f"unsupported assignment target in `{self.fn.name}`")
        v = self.value(value, pty.deref())
        if "ptr_add" in ptr:
            tmp = self.tr.fresh("_p")
            self.pre.append(f"{tmp} := {ptr}")
            ptr = tmp
        if pty.volatile:
            # The value of the assignment is what was stored: never read it back.
            stored = self.tr.fresh("_s")
            self.pre.append(f"{stored}: {pty.deref().zc()} := {v}")
            self.pre.append(f"volatile_write({ptr}, {stored})")
            return stored
        self.pre.append(f"raw_write({ptr}, {v})")
        return f"raw_read({ptr})"

    @staticmethod
    def load(ptr: str, pty: Ty) -> str:
        return f"{'volatile' if pty.volatile else 'raw'}_read({ptr})"

    def member_base(self, e: CMember) -> Tuple[str, str, bool]:
        """(pointer to the containing struct, its name, whether it is const)."""
        if e.is_arrow:
            s, t, _ = self.expr(e.base)
        elif isinstance(e.base, CIdent) and e.base.name in self.struct_locals:
            s, t = _ident(e.base.name), Ty("struct", 1, False, self.scope[e.base.name].name)
        elif (isinstance(e.base, CIdent) and e.base.name not in self.scope and e.base.name in self.tr.globals
              and not self.tr.globals[e.base.name].type.array_dims):
            var = self.tr.use_global(e.base.name)
            if not var.is_object:
                raise ZC64Error(f"unsupported member access in `{self.fn.name}`")
            s, t = self.tr.object_pointer(e.base.name)
        elif (isinstance(e.base, CIdent) and e.base.name in self.scope
              and self.scope[e.base.name].base == "struct" and not self.scope[e.base.name].ptr):
            s, t = f"as_ptr({_ident(e.base.name)})", Ty("struct", 1, False, self.scope[e.base.name].name)
        elif isinstance(e.base, CMember):
            s, inner, _, const = self.field_ptr(e.base)
            t = Ty(inner.base, inner.ptr + 1, inner.const or const and not inner.ptr, inner.name)
        elif isinstance(e.base, CUnaryOp) and e.base.op == "*":
            s, t, _ = self.expr(e.base.operand)
        elif isinstance(e.base, CIndex):
            s, t = self.element(e.base.base, e.base.index)
        else:
            raise ZC64Error(f"unsupported member access in `{self.fn.name}`")
        if t.base != "struct" or t.ptr != 1:
            raise ZC64Error(f"member access on something that is not a struct pointer in `{self.fn.name}`")
        return s, t.name, t.const

    def field_ptr(self, e: CMember) -> Tuple[str, Ty, Optional[int], bool]:
        """(ZC pointer to the member, its type, element count if it is an array,
        whether the struct it is in is const, and so that pointer too)."""
        base, struct_name, const = self.member_base(e)
        agg = self.tr.aggregate(struct_name)
        member = agg.members.get(e.field)
        if member is None:
            raise ZC64Error(f"unknown field `{struct_name}.{e.field}`")
        if member.bitfield:
            raise ZC64Error(f"bitfields are not supported yet (`{struct_name}.{e.field}`)")
        ty = self.tr.member_type(agg, e.field)
        count = None
        if member.ctype is not None and member.ctype.array_dims:
            count = member.ctype.array_dims[0] or 0
        if not _PLAIN_NAME_RE.fullmatch(base):
            base = f"({base})"  # no temporary: the access may sit behind `&&` or `||`
        if e.field in agg.named:
            return f"as_ptr({base}.{_ident(e.field)})", ty, count, const
        # Not spelled out in the declaration (array, aggregate, overlap): by offset.
        qual = "const " if const else ""
        if ty.base == "struct" and not ty.ptr:
            core = ty.name
            self.tr.aggregate(core)
        else:
            core = "u64" if ty.is_address else ty.zc()
        bytes_ = f"({base} as {qual}*u8)"
        if member.offset:
            bytes_ = f"ptr_add({bytes_}, {member.offset}u64)"
        return f"({bytes_} as {qual}*{core})", ty, count, const

    def member_value(self, e: CMember) -> Tuple[str, Ty, Optional[int]]:
        ptr, ty, count, const = self.field_ptr(e)
        if count is not None:  # an array used as a value is a pointer to its first element
            if ty.is_address:
                ptr = f"({ptr} as u64)" if const else ptr
                return f"({ptr} as *{ty.zc()})", Ty(ty.base, ty.ptr + 1, ty.const, ty.name), None
            return ptr, Ty(ty.base, 1, const or ty.const, ty.name), None
        read = f"{'volatile' if ty.volatile and not ty.ptr else 'raw'}_read({ptr})"
        if ty.is_address:
            return f"({read} as {ty.zc()})", ty, None
        return read, ty, None

    def call(self, e: CCall) -> Tuple[str, Ty, Optional[int]]:
        callee = e.callee
        if isinstance(callee, CIdent) and callee.name not in self.scope:
            if callee.name == "__builtin_expect" and len(e.args) == 2:
                return self.expr(e.args[0])
            if callee.name == "__builtin_constant_p" and len(e.args) == 1:
                # GCC may always answer 0; a literal is the one case that is certain.
                known = int(isinstance(e.args[0], (CIntLit, CCharLit)))
                return _lit(known, INT), INT, known
            if callee.name in _OVERFLOW_BUILTINS and len(e.args) == 3:
                return self.checked_arithmetic(callee.name, e.args)
            if callee.name in _BUILTINS:
                params, ret = _BUILTINS[callee.name]
                return self.builtin(callee.name, params, ret, e.args)
            target = self.tr.defined.get(callee.name)
            if target is not None:
                self.tr.needed.add(callee.name)
            if target is None:
                target = self.tr.prototypes.get(callee.name)
                _require_symbol(callee.name)
                if target is None or callee.name.startswith("__builtin_"):
                    raise ZC64Error(f"call to `{callee.name}`, which is not defined in this file, is not supported yet")
                if target.is_variadic:
                    self.tr.variadic.add(callee.name)
                self.tr.externs[callee.name] = (
                    [self.tr.by_value(self.tr.ty(p.type)) for p in target.params],
                    self.tr.by_value(self.tr.ty(target.ret_type)),
                )
            params = [self.tr.ty(p.type) for p in target.params]
            ret = self.tr.ty(target.ret_type)
            head = _ident(callee.name)
            variadic = target.is_variadic
        else:
            s, t, _ = self.expr(callee)
            if not t.is_fnptr:
                raise ZC64Error(f"call through a non function pointer in `{self.fn.name}`")
            self.unchecked = True  # a bare `f(x)` does not show that it is a pointer
            params, ret = list(t.params), t.ret or VOID
            head = s if re.fullmatch(r"\w+", s) else f"({s})"
            variadic = False
        if len(params) != len(e.args) and not (variadic and len(e.args) > len(params)):
            raise ZC64Error(f"argument count mismatch calling `{head}`")
        args = [self.value(a, p) for a, p in zip(e.args, params)]
        args += [self.variadic_value(a, head) for a in e.args[len(params) :]]
        return f"{head}({', '.join(args)})", ret, None

    def variadic_value(self, e: CExpr, callee: str) -> str:
        """An argument passed through `...`, in the type C's default promotions give it."""
        s, t, lit = self.expr(e)
        if t.is_fnptr or (t.base == "struct" and not t.ptr) or not (t.ptr or t.base == "bool" or t.is_int):
            raise ZC64Error(f"cannot pass `{t.zc()}` to the variadic `{callee}` in `{self.fn.name}` yet")
        return self.cast(s, t, _promote(t), lit)

    def builtin(self, name: str, params: Tuple[Ty, ...], ret: Ty, args) -> Tuple[str, Ty, None]:
        """A call to a GCC builtin: declared with its own signature, GCC still expands it."""
        if len(params) != len(args):
            raise ZC64Error(f"`{name}` with {len(args)} arguments in `{self.fn.name}` is not supported yet")
        self.tr.externs[name] = (list(params), ret)
        return f"{name}({', '.join(self.value(a, p) for a, p in zip(args, params))})", ret, None

    def checked_arithmetic(self, name: str, args) -> Tuple[str, Ty, None]:
        """`__builtin_{add,sub,mul}_overflow`, through the builtin for the result's type.

        The generic one computes in infinite precision. The typed one converts
        the operands first, so both must already fit that type.
        """
        _, pointer, _ = self.peek(args[2])
        result = pointer.deref() if pointer.ptr and not pointer.is_fnptr else None
        if result is None or result.ptr or result.base not in ("i32", "u32", "i64", "u64"):
            raise ZC64Error(f"`{name}` into `{pointer.zc()}` in `{self.fn.name}` is not supported yet")
        bits, signed = _INT_BITS[result.base]
        for arg in args[:2]:
            _, t, lit = self.peek(arg)
            if lit is not None:
                fits = -(1 << (bits - 1)) <= lit < (1 << (bits - 1)) if signed else 0 <= lit < (1 << bits)
            else:
                width, negative = (1, False) if t.base == "bool" else _INT_BITS.get(t.base, (128, True))
                fits = not t.ptr and (width <= bits if negative == signed else not negative and width < bits)
            if not fits:
                raise ZC64Error(f"`{name}` on mixed types in `{self.fn.name}` is not supported yet")
        typed = f"__builtin_{'s' if signed else 'u'}{_OVERFLOW_BUILTINS[name]}{'l' if bits == 64 else ''}_overflow"
        return self.builtin(typed, (result, result, Ty(result.base, 1)), BOOL, args)

    def function_value(self, name: str) -> Tuple[str, Ty, None]:
        """A function named without being called: the address C can call it by."""
        target = self.tr.defined.get(name)
        if target is None:
            target = self.tr.prototypes[name]
            _require_symbol(name)
            if name.startswith("__builtin_") or target.is_variadic:
                raise ZC64Error(f"address of `{name}` in `{self.fn.name}` is not supported yet")
        params = [self.tr.by_value(self.tr.ty(p.type)) for p in target.params]
        ret = self.tr.by_value(self.tr.ty(target.ret_type))
        if name in self.tr.defined:
            self.tr.needed.add(name)
        else:
            self.tr.externs[name] = (params, ret)
        ty = Ty("fn", 1, params=tuple(params), ret=ret)
        return f"(addr_of({_ident(name)}) as {ty.zc()})", ty, None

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
        elif isinstance(e, CBinOp) and e.op in ("&&", "||"):
            s = self.cond(e)  # evaluated before `pre` is read: it may queue lines
            self.pre.append(f"_ := {s}")
        elif isinstance(e, CTernary):
            c = self.cond(e.cond)
            _, first = self.aside(lambda: self.effect(e.then_expr))
            _, second = self.aside(lambda: self.effect(e.else_expr))
            self.either(c, first, second)
        elif isinstance(e, CCall):
            s, t, _ = self.call(e)
            # Left bare, a value on the last line would become the block's result.
            self.pre.append(s if t.base == "void" and not t.ptr else f"_ := {s}")
        elif isinstance(e, CStmtExpr):
            s, _, _ = self.statement_expr(e)
            if s:
                self.pre.append(f"_ := {s}")
        elif isinstance(e, CCast) and e.target_type.kind == "void" and not e.target_type.ptr_depth:
            if isinstance(e.expr, CIdent):
                self.pre.append(f"_ := {self.expr(e.expr)[0]}")
            else:
                self.effect(e.expr)
        elif not self.is_inert(e):
            raise ZC64Error(f"unsupported expression statement {type(e).__name__} in `{self.fn.name}`")

    def is_inert(self, e: CExpr) -> bool:
        """True if evaluating `e` reads no memory and changes nothing, so it can go.

        Kernel macros leave such statements behind: `typecheck()` compares the
        addresses of two locals only to make the compiler compare their types.
        """
        if isinstance(e, (CIntLit, CCharLit, CSizeof, CStrLit)):
            return True
        if isinstance(e, CIdent):
            return e.name in self.scope and not self.scope[e.name].volatile or e.name in self.tr.enum_values
        if isinstance(e, CUnaryOp):
            if e.op == "&":
                return self.is_inert_place(e.operand)
            return e.op in ("-", "+", "~", "!") and self.is_inert(e.operand)
        if isinstance(e, CBinOp):  # no division: it may trap
            return e.op not in ("/", "%") and self.is_inert(e.left) and self.is_inert(e.right)
        if isinstance(e, CCast):
            return self.is_inert(e.expr)
        return False

    def is_inert_place(self, e: CExpr) -> bool:
        """True if taking the address of `e` is only arithmetic on inert values."""
        if isinstance(e, CIdent):
            return True
        if isinstance(e, CMember):
            return self.is_inert(e.base) if e.is_arrow else self.is_inert_place(e.base)
        return False

    def block(self, st: CStmt) -> None:
        self.depth += 1
        outer = dict(self.scope)
        self.sequence(st.stmts if isinstance(st, CBlock) else (st,))
        self.scope = outer
        self.depth -= 1

    def declare(self, st: CVarDecl) -> None:
        if st.is_static:
            raise ZC64Error(f"static local `{st.name}` in `{self.fn.name}` is not supported yet")
        if st.type.array_dims:
            self.declare_array(st)
            return
        if st.type.kind == "struct" and st.type.name == "__auto_type" and not st.type.ptr_depth:
            self.declare_inferred(st)
            return
        if st.type.kind == "struct" and not st.type.name and st.type.inline_fields:
            ty = self.tr.anonymous_struct(st.type, st.span.line, self.ctype)
        else:
            ty = self.ctype(st.type)
        name = _ident(st.name)
        if ty.base == "struct" and not ty.ptr:
            self.declare_struct(st, ty)
            return
        # `typeof(p) p = (typeof(p))(x)` is how kernel macros convert a pointer.
        self.scope[st.name] = ty
        if st.init is None:
            init = "false" if ty.base == "bool" and not ty.ptr else self.cast("0", INT, ty, 0)
        else:
            init = self.value(st.init, ty)
        self.flush()
        self.scope[st.name] = ty
        self.emit(f"{name}: {ty.zc()} := {init}")

    def compound(self, e: CInitList, ty: Ty) -> str:
        """`(struct T){ ... }`: a zeroed temporary, filled, then read as a value."""
        out, depth, earlier = self.out, self.depth, self.pre
        self.out, self.pre, self.depth = [], [], 0
        name = self.tr.fresh("_lit")
        self.declare_struct(CVarDecl(name=name, type=e.target_type, init=e), ty)
        self.flush()
        built = self.out
        self.out, self.depth, self.pre = out, depth, earlier + built
        return f"raw_read({name})"

    def declare_inferred(self, st: CVarDecl) -> None:
        """`__auto_type x = e;`: the type of `e`, as a value."""
        if st.init is None or isinstance(st.init, CInitList):
            raise ZC64Error(f"`__auto_type {st.name}` without a value in `{self.fn.name}`")
        s, t, lit = self.expr(st.init)
        if t.base == "struct" and not t.ptr:
            raise ZC64Error(f"`__auto_type` of a struct is not supported yet (`{st.name}`)")
        # ZC types a comparison `bool`; in C it is an `int`.
        dst = INT if t.base == "bool" and not t.ptr and _is_test(st.init) else replace(t, count=None)
        value = self.cast(s, t, dst, lit)
        self.flush()
        self.scope[st.name] = dst
        self.emit(f"{_ident(st.name)}: {dst.zc()} := {value}")

    def declare_array(self, st: CVarDecl) -> None:
        dims = st.type.array_dims
        if len(dims) != 1:
            raise ZC64Error(f"multi-dimensional arrays are not supported yet (`{st.name}`)")
        elem = self.ctype(replace(st.type, array_dims=()))
        name = _ident(st.name)
        items: List[CExpr] = []
        if isinstance(st.init, CStrLit):
            items = [CIntLit(value=b, raw=str(b)) for b in list(st.init.value.encode("latin-1")) + [0]]
        elif isinstance(st.init, CInitList):
            if any(st.init.designators):
                raise ZC64Error(f"designated initializers are not supported yet (`{st.name}`)")
            items = list(st.init.items)
        elif st.init is not None:
            raise ZC64Error(f"array `{st.name}` needs a brace initializer")
        count = dims[0] if isinstance(dims[0], int) else len(items) if dims[0] is None else 0
        if not count:
            raise ZC64Error(f"array `{st.name}` needs a constant size")
        if elem.base == "struct" and not elem.ptr:
            if any(not (isinstance(i, CIntLit) and i.value == 0) for i in items):
                raise ZC64Error(f"initialized struct arrays are not supported yet (`{st.name}`)")
            agg = self.tr.aggregate(elem.name)
            if agg.align > 8:
                raise ZC64Error(f"local array `{st.name}` needs more than 8-byte alignment: not supported yet")
            words = max((agg.size * count + 7) // 8, 1)
            self.scope[st.name] = Ty("struct", 1, False, elem.name)
            self.emit(f"{name}_mem: u64[{words}] := [0u64; {words}]")
            self.emit(f"{name} := as_ptr({name}_mem) as *{elem.name}")
            return
        stored = U64 if elem.is_address else elem
        zero = "false" if stored.base == "bool" else _lit(0, stored)
        values = []
        for item in items[:count]:
            v = self.value(item, elem)
            values.append(f"({v}) as u64" if elem.is_address else v)
        self.flush()
        self.scope[st.name] = replace(elem, count=count)
        if all(v == zero for v in values):
            init = f"[{zero}; {count}]"
        else:
            init = "[" + ", ".join(values + [zero] * (count - len(values))) + "]"
        self.emit(f"{name}: [{stored.zc()}; {count}] := {init}")

    def local_array(self, e: CExpr) -> Optional[Ty]:
        if isinstance(e, CIdent) and e.name in self.scope and self.scope[e.name].count:
            return self.scope[e.name]
        return None

    def slot(self, e: CIndex) -> str:
        """`a[i]` on a local array, which ZC bounds-checks."""
        i, it, lit = self.expr(e.index)
        index = f"usize({i})"
        return f"{_ident(e.base.name)}[{index}]"

    def declare_struct(self, st: CVarDecl, ty: Ty) -> None:
        struct_fields = self.tr.struct_fields(ty.name)
        words = len(struct_fields)  # upper bound: no scalar field is wider than 8 bytes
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
            if fty.base == "struct" and not fty.ptr:
                raise ZC64Error(f"initializing the nested struct `{ty.name}.{fname}` is not supported yet")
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

    def declare_struct(self, st: CVarDecl, ty: Ty) -> None:
        """A local struct is zeroed memory of the C size, then member stores."""
        agg = self.tr.aggregate(ty.name)
        if agg.align > 8:
            raise ZC64Error(f"local struct `{st.name}` needs more than 8-byte alignment: not supported yet")
        words = max((agg.size + 7) // 8, 1)
        name = _ident(st.name)
        stores: List[Tuple[str, CExpr]] = []
        copy = None
        if st.init is not None and not isinstance(st.init, CInitList):
            copy = self.value(st.init, ty)
        elif st.init is not None and not _is_zero(st.init):
            order = list(agg.members)
            # Positional values go by declaration: not past an anonymous member, which
            # this list of names does not follow, nor after a `.member =`.
            declared = self.tr.declaration(ty.name)[1]
            plain = next((i for i, f in enumerate(declared) if f.is_anonymous or not f.name), len(declared))
            for i, item in enumerate(st.init.items):
                d = st.init.designators[i] if st.init.designators else None
                if d is None and (i >= plain or any(st.init.designators[:i])) or d is not None and "[" in d:
                    raise ZC64Error(f"this initializer of `{st.name}` is not supported yet")
                stores.append((d.lstrip(".") if d else order[i], item))
        self.flush()
        self.scope[st.name] = ty
        self.struct_locals.add(st.name)
        self.emit(f"{name}_mem: u64[{words}] := [0u64; {words}]")
        self.emit(f"{name} := as_ptr({name}_mem) as *{ty.name}")
        if copy is not None:
            self.emit(f"raw_write({name}, {copy})")
        written: Set[str] = set()
        for path, item in stores:
            if _is_zero(item) and not written:
                continue  # the memory is already zero
            target: CExpr = CIdent(name=st.name)
            owner = agg
            *outer, last = path.split(".")
            for field in outer:
                target = CMember(base=target, field=field, is_arrow=False)
                owner = self.tr.aggregate(self.tr.member_type(owner, field).name)
            member = owner.members.get(last)
            array = member is not None and member.ctype is not None and bool(member.ctype.array_dims)
            if array and _is_zero(item) and path not in written:
                continue
            if member is None or array:
                raise ZC64Error(f"initializing `{ty.name}.{path}` is not supported yet")
            if isinstance(item, CInitList) and item.target_type is None:
                item = replace(item, target_type=member.ctype)
            target = CMember(base=target, field=last, is_arrow=False)
            self.effect(CAssign(op="=", target=target, value=item))
            self.flush()
            written.add(path)

    def loop(self, cond: Optional[CExpr], body: CStmt, step: Optional[CExpr], test_first: bool) -> None:
        has_continue = any(isinstance(n, CContinue) for n in _walk(body))
        late = step is not None or (cond is not None and not test_first)
        flag = None
        if has_continue and late:
            flag = self.tr.fresh("_again")
            self.emit(f"{flag} := false")
        header = len(self.out)
        exit_ = ["loop", None]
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
        self.exits.append(exit_)
        self.block(body)
        self.exits.pop()
        if exit_[1]:
            self.out[header] = self.out[header].replace("for ", f"{exit_[1]}: for ", 1)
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

    def switch(self, st: CSwitch) -> None:
        if st.nested_cases:
            raise ZC64Error(f"`case` label inside a nested statement in `{self.fn.name}` is not supported yet")
        outer = dict(self.scope)
        for sub in st.body.stmts if st.body else ():
            # Before the first label only a declaration means anything: nothing runs there.
            if isinstance(sub, CVarDecl) and sub.init is None:
                self.declare(sub)
            elif not isinstance(sub, CEmptyStmt):
                raise ZC64Error(f"statement before the first `case` in `{self.fn.name}` is not supported")
        arms = _arms(st)
        declared: Set[str] = set()
        for _, _, stmts, _ in arms:
            if declared and any(isinstance(n, CIdent) and n.name in declared for n in _walk(stmts)):
                raise ZC64Error(f"variable shared between `case` arms in `{self.fn.name}` is not supported yet")
            declared |= {x.name for x in stmts if isinstance(x, CVarDecl)}
        s, t, lit = self.expr(st.expr)
        if not t.is_int and t.base != "bool" or t.ptr:
            raise ZC64Error(f"`switch` on `{t.zc()}` in `{self.fn.name}` is not supported")
        kind = _promote(t)
        subject = self.cast(s, t, kind, lit)
        self.flush()
        if not (re.fullmatch(r"\w+", subject) and subject in self.scope):
            name = self.tr.fresh("_sw")
            self.emit(f"{name} := {subject}")
            subject = name
        tests = [" || ".join(self.case_test(subject, v, kind) for v in values) for values, *_ in arms]
        if _is_if_chain(arms):
            self.switch_as_if(arms, tests)
        else:
            self.switch_with_fallthrough(arms, tests)
        self.scope = outer

    def case_test(self, subject: str, value: CExpr, kind: Ty) -> str:
        if isinstance(value, CBinOp) and value.op == "...":
            low, high = self.value(value.left, kind), self.value(value.right, kind)
            return f"({subject} >= {low} && {subject} <= {high})"
        return f"{subject} == {self.value(value, kind)}"

    def switch_as_if(self, arms, tests: List[str]) -> None:
        default = next((stmts for _, is_default, stmts, _ in arms if is_default), None)
        default = _without_last_break(default or ())
        head = "if"
        for (_, is_default, stmts, _), test in zip(arms, tests):
            stmts = _without_last_break(stmts)
            # An empty arm matters only if it keeps its values away from `default`.
            if is_default or not stmts and not default:
                continue
            self.emit(f"{head} {test} {{")
            self.block(CBlock(stmts=stmts))
            head = "} else if"
        if default:
            self.emit("if true {" if head == "if" else "} else {")
            self.block(CBlock(stmts=default))
        elif head == "if":
            return
        self.emit("}")

    def switch_with_fallthrough(self, arms, tests: List[str]) -> None:
        """Number the arms and run each one from the first that matched, in order."""
        start, label = self.tr.fresh("_from"), self.tr.fresh("_switch")
        other = next((i for i, arm in enumerate(arms) if arm[1]), len(arms))
        chain = [f"if {test} {{ {i}i32 }}" for i, (test, arm) in enumerate(zip(tests, arms)) if not arm[1]]
        self.emit(f"{start} := {' else '.join(chain + [f'{{ {other}i32 }}'])}" if chain else f"{start} := {other}i32")
        self.emit(f"{label}: for _ in 0..1 {{")
        self.depth += 1
        self.exits.append(["switch", label])
        for i, (_, _, stmts, _) in enumerate(arms):
            if i == len(arms) - 1:
                stmts = _without_last_break(stmts)
            if stmts:
                self.emit(f"if {start} <= {i}i32 {{")
                self.block(CBlock(stmts=stmts))
                self.emit("}")
        self.exits.pop()
        self.depth -= 1
        self.emit("}")

    def leave(self, st: CStmt) -> str:
        """ZC for a C `break` or `continue` where it stands."""
        word, targets = ("stop", ("loop", "switch")) if isinstance(st, CBreak) else ("next", ("loop",))
        wrapped = False  # by a loop that stands for something else in C
        for exit_ in reversed(self.exits):
            if exit_[0] in targets:
                if exit_[0] == "switch":
                    return f"{word} {exit_[1]}"
                if not wrapped:
                    return word
                exit_[1] = exit_[1] or self.tr.fresh("_loop")
                return f"{word} {exit_[1]}"
            wrapped = True
        raise ZC64Error(f"`{'break' if word == 'stop' else 'continue'}` outside a loop in `{self.fn.name}`")

    def jump(self, name: str) -> str:
        """ZC for `goto name`: it leaves, or restarts, the loop wrapped around that part."""
        for exit_ in reversed(self.exits):
            if exit_[0] == "goto" and exit_[2] == name:
                return f"{exit_[3]} {exit_[1]}"
        raise ZC64Error(f"`goto {name}` in `{self.fn.name}` jumps into or across a block: not supported")

    def sequence(self, stmts) -> None:
        """A list of statements, with its labels turned into loops.

        A forward `goto L` leaves a loop that holds everything before `L`; a
        backward one restarts a loop that begins at `L`.
        """
        items, labels = [], {}
        for st in stmts:
            names = []
            while isinstance(st, CLabel):
                names.append(st.name)
                st = st.stmt
            for name in names:
                if name in self.targets:
                    labels[name] = len(items)
            # `int a, b;` arrives as a block, but declares in this one.
            if isinstance(st, CBlock) and st.stmts and all(isinstance(x, CVarDecl) for x in st.stmts):
                items.extend(st.stmts)
            else:
                items.append(st if st is not None else CEmptyStmt())
        if not labels:
            for st in items:
                self.stmt(st)
            return
        jumps = [{n.label for n in _walk(st) if isinstance(n, CGoto)} for st in items]
        spans = []  # (first item, end, C label, how `goto` gets there)
        for name, at in labels.items():
            if any(name in found for found in jumps[:at]):
                spans.append((0, at, name, "stop"))
            back = [i for i in range(at, len(items)) if name in jumps[i]]
            if back:
                spans.append((at, back[-1] + 1, name, "next"))
        if not all(_nested_or_apart(a, b) for a in spans for b in spans):
            raise ZC64Error(f"crossing `goto`s in `{self.fn.name}` are not supported")

        # A C declaration reaches to the end of its block, past the loops' ends.
        late = {}
        for i, st in enumerate(items):
            if not isinstance(st, CVarDecl):
                continue
            ends = [end for first, end, _, _ in spans if first <= i < end]
            if not ends or not any(
                isinstance(n, CIdent) and n.name == st.name for x in items[min(ends):] for n in _walk(x)
            ):
                continue
            if any(isinstance(n, CIdent) and n.name == st.name for x in items[:i] for n in _walk(x)):
                raise ZC64Error(f"`{st.name}` means two things around a label in `{self.fn.name}`")
            if st.init is not None and (st.type.array_dims or st.type.kind == "struct" and not st.type.ptr_depth
                                        or isinstance(st.init, CInitList)):
                raise ZC64Error(f"initialised aggregate `{st.name}` before a label in `{self.fn.name}` is not supported yet")
            self.declare(replace(st, init=None))
            late[i] = CEmptyStmt() if st.init is None else CExprStmt(
                expr=CAssign(op="=", target=CIdent(name=st.name), value=st.init))
        for i, st in late.items():
            items[i] = st

        def run(first: int, end: int, inner: list) -> None:
            at = first
            while at < end:
                here = [x for x in inner if x[0] == at]
                if not here:
                    self.stmt(items[at])
                    at += 1
                    continue
                span = max(here, key=lambda x: x[1])
                _, stop_at, name, word = span
                label = self.tr.fresh(f"_{name}")
                self.emit(f"{label}: for _ in {'0..1' if word == 'stop' else FOREVER} {{")
                self.depth += 1
                self.exits.append(["goto", label, name, word])
                run(at, stop_at, [x for x in inner if x is not span and x[1] <= stop_at])
                if word == "next":
                    self.retries = self.retries or stop_at == len(items)
                    if not isinstance(items[stop_at - 1], (CGoto, CReturn)):
                        self.emit("stop")
                self.exits.pop()
                self.depth -= 1
                self.emit("}")
                at = stop_at

        run(0, len(items), spans)

    def stmt(self, st: CStmt) -> None:
        if isinstance(st, CEmptyStmt):
            return
        if isinstance(st, CBlock):
            self.sequence(st.stmts)
        elif isinstance(st, CLabel):
            if st.name in self.targets:
                raise ZC64Error(f"`goto` into a statement in `{self.fn.name}` is not supported")
            if st.stmt is not None:
                self.stmt(st.stmt)
        elif isinstance(st, CGoto):
            self.emit(self.jump(st.label))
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
        elif isinstance(st, (CBreak, CContinue)):
            self.emit(self.leave(st))
        elif isinstance(st, CSwitch):
            self.switch(st)
        elif isinstance(st, CIf):
            self.if_chain(st, "if")
        elif isinstance(st, CAsmStmt):
            self.inline_asm(st)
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

    def needs_raw(self, body: List[str]) -> bool:
        """True if the body does something ZC only allows inside `raw`."""
        words = [name for name in self.tr.externs]
        words += [g.name for g in self.tr.used_globals.values() if g.mutable]
        guarded = _RAW_ONLY + (rf"|\b(?:{'|'.join(map(re.escape, words))})\b" if words else "")
        return self.unchecked or any(re.search(guarded, line) for line in body)

    def address(self, e: CExpr) -> str:
        """ZC pointer to the C lvalue `e`, for an asm operand that lives in memory."""
        if isinstance(e, CIdent) and e.name in self.scope and e.name not in self.struct_locals:
            return f"as_ptr({_ident(e.name)})"
        if isinstance(e, CUnaryOp) and e.op == "*":
            ptr = self.expr(e.operand)[0]
        elif isinstance(e, CIndex):
            ptr = self.element(e.base, e.index)[0]
        else:
            raise ZC64Error(f"unsupported asm operand in `{self.fn.name}`")
        tmp = self.tr.fresh("_a")
        self.pre.append(f"{tmp} := {ptr}")
        return tmp

    def inline_asm(self, st: CAsmStmt) -> None:
        if st.is_goto or st.outputs is None:
            raise ZC64Error(f"`asm goto` and unusual asm are not supported yet (in `{self.fn.name}`)")
        args = [_zc_string(st.template)]
        for name, constraint, e in st.outputs:
            label = f"[{name}]" if name else ""
            args.append(f"asm_out({_zc_string(label + constraint)}, {self.address(e)})")
        for name, constraint, e in st.inputs:
            label = f"[{name}]" if name else ""
            # Only a memory constraint needs the object itself; a register can take the value.
            if constraint.lstrip("&%") in ("m", "o", "V"):
                operand = f"asm_mem({_zc_string(label + constraint)}, {self.address(e)})"
            else:
                value = self.expr(e)[0]
                operand = f"asm_in({_zc_string(label + constraint)}, {value})"
            args.append(operand)
        args += [f"asm_clobber({_zc_string(c)})" for c in st.clobbers]
        self.flush()
        # An asm without outputs is volatile for GCC whether it says so or not.
        word = "asm_volatile" if st.is_volatile or not st.outputs else "asm"
        self.emit(f"{word}({', '.join(args)})")

    def if_chain(self, st: CIf, head: str) -> None:
        known = self.constant_of(st.cond)
        if known is not None and head == "if":
            taken, dropped = (st.then_branch, st.else_branch) if known else (st.else_branch, st.then_branch)
            if not any(isinstance(n, (CLabel, CCase)) for n in _walk(dropped)):
                if taken is None:
                    return
                inner = taken.stmts if isinstance(taken, CBlock) else (taken,)
                if not any(isinstance(n, CVarDecl) for n in inner):
                    for sub in inner:  # inline, so that a `return` still ends the function
                        self.stmt(sub)
                    return
                self.emit("if true {")
                self.block(taken)
                self.emit("}")
                return
        c = self.cond(st.cond)
        self.flush()
        self.emit(f"{head} {c} {{")
        self.block(st.then_branch)
        other = st.else_branch
        if other is None:
            self.emit("}")
            return
        if isinstance(other, CIf):
            mark, saved = len(self.out), list(self.pre)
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
            if isinstance(node, CUnaryOp) and node.op == "&" and isinstance(node.operand, CIdent):
                assigned.add(node.operand.name)
            if isinstance(node, CMember) and not node.is_arrow and isinstance(node.base, CIdent):
                assigned.add(node.base.name)
            if isinstance(node, CAsmStmt):
                assigned |= {e.name for _, _, e in node.outputs or () if isinstance(e, CIdent)}
        params, copies = [], []
        for p in fn.params:
            ty = self.tr.by_value(self.tr.ty(p.type))
            self.scope[p.name] = ty
            name, mut = _ident(p.name), p.name in assigned
            if mut and ty.base == "struct" and not ty.ptr:
                # On a struct, ZC's `mut` passes a reference: C passes a copy.
                copies.append(f"{name}: {ty.zc()} := {name}_arg")
                name, mut = f"{name}_arg", False
            params.append(f"{'mut ' if mut else ''}{name}: {ty.zc()}")
        ret = "" if self.ret.base == "void" and not self.ret.ptr else f" -> {self.ret.zc()}"
        vis = 'pub extern "C" ' if self.tr.emits_symbol(fn) else ""
        if self.tr.is_weak(fn):
            self.emit("#[weak]")
        if fn.link_section:
            self.emit(f'#[link_section(section = "{fn.link_section}")]')
        self.emit(f"{vis}fn {_ident(fn.name)}({', '.join(params)}){ret} {{")
        self.depth += 1
        opening = len(self.out)
        self.emit("raw {")
        self.depth += 1
        for line in copies:
            self.emit(line)
        self.depth -= 1
        self.block(fn.body)
        if ret and (self.retries or not _surely_returns(fn.body)):
            # ZC wants a value here. C never reaches it, or nothing reads it.
            self.depth += 1
            self.emit(f"return {self.cast('0', INT, self.ret, 0)}")
            self.depth -= 1
        self.emit("}")
        if not self.needs_raw(self.out[opening + 1 : -1]):
            # Nothing here is outside what ZC checks: drop `raw` and one indent.
            self.out[opening:] = [line[4:] for line in self.out[opening + 1 : -1]]
        self.depth -= 1
        self.emit("}")
        return self.out


# Attributes that change what the linker or loader does with a function.
_LINKAGE_ATTR_RE = re.compile(
    r"__attribute(?:__)?\s*\(\s*\(\s*(?:__)?(weak|weakref|alias|ifunc|constructor|destructor|naked|visibility)(?:__)?\b"
)
_USED_ATTR_RE = re.compile(r"__attribute(?:__)?\s*\(\s*\([^;{]*?\b(?:__)?used(?:__)?\b")


@dataclass
class _Member:
    offset: int
    size: int  # 0 for a flexible array member
    ctype: Optional[CType]
    bitfield: bool = False
    ty: Optional["Ty"] = None  # set when known without the C type


@dataclass
class _Agg:
    """A struct or union as the C compiler lays it out."""

    name: str
    spelling: str  # how C names it, for `sizeof` / `offsetof`
    size: int
    align: int
    members: Dict[str, _Member]
    named: Dict[str, "Ty"]  # members the ZC declaration spells out, in offset order


@dataclass
class _Global:
    name: str
    ty: Ty                      # element type for arrays
    length: Optional[int]       # None for a scalar or a pointer
    mutable: bool
    lines: Tuple[str, ...] = ()
    # A struct, or an array of structs or pointers: stored as words, reached by cast.
    is_object: bool = False


def _is_default_section(name: str) -> bool:
    """A section the compiler picks by itself; any other one was asked for."""
    return name in (".text", ".data", ".bss") or name.startswith((".rodata", ".data.rel"))


def _is_defined(g) -> bool:
    return g.init is not None or not g.is_extern


class Translator:
    def __init__(self, unit: CLiftUnit, source: str = "") -> None:
        self.unit = unit
        self.source_lines = source.splitlines()
        self.directives = _extract_kernel_directives(source)[1]
        self.defined = {f.name: replace(f, body=_prune(f.body)) for f in unit.functions if f.body is not None}
        self.source = source
        self.structs = {s.name: s for s in unit.structs if not s.is_forward and s.name}
        self.static_locals: Set[str] = set()
        self.unions = {u.name: u for u in unit.unions if not u.is_forward and u.name}
        self.unnamed: Dict[str, Tuple[str, Tuple]] = {}
        self.laid_out: Dict[str, _Agg] = {}
        self.mentioned: Set[str] = set()
        self._seq = 0
        # `true` and `false` are enumerators in kernel C.
        self.enum_values = {
            item.name: item.resolved_value
            for enum in unit.enums
            for item in enum.items
            if item.resolved_value is not None
        }

        # GCC: an enum is `unsigned int` unless it has a negative value.
        self.enum_types = {}
        for enum in unit.enums:
            values = [i.resolved_value for i in enum.items if i.resolved_value is not None]
            low, high = min(values, default=0), max(values, default=0)
            if low < 0:
                base = "i32" if -(1 << 31) <= low and high < (1 << 31) else "i64"
            else:
                base = "u32" if high < (1 << 32) else "u64"
            self.enum_types[enum.name] = base
        # External functions this module calls, declared once at the top.
        self.externs: Dict[str, Tuple[List[Ty], Ty]] = {}
        self.variadic: Set[str] = set()  # externs whose prototype ends in `, ...`
        self.used_globals: Dict[str, _Global] = {}
        self.needed: Set[str] = set()  # functions the output has to hold
        self.packed: Dict[tuple, str] = {}
        self.globals = {}
        for g in unit.globals:
            if g.name.startswith("__UNIQUE_ID___addressable_") or g.is_register or g.asm_reg:
                continue  # export marker, or a name for a CPU register: no storage
            seen = self.globals.get(g.name)
            if seen is None or g.init is not None or (seen.is_extern and not g.is_extern):
                self.globals[g.name] = g
        self.prototypes = {f.name: f for f in unit.functions if f.body is None}

    def ty(self, ct: CType) -> Ty:
        result = _from_ctype(ct, self.enum_types)
        todo = [result]
        while todo:
            t = todo.pop()
            if t.base == "struct":
                self.mentioned.add(t.name)
            todo += [*t.params, *([t.ret] if t.ret else [])]
        return result

    def anonymous_struct(self, ct: CType, line: int, resolve: Callable[[CType], Ty]) -> Ty:
        """`struct { T x; } __packed *`: how the kernel reads unaligned memory."""
        if not 0 < line <= len(self.source_lines) or "packed" not in self.source_lines[line - 1]:
            raise ZC64Error("anonymous struct types are only supported when packed")
        if ct.ptr_depth != 1:
            raise ZC64Error("anonymous struct types are only supported behind one pointer")
        members: Dict[str, _Member] = {}
        offset = 0
        for f in ct.inline_fields:
            ty = resolve(f.type)  # `typeof(*ptr) x`, as `get_unaligned` writes it
            if ty.base == "struct" and not ty.ptr:
                raise ZC64Error("nested struct in an anonymous struct is not supported yet")
            size = 8 if ty.is_address else 1 if ty.base == "bool" else _INT_BITS[ty.base][0] // 8
            members[f.name] = _Member(offset, size, None, ty=ty)
            offset += size
        shape = tuple((n, m.ty.zc()) for n, m in members.items())
        name = self.packed.get(shape)
        if name is None:
            name = self.packed[shape] = f"ZcPacked{len(self.packed) + 1}"
            # No member is spelled out: ZC has no layout that allows any offset.
            self.laid_out[name] = _Agg(name, "", offset, 1, members, {})
        return Ty("struct", ct.ptr_depth, ct.is_const, name)

    def by_value(self, ty: Ty) -> Ty:
        """A struct passed or returned by value needs its layout in the module."""
        if ty.base == "struct" and not ty.ptr:
            self.aggregate(ty.name)
        return ty

    def fresh(self, prefix: str) -> str:
        self._seq += 1
        return f"{prefix}{self._seq}"

    def declaration(self, name: str) -> Tuple[str, Tuple]:
        """C spelling and fields of the struct or union called `name`."""
        if name in self.unnamed:
            return self.unnamed[name]
        for keyword, table in (("struct", self.structs), ("union", self.unions)):
            decl = table.get(name)
            if decl is not None:
                tagged = re.search(rf"\b{keyword}\s+{re.escape(name)}\b", self.source)
                return (f"{keyword} {name}" if tagged or not decl.is_typedef else name), decl.fields
        raise ZC64Error(f"struct `{name}` has no definition in this file")

    def aggregate(self, name: str) -> "_Agg":
        """Layout of a struct or union, asked from the C compiler once."""
        agg = self.laid_out.get(name)
        if agg is not None:
            return agg
        spelling, declared = self.declaration(name)
        if not self.source:
            raise ZC64Error(f"laying out `{name}` needs the C source (pass `source=`)")
        flat: List = []

        def collect(items) -> None:
            for f in items:
                if f.name and not f.is_anonymous:
                    flat.append(f)
                else:  # members of an anonymous struct/union belong to the outer one
                    collect(f.type.inline_fields or (self.declaration(f.type.name)[1] if f.type.name else ()))

        collect(declared)
        flexible = {f.name for f in flat if f.type.array_dims and f.type.array_dims[0] in (None, 0)}
        probe = [f"sizeof({spelling})", f"_Alignof({spelling})"]
        for f in flat:
            if f.bitfield_width is None:
                probe.append(f"__builtin_offsetof({spelling}, {f.name})")
                probe.append("0" if f.name in flexible else f"sizeof((({spelling} *)0)->{f.name})")
        try:
            numbers = iter(ask_layout(self.source, probe))
        except LayoutError as e:
            raise ZC64Error(str(e)) from None
        size, align = next(numbers), next(numbers)
        members: Dict[str, _Member] = {}
        for f in flat:
            if f.bitfield_width is not None:
                members[f.name] = _Member(-1, 0, f.type, bitfield=True)
            else:
                members[f.name] = _Member(next(numbers), next(numbers), f.type)
        agg = self.laid_out[name] = _Agg(name, spelling, size, align, members, {})
        end = 0
        for fname, m in sorted(members.items(), key=lambda kv: kv[1].offset):
            if m.bitfield or m.offset < end or not m.size or m.ctype.array_dims:
                continue
            try:
                ty = self.member_type(agg, fname)
            except ZC64Error:
                continue  # stays padding; an access reports it
            if ty.base == "struct" and not ty.ptr:
                continue
            if m.offset % m.size == 0 and m.size <= align:
                agg.named[fname] = ty
                end = m.offset + m.size
        return agg

    def member_type(self, agg: "_Agg", name: str) -> Ty:
        """Type of a member; of one element if the member is an array."""
        m = agg.members[name]
        if m.ty is not None:
            return m.ty
        ct = m.ctype
        if ct.array_dims:
            if len(ct.array_dims) > 1:
                raise ZC64Error(f"multi-dimensional arrays are not supported yet (`{agg.name}.{name}`)")
            ct = replace(ct, array_dims=())
        if ct.kind in ("struct", "union") and not ct.name:
            # Give the unnamed member type a name of its own.
            inner = f"{agg.name}_{name}"
            element = "[0]" if m.ctype.array_dims else ""
            self.unnamed[inner] = (f"__typeof__((({agg.spelling} *)0)->{name}{element})", ct.inline_fields)
            return Ty("struct", ct.ptr_depth, ct.is_const, inner)
        return self.ty(ct)

    def struct_declarations(self, body: str) -> List[str]:
        """ZC declarations of the structs the module mentions."""
        mentioned = [n for n in dict.fromkeys(re.findall(r"\*(?:const )?\*?([A-Za-z_]\w*)\b", body)) if n in self.mentioned]
        out: List[str] = []
        for name in dict.fromkeys([*self.laid_out, *mentioned]):
            agg = self.laid_out.get(name)
            out.append(f"extern struct {name} {{")
            if agg is None:
                out.append("    _opaque: [u8; 1],  // only ever handled through a pointer")
            else:
                end = pads = 0
                for fname, ty in agg.named.items():
                    m = agg.members[fname]
                    if m.offset > end:
                        out.append(f"    _pad{pads}: [u8; {m.offset - end}],")
                        pads += 1
                    stored = f"u64,  // {ty.zc()}" if ty.is_address else f"{ty.zc()},"
                    out.append(f"    {_ident(fname)}: {stored}")
                    end = m.offset + m.size
                if agg.size > end or not agg.named:
                    out.append(f"    _pad{pads}: [u8; {max(agg.size - end, 1)}],")
            out.append("}")
            out.append("")
        return out

    def source_of(self, span) -> str:
        return "\n".join(self.source_lines[span.line - 1 : max(span.end_line, span.line)])

    def check_linkage(self, fn) -> None:
        """Fail on a linkage attribute that the ZC output would silently lose."""
        for match in _LINKAGE_ATTR_RE.finditer(self.header_of(fn.span)):
            if match.group(1) == "weak" and self.emits_symbol(fn) and fn.name not in self.referenced():
                continue  # written as `#[weak]`
            raise ZC64Error(f"attribute `{match.group(1)}` on `{fn.name}` is not supported yet")

    def is_weak(self, fn) -> bool:
        return any(m.group(1) == "weak" for m in _LINKAGE_ATTR_RE.finditer(self.header_of(fn.span)))

    def referenced(self) -> Set[str]:
        """Functions the file itself calls or takes the address of.

        A weak one would have to be reached through its symbol, so that a strong
        definition elsewhere replaces it for these uses too.
        """
        return {
            n.name for f in self.defined.values() for n in _walk(f.body)
            if isinstance(n, CIdent) and n.name in self.defined
        }

    def exported(self) -> List[str]:
        """Symbols the C source passed to `EXPORT_SYMBOL*`."""
        return self.addressable()

    def addressable(self) -> List[str]:
        """Functions named by `__ADDRESSABLE`, which is what `EXPORT_SYMBOL` expands to."""
        names: List[str] = []
        for g in self.unit.globals:
            if g.name.startswith("__UNIQUE_ID___addressable_"):
                for node in _walk(g.init):
                    if isinstance(node, CIdent) and (node.name in self.defined or node.name in self.globals):
                        names.append(node.name)
        return names

    def header_of(self, span) -> str:
        """Source text of a definition up to its body, for attributes the AST drops."""
        first = max(0, span.line - 3)
        lines = self.source_lines[first : span.line + 3]
        start = sum(len(line) + 1 for line in lines[: span.line - 1 - first])
        text = "\n".join(lines)
        brace = text.find("{", start)  # an earlier brace closes the previous definition
        return re.split(r"[;{}]", text if brace < 0 else text[:brace])[-1]

    def emits_symbol(self, fn) -> bool:
        """False for `static`, and for GNU89 `extern inline` which never makes one."""
        if fn.is_static:
            return False
        return not (fn.is_extern and fn.is_inline and "gnu_inline" in self.header_of(fn.span))

    def roots(self) -> List[str]:
        """Functions the object file needs by itself; the rest follow from their calls."""
        names = [
            name for name, f in self.defined.items()
            if self.emits_symbol(f) or _USED_ATTR_RE.search(self.header_of(f.span))
        ]
        return names + [name for name in self.addressable() if name in self.defined]

    def constant(self, e, name: str) -> int:
        """Value of an integer constant expression in a global initializer."""
        if isinstance(e, (CIntLit, CCharLit)):
            return e.value
        if isinstance(e, CIdent) and e.name in self.enum_values:
            return self.enum_values[e.name]
        if isinstance(e, CUnaryOp) and e.op in ("-", "+", "~", "!"):
            v = self.constant(e.operand, name)
            return {"-": -v, "+": v, "~": ~v, "!": int(not v)}[e.op]
        if isinstance(e, CBinOp) and e.op in ("+", "-", "*", "&", "|", "^", "<<", ">>"):
            a, b = self.constant(e.left, name), self.constant(e.right, name)
            ops = {"+": a.__add__, "-": a.__sub__, "*": a.__mul__, "&": a.__and__,
                   "|": a.__or__, "^": a.__xor__, "<<": a.__lshift__, ">>": a.__rshift__}
            return ops[e.op](b)
        raise ZC64Error(f"the initializer of global `{name}` is not supported yet")

    def use_global(self, name: str) -> "_Global":
        """Translate the declaration of a global the first time something needs it."""
        if name in self.used_globals:
            return self.used_globals[name]
        g = self.globals[name]
        defined, ct = _is_defined(g), g.type
        external = not g.is_static
        if external:
            _require_symbol(name)
        length: Optional[int] = None
        value = ""
        element = None
        if ct.array_dims:
            if len(ct.array_dims) != 1:
                raise ZC64Error(f"global `{name}`: multi-dimensional arrays are not supported yet")
            element = replace(ct, array_dims=())
        aggregate = (element or ct).kind in ("struct", "union") and not ct.ptr_depth
        if aggregate and not ct.name:
            # `static struct { .. } x;`: name the type after the variable.
            index = "[0]" if element else ""
            self.unnamed[f"{name}_t"] = (f"__typeof__({name}{index})", ct.inline_fields)
            element = element and replace(element, name=f"{name}_t")
            ct = replace(ct, name=f"{name}_t")
        ty = self.ty(element or ct)
        is_object = aggregate or (element is not None and not ty.is_int)
        zname = _ident(name)
        words = "" if g.is_static else ('pub extern "C" ' if defined else 'extern "C" ')
        var = _Global(zname, ty, None, not g.is_const, is_object=is_object)
        self.used_globals[name] = var  # first, as data may point back at itself
        section = g.link_section

        empty = g.init is None or isinstance(g.init, CInitList) and not g.init.items
        if is_object and name in self.static_locals and empty:
            # The compiler cannot be asked about a name the file does not have: all zero.
            count = None if element is None else ct.array_dims[0]
            if element is not None and not isinstance(count, int):
                raise ZC64Error(f"`static` array `{name}` needs a constant size")
            size = 8 * (count or 1) if ty.is_address else self.aggregate(ty.name).size * (count or 1)
            slots = max(1, (size + 7) // 8)
            value, zc_type = f"[0u64; {slots}]", f"u64[{slots}]"
            var.length = count
        elif is_object and defined:
            obj, asm, align, count = self.emitted(name, element is not None)
            value, zc_type = self.words_of(name, obj, asm, align)
            constant = g.is_const and not ct.ptr_depth  # in a section of its own
            var.mutable = not (constant or obj.section.startswith((".rodata", ".data.rel.ro")))
            var.length = count
            if not section and not _is_default_section(obj.section):
                section = obj.section
        elif is_object:  # defined elsewhere: only its address is known
            var.length = None if element is None else next((d for d in ct.array_dims if isinstance(d, int)), 0)
            zc_type = "u8"
            if element is None and not ct.ptr_depth:
                # With its real size, GCC does not take the accesses to be out of bounds.
                try:
                    zc_type = f"u8[{self.aggregate(ct.name).size}]"
                except ZC64Error:
                    pass  # an opaque type: nothing here reads it
        elif element is not None:
            items: Optional[List[int]] = []
            if isinstance(g.init, CStrLit):
                items = list(g.init.value.encode("latin-1")) + [0]
            elif isinstance(g.init, CInitList) and not any(g.init.designators):
                try:
                    items = [self.constant(item, name) for item in g.init.items]
                except ZC64Error:
                    items = None
            elif g.init is not None:
                items = None
            length = ct.array_dims[0] if isinstance(ct.array_dims[0], int) else None
            if items is None:  # designators or sizeof: take the bytes the compiler wrote
                obj, _, _, length = self.emitted(name, True)
                width = _INT_BITS[ty.base][0] // 8
                items = [int.from_bytes(obj.data[i : i + width], "little") for i in range(0, obj.size, width)]
                if obj.addresses:
                    raise ZC64Error(f"global `{name}`: addresses in an integer array are not supported yet")
            if length is None:
                if items:
                    length = len(items)
                elif defined:
                    raise ZC64Error(f"global `{name}`: an array of unknown size is not supported yet")
                else:
                    length = 0  # defined elsewhere: only its address is known
            if items:
                items = (items + [0] * length)[:length]  # C zero-fills and drops the extra NUL
                value = "[" + ", ".join(_lit(v, ty) for v in items) + "]"
            zc_type = f"{ty.base}[{length}]" if length else ty.base
            var.length = length
        else:
            if ty.is_address:
                if ty.base == "struct":
                    self.mentioned.add(ty.name)
                zc_type = "u64"
            else:
                zc_type = ty.zc()
            if ct.ptr_depth:
                var.mutable = True
            if g.init is not None:
                try:
                    v = self.constant(g.init, name)
                    if ty.is_address:
                        if v != 0:
                            raise ZC64Error("a pointer with a fixed address")
                    else:
                        value = ("true" if v else "false") if ty.base == "bool" else _lit(v, ty)
                except ZC64Error:
                    obj, asm, _, _ = self.emitted(name, False)
                    if 0 in obj.addresses:
                        if zc_type != "u64":
                            raise ZC64Error(f"the initializer of global `{name}` is not supported yet") from None
                        value = self.address_value(name, asm, *obj.addresses[0])
                    else:
                        number = int.from_bytes(obj.data, "little")
                        value = f"{number}u64" if ty.is_address else _lit(number, ty)
        decl = f"{words}static {'mut ' if var.mutable else ''}{zname}: {zc_type}"
        if value:
            decl += f" := {value}"
        lines = [decl]
        if section:
            lines.insert(0, f'#[link_section(section = "{section}")]')
        var.lines = tuple(lines)
        return var

    def emitted(self, name: str, is_array: bool) -> Tuple[DataObject, str, int, Optional[int]]:
        """What the C compiler writes for the global `name`.

        Returns its bytes, the assembly around them, its alignment and, for an
        array, its number of elements.
        """
        if not self.source:
            raise ZC64Error(f"the initializer of global `{name}` needs the C source (pass `source=`)")
        probe = [f"__alignof__({name})"]
        if is_array:
            probe.append(f"sizeof({name}) / sizeof(({name})[0])")
        try:
            numbers = ask_layout(self.source, probe)
            asm = compile_data(self.source, [name])
            obj = read_object(asm, name)
        except LayoutError as e:
            raise ZC64Error(str(e)) from None
        if re.search(rf"^\s*\.weak\s+{re.escape(name)}$", asm, re.M):
            raise ZC64Error(f"weak data is not supported yet (`{name}`)")
        return obj, asm, numbers[0], numbers[1] if is_array else None

    def words_of(self, name: str, obj: DataObject, asm: str, align: int) -> Tuple[str, str]:
        """(ZC initializer, ZC type) holding exactly the bytes and addresses of `obj`."""
        width = 8 if obj.addresses else min(align, 8)
        if align > 8 or not obj.size or obj.size % width or any(at % 8 for at in obj.addresses):
            raise ZC64Error(f"global `{name}`: its size or alignment is not supported yet")
        count = obj.size // width
        zc_type = f"u{8 * width}[{count}]"
        if not obj.addresses and not any(obj.data):
            return f"[0u{8 * width}; {count}]", zc_type
        values = [
            self.address_value(name, asm, *obj.addresses[at]) if at in obj.addresses
            else f"{int.from_bytes(obj.data[at : at + width], 'little')}u{8 * width}"
            for at in range(0, obj.size, width)
        ]
        return "[" + ", ".join(values) + "]", zc_type

    def address_value(self, name: str, asm: str, symbol: str, offset: int) -> str:
        """`addr_of(..)` for an address the compiler wrote into the global `name`."""
        tail = f", {offset}" if offset else ""
        if offset >= 0:
            if symbol.startswith(".L"):
                try:
                    text = string_at(asm, symbol)
                except LayoutError as e:
                    raise ZC64Error(str(e)) from None
                if all(32 <= b < 127 or b in (9, 10) for b in text):
                    escaped = text.decode().replace("\\", "\\\\").replace('"', '\\"')
                    return f'addr_of("{escaped}"{tail})'.replace("\n", "\\n").replace("\t", "\\t")
                raise ZC64Error(f"global `{name}` points at a string with unusual bytes: not supported yet")
            if symbol in self.defined:
                self.needed.add(symbol)
                return f"addr_of({_ident(symbol)}{tail})"
            if symbol in self.globals:
                return f"addr_of({self.use_global(symbol).name}{tail})"
            target = self.prototypes.get(symbol)
            if target is not None and not target.is_variadic and not symbol.startswith("__builtin_"):
                _require_symbol(symbol)
                self.externs[symbol] = (
                    [self.by_value(self.ty(p.type)) for p in target.params],
                    self.by_value(self.ty(target.ret_type)),
                )
                return f"addr_of({symbol}{tail})"
        raise ZC64Error(f"global `{name}` points at `{symbol}`, which is not supported yet")

    def object_pointer(self, name: str) -> Tuple[str, Ty]:
        """Pointer to a global struct, or to the first element of an array of them."""
        var = self.use_global(name)
        if var.ty.is_fnptr:
            raise ZC64Error(f"reading the array of function pointers `{name}` is not supported yet")
        ty = Ty(var.ty.base, var.ty.ptr + 1, var.ty.const, var.ty.name)
        spelled = ty.zc()
        if not var.mutable:  # read-only storage: the outermost pointer may not write
            ty = ty if var.ty.ptr else replace(ty, const=True)
            spelled = f"const *{var.ty.zc()}"
        return f"(as_ptr({var.name}) as {spelled})", ty

    def hoist_statics(self, function: str, node):
        """`node` with each `static` local turned into a global of its own."""
        if isinstance(node, tuple):
            out = tuple(self.hoist_statics(function, x) for x in node)
            return node if all(a is b for a, b in zip(node, out)) else out
        if not isinstance(node, (CExpr, CStmt)) or not is_dataclass(node):
            return node
        if isinstance(node, CBlock):
            stmts = []
            for st in node.stmts:  # `static int a, b;` arrives as a block, but declares in this one
                decls = isinstance(st, CBlock) and st.stmts and all(isinstance(x, CVarDecl) for x in st.stmts)
                stmts.extend(st.stmts if decls else (st,))
            for i, st in enumerate(stmts):
                if isinstance(st, CVarDecl) and st.is_static:
                    rest = tuple(stmts[i + 1 :])
                    if any(isinstance(n, CVarDecl) and n.name == st.name for n in _walk(rest)):
                        raise ZC64Error(f"`{st.name}` is declared again under a `static` in `{function}`")
                    name = self.static_local(function, st)
                    stmts[i + 1 :] = _renamed(rest, st.name, name)
                    stmts[i] = CEmptyStmt()
            if any(a is not b for a, b in zip(stmts, node.stmts)) or len(stmts) != len(node.stmts):
                node = replace(node, stmts=tuple(stmts))
        changes = {}
        for f in fields(node):
            value = getattr(node, f.name)
            other = self.hoist_statics(function, value)
            if other is not value:
                changes[f.name] = other
        return replace(node, **changes) if changes else node

    def static_local(self, function: str, st: CVarDecl) -> str:
        """Declare the global that stands for the `static` local `st`; returns its name."""
        name = base = f"{function}__{st.name}"
        count = 1
        while name in self.globals or name in self.defined:
            count += 1
            name = f"{base}{count}"
        # The declaration's own text, for the section the AST drops (`.data..once`).
        lines = self.source_lines[st.span.line - 1 : st.span.line + 2]
        text = "\n".join(lines)[st.span.col - 1 :].split(";", 1)[0] if lines else ""
        section = re.search(r'(?:\b|__)section(?:__)?\s*\(((?:\s*"[^"]*")+)\s*\)', text)
        if not section and re.search(r"(?:\b|__)section(?:__)?\s*\(", text):
            raise ZC64Error(f"section of the `static` local `{st.name}` in `{function}` is not understood")
        self.globals[name] = CGlobalVar(
            name=name, type=st.type, init=st.init, is_static=True, is_const=st.is_const, span=st.span,
            link_section="".join(re.findall(r'"([^"]*)"', section.group(1))) if section else "",
        )
        self.static_locals.add(name)
        return name

    def check_module_level(self) -> None:
        """Fail on what is neither a function nor a global: the object would lose it."""
        if any(".initcall" in line for line in self.source_lines):
            raise ZC64Error("initcalls are not supported yet")

    def translate(self) -> str:
        bodies: List[str] = []
        self.check_module_level()
        self.needed = set(self.roots())
        for name, g in self.globals.items():
            # What other files can see, and what a section collects, must exist.
            if _is_defined(g) and (not g.is_static or g.link_section):
                self.use_global(name)
        done: Dict[str, List[str]] = {}
        while self.needed - done.keys():
            # Source order, so that the output does not depend on hashing.
            name = next(f.name for f in self.unit.functions if f.name in self.needed - done.keys() and f.body is not None)
            fn = self.defined[name]
            self.check_linkage(fn)
            if self.emits_symbol(fn):
                _require_symbol(fn.name)
            done[name] = _Fn(self, fn).translate()
        for name in dict.fromkeys(f.name for f in self.unit.functions if f.body is not None):
            if name in done:
                bodies.extend(done[name])
                bodies.append("")
        head = [
            "// Generated by zclang.c_lift_zc64 from C (--abi=native64).",
            "// Faithful translation: same symbols and ABI. Bodies that only compute are checked;",
            "// the ones that follow pointers or use asm stay `raw`.",
        ]
        head += [f"// {macro}({args})" for macro, args in self.directives]
        head += [f"// export: {name}" for name in self.exported()]
        head.append("")
        head.extend(self.struct_declarations("\n".join(bodies + [str(self.externs)] ) + "\n" + "\n".join(
            f"*{t.name}" for params, ret in self.externs.values() for t in (*params, ret) if t.base == "struct")))
        # Source order: a linker section keeps the order its entries are emitted in.
        for name in self.globals:
            if name in self.used_globals:
                head.extend(self.used_globals[name].lines)
        if self.used_globals:
            head.append("")
        if self.externs:
            head.append('extern "C" {')
            for name, (params, ret) in self.externs.items():
                args = ", ".join(f"a{i}: {ty.zc()}" for i, ty in enumerate(params))
                if name in self.variadic:
                    args += ", ..."
                suffix = "" if ret.base == "void" and not ret.ptr else f" -> {ret.zc()}"
                head.append(f"    fn {_ident(name)}({args}){suffix}")
            head.append("}")
            head.append("")
        return "\n".join(head + bodies).rstrip() + "\n"


def translate_unit(unit: CLiftUnit, *, source: str = "") -> str:
    return Translator(unit, source).translate()
