"""Compile-time evaluation engine (`comptime if`, `comptime { ... }`, `comptime fn`) and import/cimport expansion."""

from __future__ import annotations

from dataclasses import dataclass
import math
from pathlib import Path
import platform
import struct
import sys
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple, Union

from zclang.ast import (
    ArrayFillExpr,
    ArrayInitEntry,
    ArrayLitExpr,
    ArrayRepeatExpr,
    AssignStmt,
    BinExpr,
    Block,
    BlockYieldStmt,
    BreakStmt,
    BytesLitExpr,
    CImportDecl,
    CSourceDecl,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ChanNewExpr,
    ClosureExpr,
    ComptimeBlockExpr,
    ComptimeIfExpr,
    ComptimeIfTop,
    CondInit,
    ConstDef,
    ContinueStmt,
    CtorPat,
    Expr,
    DeferStmt,
    ExprStmt,
    GhostStmt,
    FieldExpr,
    FixedArrayType,
    FlagsDef,
    FnDef,
    ForEachStmt,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    ImplBlock,
    ImportDecl,
    IncrementalViewDef,
    IndexExpr,
    LetStmt,
    LinkDecl,
    LitExpr,
    LitPat,
    MatchArm,
    MatchExpr,
    ParForStmt,
    ParReduceExpr,
    ParallelExpr,
    Pattern,
    PhaseDef,
    PrimType,
    Program,
    RangeExpr,
    RangePat,
    RawBlockExpr,
    RegionExpr,
    ReturnStmt,
    SizeofExpr,
    StateTransitionExpr,
    Stmt,
    StructLitExpr,
    SubSliceExpr,
    TableColumnDef,
    TableDef,
    TableStateDef,
    TernaryExpr,
    TopItem,
    TryExpr,
    TupleBind,
    TupleExpr,
    TupleIndexExpr,
    TuplePat,
    TypeExpr,
    UnaryExpr,
    UninitExpr,
    VarArrayLitExpr,
    VarArrayNewExpr,
    VarPat,
    WhileStmt,
    WildcardPat,
)
from zclang.cimport import find_cimport_header_with_root, parse_c_header
from zclang.errors import EXIT_CLI_IO, SourceSpan, ZcError
from zclang.parser import parse_source
from zclang.typesys import parse_int_prim_name


MAX_COMPTIME_STEPS = 100_000
MAX_COMPTIME_DEPTH = 64
MAX_COMPTIME_ARRAY_LEN = 65_536


@dataclass(frozen=True)
class TargetInfo:
    """Compile-time target metadata exposed as `target.*`."""

    os: str  # "linux" | "windows" | "macos"
    arch: str  # "x86_64" | "aarch64"
    ptr_bits: int = 64
    endian: str = "little"  # "little" | "big"


def resolve_target_info(
    *,
    target_os: str = "auto",
    target_arch: str = "auto",
    target_endian: str = "auto",
) -> TargetInfo:
    """Resolve CLI/host target metadata deterministically."""
    if target_os == "auto":
        sp = sys.platform.lower()
        if sp.startswith("win"):
            os_name = "windows"
        elif sp == "darwin":
            os_name = "macos"
        else:
            os_name = "linux"
    else:
        os_name = target_os

    if target_arch == "auto":
        mach = platform.machine().lower()
        if mach in ("aarch64", "arm64"):
            arch_name = "aarch64"
        else:
            arch_name = "x86_64"
    else:
        arch_name = target_arch

    if target_endian == "auto":
        endian_name = "big" if sys.byteorder == "big" else "little"
    else:
        endian_name = target_endian

    return TargetInfo(os=os_name, arch=arch_name, ptr_bits=64, endian=endian_name)


# ---------------------------------------------------------------------------
# Internal Comptime Value & Control Flow Signals
# ---------------------------------------------------------------------------


@dataclass
class _CtVal:
    val: Any
    ty_name: Optional[str] = None
    is_const: bool = False


class _BreakSignal(Exception):
    def __init__(self, label: Optional[str]) -> None:
        super().__init__()
        self.label = label


class _ContinueSignal(Exception):
    def __init__(self, label: Optional[str]) -> None:
        super().__init__()
        self.label = label


class _ReturnSignal(Exception):
    def __init__(self, value: _CtVal) -> None:
        super().__init__()
        self.value = value


class _YieldSignal(Exception):
    def __init__(self, value: _CtVal, label: Optional[str]) -> None:
        super().__init__()
        self.value = value
        self.label = label


def _int_bounds(ty_name: str) -> Optional[Tuple[int, int, bool, int]]:
    """Return `(lo, hi, is_signed, bits)` for `u1..u64` / `i1..i64`."""
    parsed = parse_int_prim_name(ty_name)
    if parsed is None:
        return None
    is_signed, bits = parsed
    if is_signed:
        return -(1 << (bits - 1)), (1 << (bits - 1)) - 1, True, bits
    return 0, (1 << bits) - 1, False, bits


def _wrap_int(val: int, ty_name: Optional[str]) -> int:
    info = _int_bounds(ty_name or "i64")
    if info is None:
        info = _int_bounds("i64")
    assert info is not None
    _lo, _hi, is_signed, bits = info
    mask = (1 << bits) - 1
    u = val & mask
    if is_signed and u >= (1 << (bits - 1)):
        return u - (1 << bits)
    return u


def _shift_width(ty_name: Optional[str]) -> int:
    info = _int_bounds(ty_name) if ty_name else None
    return info[3] if info is not None else 64


def _check_signed_comptime_bounds(
    val: int, ty_name: Optional[str], op: str, span: SourceSpan
) -> int:
    """Reject typed signed integer overflow in comptime with E2010 (matching runtime trap)."""
    if ty_name is None:
        return val
    info = _int_bounds(ty_name)
    if info is None:
        return val
    lo, hi, is_signed, _bits = info
    if not is_signed:
        return _wrap_int(val, ty_name)
    if val < lo or val > hi:
        raise ZcError.single(
            code="E2010",
            message=f"signed integer overflow in comptime `{op}`: {val} is outside `{ty_name}` range [{lo}, {hi}]",
            span=span,
        )
    return val


def _sat_int(val: int, ty_name: Optional[str]) -> int:
    info = _int_bounds(ty_name or "i64")
    if info is None:
        info = _int_bounds("i64")
    assert info is not None
    lo, hi, _is_signed, _bits = info
    if val < lo:
        return lo
    if val > hi:
        return hi
    return val


def _trunc_div(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def _trunc_rem(a: int, b: int) -> int:
    return a - _trunc_div(a, b) * b


def _round_ieee754(val: float, ty_name: Optional[str]) -> float:
    """Exact IEEE-754 binary32 (`f32`) or binary64 (`f64`) round-to-nearest-even."""
    if ty_name == "f32":
        try:
            return struct.unpack("<f", struct.pack("<f", float(val)))[0]
        except OverflowError:
            return math.copysign(math.inf, val)
    return struct.unpack("<d", struct.pack("<d", float(val)))[0]


def _float_to_lit_str(val: float, ty_name: Optional[str]) -> str:
    """Format a non-negative finite IEEE-754 float with exact round-trip precision."""
    av = abs(val)
    if ty_name == "f32":
        s = f"{av:.9g}"
        try:
            if struct.unpack("<f", struct.pack("<f", float(s)))[0] != av:
                s = repr(av)
        except OverflowError:
            s = repr(av)
    else:
        s = repr(av)
    if "." not in s and "e" not in s and "E" not in s:
        s += ".0"
    return s


def _clone_ct(cv: _CtVal) -> _CtVal:
    if isinstance(cv.val, list):
        return _CtVal([_clone_ct(el) for el in cv.val], cv.ty_name)
    if isinstance(cv.val, tuple):
        return _CtVal(tuple(_clone_ct(el) for el in cv.val), cv.ty_name)
    return _CtVal(cv.val, cv.ty_name)


def _ct_val_to_ast(
    cv: _CtVal,
    expected_type: Optional[TypeExpr],
    span: SourceSpan,
) -> Expr:
    """Lower a compile-time value back into a concrete ZC AST literal expression."""
    v = cv.val
    if v is None:
        return LitExpr(kind="unit", value=None, suffix=None, span=span)
    if isinstance(v, bool):
        return LitExpr(kind="bool", value=v, suffix=None, span=span)
    if isinstance(v, int):
        suf: Optional[str] = cv.ty_name
        if isinstance(expected_type, PrimType) and parse_int_prim_name(expected_type.name) is not None:
            suf = expected_type.name
        if suf is not None:
            bounds = _int_bounds(suf)
            if bounds is not None:
                lo, hi, _s, _b = bounds
                if v < lo or v > hi:
                    raise ZcError.single(
                        code="E2010",
                        message=f"comptime integer value {v} out of range for `{suf}` ([{lo}, {hi}])",
                        span=span,
                    )
        if v < 0:
            return UnaryExpr(
                op="-",
                operand=LitExpr(kind="int", value=-v, suffix=suf, span=span),
                span=span,
            )
        return LitExpr(kind="int", value=v, suffix=suf, span=span)
    if isinstance(v, float):
        suf_f: Optional[str] = cv.ty_name
        if isinstance(expected_type, PrimType) and expected_type.name in ("f32", "f64"):
            suf_f = expected_type.name
        rv = _round_ieee754(v, suf_f)
        if not math.isfinite(rv):
            raise ZcError.single(
                code="E2010",
                message=f"non-finite comptime floating-point result `{rv}`",
                span=span,
            )
        lit_s = _float_to_lit_str(rv, suf_f)
        if math.copysign(1.0, rv) < 0.0:
            return UnaryExpr(
                op="-",
                operand=LitExpr(kind="float", value=lit_s, suffix=suf_f, span=span),
                span=span,
            )
        return LitExpr(kind="float", value=lit_s, suffix=suf_f, span=span)
    if isinstance(v, str):
        return LitExpr(kind="str", value=v, suffix=None, span=span)
    if isinstance(v, bytes):
        return BytesLitExpr(value=v, span=span)
    if isinstance(v, list):
        elem_te: Optional[TypeExpr] = None
        if isinstance(expected_type, FixedArrayType):
            elem_te = expected_type.elem
        return ArrayLitExpr(
            elems=tuple(_ct_val_to_ast(el, elem_te, span) for el in v),
            span=span,
        )
    if isinstance(v, tuple):
        return TupleExpr(
            elems=tuple(_ct_val_to_ast(el, None, span) for el in v),
            span=span,
        )
    raise ZcError.single(
        code="E2010",
        message=f"unsupported comptime result value `{type(v).__name__}`",
        span=span,
    )


# ---------------------------------------------------------------------------
# Pure Comptime Interpreter
# ---------------------------------------------------------------------------


class ComptimeEvaluator:
    """Exact-integer pure compile-time evaluator with strict step & recursion limits."""

    def __init__(
        self,
        target: TargetInfo,
        *,
        consts: Optional[Dict[str, _CtVal]] = None,
        comptime_fns: Optional[Dict[str, FnDef]] = None,
        max_steps: int = MAX_COMPTIME_STEPS,
    ) -> None:
        self.target = target
        self.consts: Dict[str, _CtVal] = dict(consts or {})
        self.comptime_fns: Dict[str, FnDef] = dict(comptime_fns or {})
        self.max_steps = max_steps
        self.steps = 0
        self.depth = 0
        self.scopes: List[Dict[str, _CtVal]] = []

    def reset_budget(self) -> None:
        self.steps = 0
        self.depth = 0

    def _tick(self, span: SourceSpan) -> None:
        self.steps += 1
        if self.steps > self.max_steps:
            raise ZcError.single(
                code="E2010",
                message=f"comptime evaluation exceeded step limit ({self.max_steps}); possible infinite loop",
                span=span,
            )

    def _push_scope(self) -> None:
        self.scopes.append({})

    def _pop_scope(self) -> None:
        self.scopes.pop()

    def _lookup(self, name: str) -> Optional[_CtVal]:
        for sc in reversed(self.scopes):
            if name in sc:
                v = sc[name]
                if v.val is _NON_CONST_SENTINEL:
                    return None
                return v
        if name in self.consts:
            return _clone_ct(self.consts[name])
        return None

    def _assign_var(self, name: str, val: _CtVal, span: SourceSpan) -> None:
        for sc in reversed(self.scopes):
            if name in sc:
                if sc[name].is_const:
                    raise ZcError.single(
                        code="E2010",
                        message=f"cannot assign to immutable `const` variable `{name}` in comptime",
                        span=span,
                    )
                sc[name] = val
                return
        raise ZcError.single(
            code="E2010",
            message=f"cannot assign to non-local or unknown variable `{name}` in comptime",
            span=span,
        )

    def _coerce_for_type_expr(
        self, cv: _CtVal, ty_expr: Optional[TypeExpr], span: SourceSpan
    ) -> _CtVal:
        if ty_expr is None:
            return cv
        if isinstance(ty_expr, PrimType):
            if ty_expr.name == "bool":
                if not isinstance(cv.val, bool):
                    raise ZcError.single(
                        code="E2010",
                        message=f"comptime expected `bool`, found `{type(cv.val).__name__}`",
                        span=span,
                    )
                return _CtVal(cv.val, "bool")
            if ty_expr.name in ("f32", "f64"):
                if not isinstance(cv.val, float):
                    raise ZcError.single(
                        code="E2010",
                        message=f"comptime expected `{ty_expr.name}`, found `{type(cv.val).__name__}`",
                        span=span,
                    )
                return _CtVal(_round_ieee754(cv.val, ty_expr.name), ty_expr.name)
            bounds = _int_bounds(ty_expr.name)
            if bounds is not None:
                if isinstance(cv.val, bool) or not isinstance(cv.val, int):
                    raise ZcError.single(
                        code="E2010",
                        message=f"comptime expected `{ty_expr.name}`, found `{type(cv.val).__name__}`",
                        span=span,
                    )
                lo, hi, _s, _b = bounds
                if cv.val < lo or cv.val > hi:
                    raise ZcError.single(
                        code="E2010",
                        message=f"comptime value {cv.val} out of range for `{ty_expr.name}`",
                        span=span,
                    )
                return _CtVal(cv.val, ty_expr.name)
        if isinstance(ty_expr, FixedArrayType) and isinstance(cv.val, list):
            if isinstance(ty_expr.size, int) and len(cv.val) != ty_expr.size:
                raise ZcError.single(
                    code="E2010",
                    message=f"comptime array length mismatch: expected {ty_expr.size}, found {len(cv.val)}",
                    span=span,
                )
            return _CtVal(
                [self._coerce_for_type_expr(el, ty_expr.elem, span) for el in cv.val],
                None,
            )
        return cv

    def eval_bool_cond(self, expr: Expr) -> bool:
        self.reset_budget()
        res = self.eval_expr(expr)
        if not isinstance(res.val, bool):
            raise ZcError.single(
                code="E2010",
                message=f"`comptime if` condition must evaluate to `bool`, found `{type(res.val).__name__}`",
                span=expr.span,
            )
        return res.val

    def eval_block(self, block: Block, *, create_scope: bool = True) -> _CtVal:
        if create_scope:
            self._push_scope()
        try:
            for st in block.stmts:
                if isinstance(st, ExprStmt) and isinstance(st.expr, ComptimeIfExpr):
                    cur: Union[ComptimeIfExpr, Block, None] = st.expr
                    chosen: Optional[Block] = None
                    while isinstance(cur, ComptimeIfExpr):
                        cv = self.eval_expr(cur.cond)
                        if not isinstance(cv.val, bool):
                            raise ZcError.single(
                                code="E2010",
                                message="`comptime if` condition must evaluate to `bool`",
                                span=cur.cond.span,
                            )
                        if cv.val:
                            chosen = cur.then_block
                            break
                        cur = cur.else_branch
                    if chosen is None and isinstance(cur, Block):
                        chosen = cur
                    if chosen is not None:
                        self.eval_block(chosen, create_scope=False)
                    continue
                self.eval_stmt(st)
            if block.tail_expr is not None:
                return self.eval_expr(block.tail_expr)
            return _CtVal(None, None)
        except _YieldSignal as ys:
            if ys.label is None or ys.label == block.label:
                return ys.value
            raise
        finally:
            if create_scope:
                self._pop_scope()

    def eval_stmt(self, stmt: Stmt) -> None:
        self._tick(stmt.span)

        if isinstance(stmt, LetStmt):
            if stmt.init is None or stmt.is_uninit or isinstance(stmt.init, UninitExpr):
                self._bind_let(stmt.bind, _CtVal(0, None), stmt.span, is_const=stmt.is_const)
                return
            val = _clone_ct(self.eval_expr(stmt.init))
            val = self._coerce_for_type_expr(val, stmt.type_expr, stmt.span)
            self._bind_let(stmt.bind, val, stmt.span, is_const=stmt.is_const)
            return

        if isinstance(stmt, BlockYieldStmt):
            yval = self.eval_expr(stmt.value) if stmt.value is not None else _CtVal(None, None)
            raise _YieldSignal(_clone_ct(yval), stmt.label)

        if isinstance(stmt, AssignStmt):
            rhs = self.eval_expr(stmt.value)
            self._eval_assign(stmt.target, stmt.op, rhs, stmt.span)
            return

        if isinstance(stmt, ExprStmt):
            self.eval_expr(stmt.expr)
            return

        if isinstance(stmt, ReturnStmt):
            rval = self.eval_expr(stmt.value) if stmt.value is not None else _CtVal(None, None)
            raise _ReturnSignal(_clone_ct(rval))

        if isinstance(stmt, BreakStmt):
            raise _BreakSignal(stmt.label)

        if isinstance(stmt, ContinueStmt):
            raise _ContinueSignal(stmt.label)

        if isinstance(stmt, ForEachStmt):
            new_iter = self._lower_expr(stmt.iterable)
            self.ev._push_scope()
            self.ev.scopes[-1][stmt.var] = _CtVal(_NON_CONST_SENTINEL, None)
            try:
                new_invs = tuple(self._lower_expr(inv) for inv in stmt.invariants)
                new_body = self._lower_block(stmt.body)
            finally:
                self.ev._pop_scope()
            return ForEachStmt(
                var=stmt.var,
                iterable=new_iter,
                body=new_body,
                span=stmt.span,
                label=stmt.label,
                attrs=stmt.attrs,
                invariants=new_invs,
            )
        if isinstance(stmt, ForStmt):
            start_v = self._expect_int(self.eval_expr(stmt.start), stmt.start.span)
            end_v = self._expect_int(self.eval_expr(stmt.end), stmt.end.span)
            cur = start_v
            while (cur <= end_v) if stmt.inclusive else (cur < end_v):
                self._tick(stmt.span)
                self._push_scope()
                self.scopes[-1][stmt.var] = _CtVal(cur, "i64")
                try:
                    self.eval_block(stmt.body, create_scope=False)
                except _ContinueSignal as cs:
                    if cs.label is not None and cs.label != stmt.label:
                        raise
                except _BreakSignal as bs:
                    if bs.label is not None and bs.label != stmt.label:
                        raise
                    break
                finally:
                    self._pop_scope()
                cur += 1
            return

        if isinstance(stmt, WhileStmt):
            while True:
                self._tick(stmt.span)
                self._push_scope()
                try:
                    for ci in stmt.cond_inits:
                        cval = _clone_ct(self.eval_expr(ci.init))
                        cval = self._coerce_for_type_expr(cval, ci.type_expr, ci.span)
                        if ci.kind == "decl":
                            self.scopes[-1][ci.name] = cval
                        else:
                            self._assign_var(ci.name, cval, ci.span)
                    cond_v = self.eval_expr(stmt.cond)
                    if not isinstance(cond_v.val, bool):
                        raise ZcError.single(
                            code="E2010",
                            message="`while` condition in comptime must evaluate to `bool`",
                            span=stmt.cond.span,
                        )
                    if not cond_v.val:
                        break
                    try:
                        self.eval_block(stmt.body, create_scope=False)
                    except _ContinueSignal as cs:
                        if cs.label is not None and cs.label != stmt.label:
                            raise
                    except _BreakSignal as bs:
                        if bs.label is not None and bs.label != stmt.label:
                            raise
                        break
                finally:
                    self._pop_scope()
            return

        raise ZcError.single(
            code="E2010",
            message=f"unsupported statement `{type(stmt).__name__}` in comptime block",
            span=stmt.span,
        )

    def _bind_let(
        self, bind: Any, val: _CtVal, span: SourceSpan, *, is_const: bool = False
    ) -> None:
        if isinstance(bind, IdentBind):
            if not self.scopes:
                self._push_scope()
            self.scopes[-1][bind.name] = _CtVal(val.val, val.ty_name, is_const=is_const)
            return
        if isinstance(bind, TupleBind):
            if not isinstance(val.val, tuple) or len(val.val) != len(bind.elems):
                raise ZcError.single(
                    code="E2010",
                    message="tuple destructuring mismatch in comptime",
                    span=span,
                )
            for sub_b, sub_v in zip(bind.elems, val.val):
                self._bind_let(sub_b, sub_v, span, is_const=is_const)
            return
        raise ZcError.single(
            code="E2010",
            message="unsupported binding pattern in comptime",
            span=span,
        )

    def _eval_assign(
        self, target: Expr, op: Optional[str], rhs: _CtVal, span: SourceSpan
    ) -> None:
        if isinstance(target, IdentExpr):
            if op is None:
                cur = self._lookup(target.name)
                ty_n = cur.ty_name if cur is not None else rhs.ty_name
                new_val = _CtVal(_clone_ct(rhs).val, ty_n)
            else:
                cur = self._lookup(target.name)
                if cur is None:
                    raise ZcError.single(
                        code="E2010",
                        message=f"unknown variable `{target.name}` in comptime assignment",
                        span=span,
                    )
                res = self._apply_binop(op, cur, rhs, span)
                new_val = _CtVal(res.val, cur.ty_name or res.ty_name)
            if new_val.ty_name is not None and isinstance(new_val.val, int) and not isinstance(new_val.val, bool):
                bounds = _int_bounds(new_val.ty_name)
                if bounds is not None and (new_val.val < bounds[0] or new_val.val > bounds[1]):
                    raise ZcError.single(
                        code="E2010",
                        message=f"comptime value {new_val.val} out of range for `{new_val.ty_name}`",
                        span=span,
                    )
            elif new_val.ty_name in ("f32", "f64") and isinstance(new_val.val, float):
                new_val = _CtVal(_round_ieee754(new_val.val, new_val.ty_name), new_val.ty_name)
            self._assign_var(target.name, new_val, span)
            return

        if isinstance(target, IndexExpr):
            container = self._eval_lvalue_container(target.target, span)
            idx = self._expect_int(self.eval_expr(target.index), target.index.span)
            if not isinstance(container.val, list):
                raise ZcError.single(
                    code="E2010",
                    message="index assignment target in comptime must be an array",
                    span=target.span,
                )
            if idx < 0 or idx >= len(container.val):
                raise ZcError.single(
                    code="E2010",
                    message=f"comptime array index {idx} out of bounds (len={len(container.val)})",
                    span=target.span,
                )
            cur_el = container.val[idx]
            if op is None:
                new_el = _CtVal(_clone_ct(rhs).val, cur_el.ty_name or rhs.ty_name)
            else:
                res = self._apply_binop(op, cur_el, rhs, span)
                new_el = _CtVal(res.val, cur_el.ty_name or res.ty_name)
            if new_el.ty_name is not None and isinstance(new_el.val, int) and not isinstance(new_el.val, bool):
                bounds = _int_bounds(new_el.ty_name)
                if bounds is not None and (new_el.val < bounds[0] or new_el.val > bounds[1]):
                    raise ZcError.single(
                        code="E2010",
                        message=f"comptime value {new_el.val} out of range for `{new_el.ty_name}`",
                        span=span,
                    )
            elif new_el.ty_name in ("f32", "f64") and isinstance(new_el.val, float):
                new_el = _CtVal(_round_ieee754(new_el.val, new_el.ty_name), new_el.ty_name)
            container.val[idx] = new_el
            return

        raise ZcError.single(
            code="E2010",
            message="unsupported assignment target in comptime",
            span=span,
        )

    def _eval_lvalue_container(self, target: Expr, span: SourceSpan) -> _CtVal:
        if isinstance(target, IdentExpr):
            for sc in reversed(self.scopes):
                if target.name in sc:
                    if sc[target.name].is_const:
                        raise ZcError.single(
                            code="E2010",
                            message=f"cannot mutate immutable `const` variable `{target.name}` in comptime",
                            span=span,
                        )
                    return sc[target.name]
            raise ZcError.single(
                code="E2010",
                message=f"cannot mutate non-local variable `{target.name}` in comptime",
                span=span,
            )
        if isinstance(target, IndexExpr):
            parent = self._eval_lvalue_container(target.target, span)
            idx = self._expect_int(self.eval_expr(target.index), target.index.span)
            if not isinstance(parent.val, list) or idx < 0 or idx >= len(parent.val):
                raise ZcError.single(
                    code="E2010",
                    message="invalid nested array index in comptime",
                    span=span,
                )
            return parent.val[idx]
        raise ZcError.single(
            code="E2010",
            message="unsupported mutable lvalue in comptime",
            span=span,
        )

    def _expect_int(self, cv: _CtVal, span: SourceSpan) -> int:
        if isinstance(cv.val, bool) or not isinstance(cv.val, int):
            raise ZcError.single(
                code="E2010",
                message=f"expected integer in comptime expression, found `{type(cv.val).__name__}`",
                span=span,
            )
        return cv.val

    def _apply_binop(self, op: str, lv: _CtVal, rv: _CtVal, span: SourceSpan) -> _CtVal:
        if isinstance(lv.val, float) or isinstance(rv.val, float):
            if not (isinstance(lv.val, float) and isinstance(rv.val, float)):
                raise ZcError.single(
                    code="E2010",
                    message="cannot mix integer and floating-point operands in comptime without explicit cast",
                    span=span,
                )
            if lv.ty_name is not None and rv.ty_name is not None and lv.ty_name != rv.ty_name:
                raise ZcError.single(
                    code="E2010",
                    message=f"comptime float type mismatch: `{lv.ty_name}` vs `{rv.ty_name}`",
                    span=span,
                )
            fty = lv.ty_name or rv.ty_name
            lf = _round_ieee754(lv.val, fty)
            rf = _round_ieee754(rv.val, fty)
            if op == "==":
                return _CtVal(lf == rf, "bool")
            if op == "!=":
                return _CtVal(lf != rf, "bool")
            if op == "<":
                return _CtVal(lf < rf, "bool")
            if op == "<=":
                return _CtVal(lf <= rf, "bool")
            if op == ">":
                return _CtVal(lf > rf, "bool")
            if op == ">=":
                return _CtVal(lf >= rf, "bool")
            if op == "+":
                return _CtVal(_round_ieee754(lf + rf, fty), fty)
            if op == "-":
                return _CtVal(_round_ieee754(lf - rf, fty), fty)
            if op == "*":
                return _CtVal(_round_ieee754(lf * rf, fty), fty)
            if op == "/":
                if rf == 0.0:
                    raise ZcError.single(
                        code="E2010",
                        message="floating-point division by zero in comptime expression",
                        span=span,
                    )
                return _CtVal(_round_ieee754(lf / rf, fty), fty)
            raise ZcError.single(
                code="E2010",
                message=f"unsupported floating-point binary operator `{op}` in comptime expression",
                span=span,
            )

        if op in ("==", "!="):
            if isinstance(lv.val, str) and isinstance(rv.val, bytes):
                eq = lv.val.encode("utf-8") == rv.val
            elif isinstance(lv.val, bytes) and isinstance(rv.val, str):
                eq = lv.val == rv.val.encode("utf-8")
            else:
                eq = (lv.val == rv.val) and (type(lv.val) is type(rv.val))
            return _CtVal(eq if op == "==" else not eq, "bool")

        if op in ("<", "<=", ">", ">="):
            li = self._expect_int(lv, span)
            ri = self._expect_int(rv, span)
            if op == "<":
                return _CtVal(li < ri, "bool")
            if op == "<=":
                return _CtVal(li <= ri, "bool")
            if op == ">":
                return _CtVal(li > ri, "bool")
            return _CtVal(li >= ri, "bool")

        li = self._expect_int(lv, span)
        ri = self._expect_int(rv, span)
        ty = lv.ty_name or rv.ty_name

        if op == "+":
            return _CtVal(_check_signed_comptime_bounds(li + ri, ty, "+", span), ty)
        if op == "-":
            return _CtVal(_check_signed_comptime_bounds(li - ri, ty, "-", span), ty)
        if op == "*":
            return _CtVal(_check_signed_comptime_bounds(li * ri, ty, "*", span), ty)
        if op == "/":
            if ri == 0:
                raise ZcError.single(
                    code="E2010",
                    message="division by zero in comptime expression",
                    span=span,
                )
            return _CtVal(_check_signed_comptime_bounds(_trunc_div(li, ri), ty, "/", span), ty)
        if op == "%":
            if ri == 0:
                raise ZcError.single(
                    code="E2010",
                    message="modulo by zero in comptime expression",
                    span=span,
                )
            return _CtVal(_check_signed_comptime_bounds(_trunc_rem(li, ri), ty, "%", span), ty)
        if op == "+%":
            return _CtVal(_wrap_int(li + ri, ty), ty)
        if op == "-%":
            return _CtVal(_wrap_int(li - ri, ty), ty)
        if op == "*%":
            return _CtVal(_wrap_int(li * ri, ty), ty)
        if op == "+|":
            return _CtVal(_sat_int(li + ri, ty), ty)
        if op == "-|":
            return _CtVal(_sat_int(li - ri, ty), ty)
        if op == "&":
            return _CtVal(li & ri, ty)
        if op == "|":
            return _CtVal(li | ri, ty)
        if op == "^":
            return _CtVal(li ^ ri, ty)
        if op == "<<":
            if ri < 0 or ri >= _shift_width(ty):
                raise ZcError.single(
                    code="E2010",
                    message=f"shift count {ri} out of bounds in comptime expression",
                    span=span,
                )
            res = li << ri
            if ty is not None:
                res = _wrap_int(res, ty)
            return _CtVal(res, ty)
        if op == ">>":
            if ri < 0 or ri >= _shift_width(ty):
                raise ZcError.single(
                    code="E2010",
                    message=f"shift count {ri} out of bounds in comptime expression",
                    span=span,
                )
            return _CtVal(li >> ri, ty)

        raise ZcError.single(
            code="E2010",
            message=f"unsupported binary operator `{op}` in comptime expression",
            span=span,
        )

    def eval_expr(self, expr: Expr) -> _CtVal:
        self._tick(expr.span)

        if isinstance(expr, LitExpr):
            if expr.kind == "int":
                return _CtVal(expr.value, expr.suffix)
            if expr.kind == "byte":
                return _CtVal(expr.value, "u8")
            if expr.kind == "float":
                fv = float(str(expr.value).replace("_", ""))
                return _CtVal(_round_ieee754(fv, expr.suffix), expr.suffix)
            if expr.kind == "bool":
                return _CtVal(expr.value, "bool")
            if expr.kind == "str":
                return _CtVal(expr.value, "cstr")
            if expr.kind == "unit":
                return _CtVal(None, None)
            raise ZcError.single(
                code="E2010",
                message=f"unsupported literal kind `{expr.kind}` in comptime expression",
                span=expr.span,
            )

        if isinstance(expr, BytesLitExpr):
            return _CtVal(expr.value, "bytes")

        if isinstance(expr, IdentExpr):
            val = self._lookup(expr.name)
            if val is not None:
                return val
            raise ZcError.single(
                code="E2010",
                message=f"non-constant identifier `{expr.name}` cannot be evaluated at comptime",
                span=expr.span,
            )

        if isinstance(expr, FieldExpr):
            if isinstance(expr.target, IdentExpr) and expr.target.name == "target":
                if expr.field == "os":
                    return _CtVal(self.target.os, "cstr")
                if expr.field == "arch":
                    return _CtVal(self.target.arch, "cstr")
                if expr.field == "ptr_bits":
                    return _CtVal(self.target.ptr_bits, "i64")
                if expr.field == "endian":
                    return _CtVal(self.target.endian, "cstr")
                raise ZcError.single(
                    code="E2010",
                    message=f"unknown `target` metadata field `{expr.field}` (expected `os`, `arch`, `ptr_bits`, or `endian`)",
                    span=expr.span,
                )
            tgt = self.eval_expr(expr.target)
            if expr.field == "len" and isinstance(tgt.val, (list, str, bytes)):
                return _CtVal(len(tgt.val), "i64")
            raise ZcError.single(
                code="E2010",
                message=f"unsupported field access `.{expr.field}` in comptime expression",
                span=expr.span,
            )

        if isinstance(expr, UnaryExpr):
            opv = self.eval_expr(expr.operand)
            if expr.op == "-":
                if isinstance(opv.val, float):
                    return _CtVal(_round_ieee754(-opv.val, opv.ty_name), opv.ty_name)
                iv = self._expect_int(opv, expr.operand.span)
                return _CtVal(_check_signed_comptime_bounds(-iv, opv.ty_name, "unary -", expr.span), opv.ty_name)
            if expr.op == "~":
                iv = self._expect_int(opv, expr.operand.span)
                if opv.ty_name is not None:
                    return _CtVal(_wrap_int(~iv, opv.ty_name), opv.ty_name)
                return _CtVal(~iv, None)
            if expr.op == "!":
                if not isinstance(opv.val, bool):
                    raise ZcError.single(
                        code="E2010",
                        message="logical negation requires `bool` in comptime",
                        span=expr.span,
                    )
                return _CtVal(not opv.val, "bool")
            raise ZcError.single(
                code="E2010",
                message=f"unsupported unary operator `{expr.op}` in comptime",
                span=expr.span,
            )

        if isinstance(expr, BinExpr):
            if expr.op == "&&":
                lv = self.eval_expr(expr.left)
                if not isinstance(lv.val, bool):
                    raise ZcError.single(
                        code="E2010",
                        message="`and`/`&&` requires `bool` operand in comptime",
                        span=expr.left.span,
                    )
                if not lv.val:
                    return _CtVal(False, "bool")
                rv = self.eval_expr(expr.right)
                if not isinstance(rv.val, bool):
                    raise ZcError.single(
                        code="E2010",
                        message="`and`/`&&` requires `bool` operand in comptime",
                        span=expr.right.span,
                    )
                return _CtVal(rv.val, "bool")
            if expr.op == "||":
                lv = self.eval_expr(expr.left)
                if not isinstance(lv.val, bool):
                    raise ZcError.single(
                        code="E2010",
                        message="`or`/`||` requires `bool` operand in comptime",
                        span=expr.left.span,
                    )
                if lv.val:
                    return _CtVal(True, "bool")
                rv = self.eval_expr(expr.right)
                if not isinstance(rv.val, bool):
                    raise ZcError.single(
                        code="E2010",
                        message="`or`/`||` requires `bool` operand in comptime",
                        span=expr.right.span,
                    )
                return _CtVal(rv.val, "bool")
            lv = self.eval_expr(expr.left)
            rv = self.eval_expr(expr.right)
            return self._apply_binop(expr.op, lv, rv, expr.span)

        if isinstance(expr, ChainedCmpExpr):
            prev = self.eval_expr(expr.operands[0])
            for op, nxt_e in zip(expr.ops, expr.operands[1:]):
                nxt = self.eval_expr(nxt_e)
                res = self._apply_binop(op, prev, nxt, expr.span)
                if not res.val:
                    return _CtVal(False, "bool")
                prev = nxt
            return _CtVal(True, "bool")

        if isinstance(expr, TernaryExpr):
            cv = self.eval_expr(expr.cond)
            if not isinstance(cv.val, bool):
                raise ZcError.single(
                    code="E2010",
                    message="ternary condition must be `bool` in comptime",
                    span=expr.cond.span,
                )
            return self.eval_expr(expr.then_expr if cv.val else expr.else_expr)

        if isinstance(expr, CastExpr):
            sv = self.eval_expr(expr.expr)
            if isinstance(expr.target_type, PrimType):
                tname = expr.target_type.name
                if tname == "bool":
                    return _CtVal(bool(sv.val), "bool")
                if tname in ("f32", "f64"):
                    if isinstance(sv.val, float):
                        return _CtVal(_round_ieee754(sv.val, tname), tname)
                    if not isinstance(sv.val, bool) and isinstance(sv.val, int):
                        return _CtVal(_round_ieee754(float(sv.val), tname), tname)
                    raise ZcError.single(
                        code="E2010",
                        message=f"cannot cast `{type(sv.val).__name__}` to `{tname}` in comptime",
                        span=expr.span,
                    )
                if parse_int_prim_name(tname) is not None:
                    if isinstance(sv.val, bool):
                        iv = 1 if sv.val else 0
                    elif isinstance(sv.val, float):
                        if not math.isfinite(sv.val):
                            raise ZcError.single(
                                code="E2010",
                                message="cannot cast non-finite float to integer in comptime",
                                span=expr.span,
                            )
                        iv = int(sv.val)
                    else:
                        iv = self._expect_int(sv, expr.expr.span)
                    return _CtVal(_wrap_int(iv, tname), tname)
            raise ZcError.single(
                code="E2010",
                message="unsupported cast target in comptime expression",
                span=expr.span,
            )

        if isinstance(expr, ArrayRepeatExpr):
            val = self.eval_expr(expr.value)
            if isinstance(expr.count, int):
                cnt = expr.count
            else:
                cv = self._lookup(expr.count)
                if cv is None or isinstance(cv.val, bool) or not isinstance(cv.val, int):
                    raise ZcError.single(
                        code="E2010",
                        message=f"non-constant array repeat count `{expr.count}` in comptime",
                        span=expr.span,
                    )
                cnt = cv.val
            if cnt < 0 or cnt > MAX_COMPTIME_ARRAY_LEN:
                raise ZcError.single(
                    code="E2010",
                    message=f"comptime array length {cnt} out of allowed bounds [0, {MAX_COMPTIME_ARRAY_LEN}]",
                    span=expr.span,
                )
            return _CtVal([_clone_ct(val) for _ in range(cnt)], None)

        if isinstance(expr, ArrayLitExpr):
            return _CtVal([_clone_ct(self.eval_expr(el)) for el in expr.elems], None)

        if isinstance(expr, TupleExpr):
            return _CtVal(tuple(_clone_ct(self.eval_expr(el)) for el in expr.elems), None)

        if isinstance(expr, TupleIndexExpr):
            tv = self.eval_expr(expr.target)
            if not isinstance(tv.val, tuple) or expr.index < 0 or expr.index >= len(tv.val):
                raise ZcError.single(
                    code="E2010",
                    message=f"invalid tuple index `.{expr.index}` in comptime",
                    span=expr.span,
                )
            return _clone_ct(tv.val[expr.index])

        if isinstance(expr, IndexExpr):
            arr = self.eval_expr(expr.target)
            idx = self._expect_int(self.eval_expr(expr.index), expr.index.span)
            if isinstance(arr.val, bytes):
                if idx < 0 or idx >= len(arr.val):
                    raise ZcError.single(
                        code="E2010",
                        message=f"comptime byte string index {idx} out of bounds (len={len(arr.val)})",
                        span=expr.span,
                    )
                return _CtVal(arr.val[idx], "u8")
            if not isinstance(arr.val, list):
                raise ZcError.single(
                    code="E2010",
                    message="index target in comptime must be a fixed array",
                    span=expr.target.span,
                )
            if idx < 0 or idx >= len(arr.val):
                raise ZcError.single(
                    code="E2010",
                    message=f"comptime array index {idx} out of bounds (len={len(arr.val)})",
                    span=expr.span,
                )
            return _clone_ct(arr.val[idx])

        if isinstance(expr, Block):
            return self.eval_block(expr, create_scope=True)

        if isinstance(expr, ComptimeBlockExpr):
            return self.eval_block(expr.body, create_scope=True)

        if isinstance(expr, (IfExpr, ComptimeIfExpr)):
            self._push_scope()
            try:
                if isinstance(expr, IfExpr):
                    for ci in expr.cond_inits:
                        cval = _clone_ct(self.eval_expr(ci.init))
                        cval = self._coerce_for_type_expr(cval, ci.type_expr, ci.span)
                        if ci.kind == "decl":
                            self.scopes[-1][ci.name] = cval
                        else:
                            self._assign_var(ci.name, cval, ci.span)
                cv = self.eval_expr(expr.cond)
                if not isinstance(cv.val, bool):
                    raise ZcError.single(
                        code="E2010",
                        message="`if` condition in comptime must evaluate to `bool`",
                        span=expr.cond.span,
                    )
                if cv.val:
                    return self.eval_block(expr.then_block, create_scope=False)
                if expr.else_branch is not None:
                    return self.eval_expr(expr.else_branch)
                return _CtVal(None, None)
            finally:
                self._pop_scope()

        if isinstance(expr, MatchExpr):
            scrut = self.eval_expr(expr.scrutinee)
            for arm in expr.arms:
                binds: Dict[str, _CtVal] = {}
                if self._match_pattern(arm.pattern, scrut, binds):
                    self._push_scope()
                    self.scopes[-1].update(binds)
                    try:
                        return self.eval_expr(arm.body)
                    finally:
                        self._pop_scope()
            raise ZcError.single(
                code="E2010",
                message="non-exhaustive `switch`/`match` during comptime evaluation",
                span=expr.span,
            )

        if isinstance(expr, CallExpr):
            return self._eval_call(expr)

        raise ZcError.single(
            code="E2010",
            message=f"non-constant or impure expression `{type(expr).__name__}` cannot be evaluated at comptime",
            span=expr.span,
        )

    def _match_pattern(
        self, pat: Pattern, val: _CtVal, binds: Dict[str, _CtVal]
    ) -> bool:
        if isinstance(pat, WildcardPat):
            return True
        if isinstance(pat, LitPat):
            return (val.val == pat.value) and (type(val.val) is type(pat.value))
        if isinstance(pat, RangePat):
            if isinstance(val.val, bool) or not isinstance(val.val, int):
                return False
            lo = int(pat.start.value)
            hi = int(pat.end.value)
            return (lo <= val.val <= hi) if pat.inclusive else (lo <= val.val < hi)
        if isinstance(pat, VarPat):
            binds[pat.name] = _clone_ct(val)
            return True
        if isinstance(pat, TuplePat):
            if not isinstance(val.val, tuple) or len(val.val) != len(pat.elems):
                return False
            for sp, sv in zip(pat.elems, val.val):
                if not self._match_pattern(sp, sv, binds):
                    return False
            return True
        return False

    def _eval_call(self, expr: CallExpr) -> _CtVal:
        if isinstance(expr.callee, IdentExpr):
            name = expr.callee.name
            # Functional integer/float/bool casts (`u8(x)`, `i32(x)`, `f32(x)`, `f64(x)`, etc.)
            if name in ("f32", "f64") and len(expr.args) == 1:
                av = self.eval_expr(expr.args[0])
                if isinstance(av.val, float):
                    return _CtVal(_round_ieee754(av.val, name), name)
                if not isinstance(av.val, bool) and isinstance(av.val, int):
                    return _CtVal(_round_ieee754(float(av.val), name), name)
                raise ZcError.single(
                    code="E2010",
                    message=f"cannot cast `{type(av.val).__name__}` to `{name}` in comptime",
                    span=expr.span,
                )
            if parse_int_prim_name(name) is not None and len(expr.args) == 1:
                av = self.eval_expr(expr.args[0])
                if isinstance(av.val, bool):
                    iv = 1 if av.val else 0
                elif isinstance(av.val, float):
                    if not math.isfinite(av.val):
                        raise ZcError.single(
                            code="E2010",
                            message="cannot cast non-finite float to integer in comptime",
                            span=expr.span,
                        )
                    iv = int(av.val)
                else:
                    iv = self._expect_int(av, expr.args[0].span)
                return _CtVal(_wrap_int(iv, name), name)
            if name == "bool" and len(expr.args) == 1:
                av = self.eval_expr(expr.args[0])
                return _CtVal(bool(av.val), "bool")

            # Pure math builtins (exact integer and exact IEEE-754 float)
            if name == "min" and len(expr.args) == 2:
                a = self.eval_expr(expr.args[0])
                b = self.eval_expr(expr.args[1])
                if isinstance(a.val, float) and isinstance(b.val, float):
                    fty = a.ty_name or b.ty_name
                    af, bf = _round_ieee754(a.val, fty), _round_ieee754(b.val, fty)
                    return _CtVal(af if af <= bf else bf, fty)
                ai = self._expect_int(a, expr.args[0].span)
                bi = self._expect_int(b, expr.args[1].span)
                return _CtVal(ai if ai <= bi else bi, a.ty_name or b.ty_name)
            if name == "max" and len(expr.args) == 2:
                a = self.eval_expr(expr.args[0])
                b = self.eval_expr(expr.args[1])
                if isinstance(a.val, float) and isinstance(b.val, float):
                    fty = a.ty_name or b.ty_name
                    af, bf = _round_ieee754(a.val, fty), _round_ieee754(b.val, fty)
                    return _CtVal(af if af >= bf else bf, fty)
                ai = self._expect_int(a, expr.args[0].span)
                bi = self._expect_int(b, expr.args[1].span)
                return _CtVal(ai if ai >= bi else bi, a.ty_name or b.ty_name)
            if name == "clamp" and len(expr.args) == 3:
                x = self.eval_expr(expr.args[0])
                lo = self.eval_expr(expr.args[1])
                hi = self.eval_expr(expr.args[2])
                if isinstance(x.val, float) and isinstance(lo.val, float) and isinstance(hi.val, float):
                    fty = x.ty_name or lo.ty_name or hi.ty_name
                    xf, lof, hif = _round_ieee754(x.val, fty), _round_ieee754(lo.val, fty), _round_ieee754(hi.val, fty)
                    res_f = lof if xf < lof else (hif if xf > hif else xf)
                    return _CtVal(res_f, fty)
                xi = self._expect_int(x, expr.args[0].span)
                loi = self._expect_int(lo, expr.args[1].span)
                hii = self._expect_int(hi, expr.args[2].span)
                res = loi if xi < loi else (hii if xi > hii else xi)
                return _CtVal(res, x.ty_name or lo.ty_name or hi.ty_name)
            if name in ("abs", "fabs", "fabsf") and len(expr.args) == 1:
                x = self.eval_expr(expr.args[0])
                if isinstance(x.val, float):
                    fty = "f32" if name == "fabsf" else x.ty_name
                    return _CtVal(_round_ieee754(abs(x.val), fty), fty)
                xi = self._expect_int(x, expr.args[0].span)
                res = _check_signed_comptime_bounds(-xi if xi < 0 else xi, x.ty_name, "abs", expr.span)
                return _CtVal(res, x.ty_name)
            if name in ("sqrt", "sqrtf", "floor", "ceil", "sin", "cos") and len(expr.args) == 1:
                x = self.eval_expr(expr.args[0])
                if not isinstance(x.val, float):
                    raise ZcError.single(
                        code="E2010",
                        message=f"`{name}` in comptime expects a floating-point argument",
                        span=expr.args[0].span,
                    )
                fty = "f32" if name == "sqrtf" else x.ty_name
                xf = _round_ieee754(x.val, fty)
                if name in ("sqrt", "sqrtf"):
                    if xf < 0.0:
                        raise ZcError.single(
                            code="E2010",
                            message=f"`{name}` domain error on negative value in comptime",
                            span=expr.args[0].span,
                        )
                    return _CtVal(_round_ieee754(math.sqrt(xf), fty), fty)
                if name == "floor":
                    return _CtVal(_round_ieee754(float(math.floor(xf)), fty), fty)
                if name == "ceil":
                    return _CtVal(_round_ieee754(float(math.ceil(xf)), fty), fty)
                if name == "sin":
                    return _CtVal(_round_ieee754(math.sin(xf), fty), fty)
                return _CtVal(_round_ieee754(math.cos(xf), fty), fty)
            if name == "select" and len(expr.args) == 3:
                c = self.eval_expr(expr.args[0])
                if not isinstance(c.val, bool):
                    raise ZcError.single(
                        code="E2010",
                        message="`select` condition must be `bool` in comptime",
                        span=expr.args[0].span,
                    )
                a = self.eval_expr(expr.args[1])
                b = self.eval_expr(expr.args[2])
                return _clone_ct(a if c.val else b)
            if name == "len" and len(expr.args) == 1:
                a = self.eval_expr(expr.args[0])
                if isinstance(a.val, (list, str)):
                    return _CtVal(len(a.val), "i64")
                raise ZcError.single(
                    code="E2010",
                    message="`len` in comptime expects an array or string",
                    span=expr.args[0].span,
                )

            if name in self.comptime_fns:
                return self.call_comptime_fn(self.comptime_fns[name], expr.args, expr.span)

            raise ZcError.single(
                code="E2010",
                message=f"cannot call non-comptime function `{name}` during comptime evaluation",
                span=expr.span,
            )

        raise ZcError.single(
            code="E2010",
            message="unsupported call expression in comptime",
            span=expr.span,
        )

    def call_comptime_fn(
        self, fdef: FnDef, arg_exprs: Tuple[Expr, ...], call_span: SourceSpan
    ) -> _CtVal:
        self._tick(call_span)
        if len(arg_exprs) != len(fdef.params):
            raise ZcError.single(
                code="E2010",
                message=f"comptime function `{fdef.name}` expects {len(fdef.params)} argument(s), found {len(arg_exprs)}",
                span=call_span,
            )
        if self.depth >= MAX_COMPTIME_DEPTH:
            raise ZcError.single(
                code="E2010",
                message=f"comptime recursion depth exceeded ({MAX_COMPTIME_DEPTH}) calling `{fdef.name}`",
                span=call_span,
            )
        arg_vals = [
            self._coerce_for_type_expr(_clone_ct(self.eval_expr(ae)), p.type_expr, ae.span)
            for ae, p in zip(arg_exprs, fdef.params)
        ]
        saved_scopes = self.scopes
        self.scopes = [{}]
        for p, av in zip(fdef.params, arg_vals):
            self.scopes[0][p.name] = av
        self.depth += 1
        try:
            try:
                res = self.eval_block(fdef.body, create_scope=False)
            except _ReturnSignal as rs:
                res = rs.value
            return self._coerce_for_type_expr(res, fdef.return_type, call_span)
        finally:
            self.depth -= 1
            self.scopes = saved_scopes


# ---------------------------------------------------------------------------
# Import / CImport Expansion & Full Program Comptime Lowering
# ---------------------------------------------------------------------------


def _find_zc_import_path(
    rel_path: str, cur_dir: Path, include_dirs: Sequence[str], stdlib_dir: Path
) -> Optional[Path]:
    candidates = [rel_path]
    if not rel_path.endswith(".zc"):
        candidates.append(f"{rel_path}.zc")
    for rel in candidates:
        cand = (cur_dir / rel).resolve()
        if cand.is_file():
            return cand
        for inc in include_dirs:
            cand_inc = (Path(inc) / rel).resolve()
            if cand_inc.is_file():
                return cand_inc
        if stdlib_dir.is_dir():
            cand_std = (stdlib_dir / rel).resolve()
            if cand_std.is_file():
                return cand_std
    return None


def _find_csource_path(
    rel_path: str, cur_dir: Path, include_dirs: Sequence[str], csrc_dir: Path
) -> Optional[Path]:
    """Resolve `csource \"path.c\"` relative to declaring `.zc` file, `-I` dirs, or `<repo_root>/csrc`."""
    cand = (cur_dir / rel_path).resolve()
    if cand.is_file():
        return cand
    for inc in include_dirs:
        cand_inc = (Path(inc).resolve() / rel_path).resolve()
        if cand_inc.is_file():
            return cand_inc
    if csrc_dir.is_dir():
        cand_csrc = (csrc_dir.resolve() / rel_path).resolve()
        if cand_csrc.is_file():
            return cand_csrc
    return None


def _expr_has_comptime(expr: Expr, comptime_fn_names: Set[str]) -> bool:
    if isinstance(expr, (ComptimeIfExpr, ComptimeBlockExpr)):
        return True
    if isinstance(expr, CallExpr):
        if isinstance(expr.callee, IdentExpr) and expr.callee.name in comptime_fn_names:
            return True
        if _expr_has_comptime(expr.callee, comptime_fn_names):
            return True
        return any(_expr_has_comptime(a, comptime_fn_names) for a in expr.args)
    if isinstance(expr, BinExpr):
        return _expr_has_comptime(expr.left, comptime_fn_names) or _expr_has_comptime(
            expr.right, comptime_fn_names
        )
    if isinstance(expr, UnaryExpr):
        return _expr_has_comptime(expr.operand, comptime_fn_names)
    if isinstance(expr, CastExpr):
        return _expr_has_comptime(expr.expr, comptime_fn_names)
    if isinstance(expr, ArrayLitExpr):
        return any(_expr_has_comptime(e, comptime_fn_names) for e in expr.elems)
    if isinstance(expr, ArrayRepeatExpr):
        return _expr_has_comptime(expr.value, comptime_fn_names)
    if isinstance(expr, TupleExpr):
        return any(_expr_has_comptime(e, comptime_fn_names) for e in expr.elems)
    if isinstance(expr, IfExpr):
        if _expr_has_comptime(expr.cond, comptime_fn_names):
            return True
        if _block_has_comptime(expr.then_block, comptime_fn_names):
            return True
        if expr.else_branch is not None and _expr_has_comptime(expr.else_branch, comptime_fn_names):
            return True
        return False
    if isinstance(expr, Block):
        return _block_has_comptime(expr, comptime_fn_names)
    return False


def _block_has_comptime(block: Block, comptime_fn_names: Set[str]) -> bool:
    for st in block.stmts:
        if isinstance(st, LetStmt) and st.init is not None and _expr_has_comptime(st.init, comptime_fn_names):
            return True
        if isinstance(st, BlockYieldStmt) and st.value is not None and _expr_has_comptime(st.value, comptime_fn_names):
            return True
        if isinstance(st, ExprStmt) and _expr_has_comptime(st.expr, comptime_fn_names):
            return True
        if isinstance(st, ReturnStmt) and st.value is not None and _expr_has_comptime(
            st.value, comptime_fn_names
        ):
            return True
    return block.tail_expr is not None and _expr_has_comptime(block.tail_expr, comptime_fn_names)


_NON_CONST_SENTINEL = object()


class _ComptimeLowerer:
    """Rewrites AST nodes by pruning `comptime if` and lowering `comptime { ... }` / `comptime fn` calls."""

    def __init__(self, evaluator: ComptimeEvaluator) -> None:
        self.ev = evaluator

    def _collect_bind_names(self, bind: Any, out: List[str]) -> None:
        if isinstance(bind, IdentBind):
            out.append(bind.name)
        elif isinstance(bind, TupleBind):
            for el in bind.elems:
                self._collect_bind_names(el, out)

    def _collect_pat_names(self, pat: Pattern, out: List[str]) -> None:
        if isinstance(pat, VarPat):
            out.append(pat.name)
        elif isinstance(pat, TuplePat):
            for el in pat.elems:
                self._collect_pat_names(el, out)
        elif isinstance(pat, CtorPat):
            for el in pat.args:
                self._collect_pat_names(el, out)

    def lower_program(
        self,
        items: Sequence[TopItem],
        prog_span: SourceSpan,
        cimport_headers: Tuple[str, ...],
        csource_files: Tuple[str, ...] = (),
        link_libs: Tuple[str, ...] = (),
    ) -> Program:
        out_items: List[TopItem] = []
        for item in items:
            if isinstance(item, FnDef):
                if item.is_comptime:
                    continue
                out_items.append(self._lower_fn(item))
            elif isinstance(item, ImplBlock):
                out_items.append(
                    ImplBlock(
                        attrs=item.attrs,
                        generic_params=item.generic_params,
                        target_name=item.target_name,
                        methods=tuple(self._lower_fn(m) for m in item.methods if not m.is_comptime),
                        span=item.span,
                    )
                )
            elif isinstance(item, ConstDef):
                new_init = self._lower_expr(item.init, expected_type=item.type_expr)
                new_cd = ConstDef(
                    attrs=item.attrs,
                    name=item.name,
                    type_expr=item.type_expr,
                    init=new_init,
                    span=item.span,
                    is_pub=item.is_pub,
                )
                # Refresh const in evaluator so later items can see comptime-evaluated consts
                try:
                    self.ev.reset_budget()
                    cv = self.ev.eval_expr(new_init)
                    cv = self.ev._coerce_for_type_expr(cv, item.type_expr, item.span)
                    self.ev.consts[item.name] = cv
                except ZcError:
                    pass
                out_items.append(new_cd)
            elif isinstance(item, TableDef):
                new_cap = self._lower_expr(item.capacity) if item.capacity is not None else None
                out_items.append(
                    TableDef(
                        attrs=item.attrs,
                        name=item.name,
                        states=item.states,
                        columns=item.columns,
                        span=item.span,
                        is_pub=item.is_pub,
                        capacity=new_cap,
                    )
                )
            elif isinstance(item, PhaseDef):
                self.ev._push_scope()
                for p in item.params:
                    self.ev.scopes[-1][p.name] = _CtVal(_NON_CONST_SENTINEL, None)
                try:
                    new_body = self._lower_block(item.body)
                finally:
                    self.ev._pop_scope()
                out_items.append(
                    PhaseDef(
                        attrs=item.attrs,
                        name=item.name,
                        params=item.params,
                        reads=item.reads,
                        writes=item.writes,
                        transitions=item.transitions,
                        body=new_body,
                        span=item.span,
                        is_pub=item.is_pub,
                        exec_space=item.exec_space,
                        every=item.every,
                        after=item.after,
                        optional=item.optional,
                    )
                )
            else:
                out_items.append(item)
        return Program(
            items=tuple(out_items),
            span=prog_span,
            cimport_headers=cimport_headers,
            csource_files=csource_files,
            link_libs=link_libs,
        )

    def _lower_fn(self, fdef: FnDef) -> FnDef:
        self.ev._push_scope()
        for p in fdef.params:
            self.ev.scopes[-1][p.name] = _CtVal(_NON_CONST_SENTINEL, None)
        try:
            new_reqs = tuple(self._lower_expr(r) for r in fdef.requires)
            self.ev.scopes[-1]["result"] = _CtVal(_NON_CONST_SENTINEL, None)
            new_enss = tuple(self._lower_expr(e) for e in fdef.ensures)
            body = self._lower_block(fdef.body)
        finally:
            self.ev._pop_scope()
        return FnDef(
            attrs=fdef.attrs,
            name=fdef.name,
            params=fdef.params,
            return_type=fdef.return_type,
            body=body,
            span=fdef.span,
            is_pub=fdef.is_pub,
            extern_abi=fdef.extern_abi,
            generic_params=fdef.generic_params,
            impl_target=fdef.impl_target,
            is_comptime=False,
            requires=new_reqs,
            ensures=new_enss,
        )

    def _lower_block(self, block: Block) -> Block:
        self.ev._push_scope()
        try:
            new_stmts: List[Stmt] = []
            for st in block.stmts:
                if isinstance(st, ExprStmt) and isinstance(st.expr, ComptimeIfExpr):
                    chosen = self._select_comptime_if(st.expr)
                    if chosen is not None:
                        lowered_chosen = self._lower_block(chosen)
                        new_stmts.extend(lowered_chosen.stmts)
                        if lowered_chosen.tail_expr is not None:
                            new_stmts.append(
                                ExprStmt(
                                    expr=lowered_chosen.tail_expr,
                                    span=lowered_chosen.tail_expr.span,
                                )
                            )
                        # Propagate local consts / runtime shadows declared in spliced branch
                        for sub_st in lowered_chosen.stmts:
                            if isinstance(sub_st, LetStmt):
                                self._record_let_in_lower_scope(sub_st)
                    continue
                lowered_st = self._lower_stmt(st)
                if isinstance(lowered_st, LetStmt):
                    self._record_let_in_lower_scope(lowered_st)
                new_stmts.append(lowered_st)

            new_tail: Optional[Expr] = None
            if block.tail_expr is not None:
                new_tail = self._lower_expr(block.tail_expr)
            return Block(stmts=tuple(new_stmts), tail_expr=new_tail, span=block.span, label=block.label)
        finally:
            self.ev._pop_scope()

    def _record_let_in_lower_scope(self, stmt: LetStmt) -> None:
        if stmt.is_const and stmt.init is not None and isinstance(stmt.bind, IdentBind):
            try:
                self.ev.reset_budget()
                cv = self.ev.eval_expr(stmt.init)
                cv = self.ev._coerce_for_type_expr(cv, stmt.type_expr, stmt.span)
                self.ev.scopes[-1][stmt.bind.name] = cv
                return
            except ZcError:
                pass
        names: List[str] = []
        self._collect_bind_names(stmt.bind, names)
        for nm in names:
            self.ev.scopes[-1][nm] = _CtVal(_NON_CONST_SENTINEL, None)

    def _select_comptime_if(self, expr: ComptimeIfExpr) -> Optional[Block]:
        cur: Union[ComptimeIfExpr, Block, None] = expr
        while isinstance(cur, ComptimeIfExpr):
            if self.ev.eval_bool_cond(cur.cond):
                return cur.then_block
            cur = cur.else_branch
        return cur

    def _lower_cond_inits(self, inits: Tuple[CondInit, ...]) -> Tuple[CondInit, ...]:
        return tuple(
            CondInit(
                kind=ci.kind,
                name=ci.name,
                type_expr=ci.type_expr,
                init=self._lower_expr(ci.init, expected_type=ci.type_expr),
                span=ci.span,
            )
            for ci in inits
        )

    def _lower_stmt(self, stmt: Stmt) -> Stmt:
        if isinstance(stmt, LetStmt):
            return LetStmt(
                attrs=stmt.attrs,
                bind=stmt.bind,
                type_expr=stmt.type_expr,
                init=(
                    self._lower_expr(stmt.init, expected_type=stmt.type_expr)
                    if stmt.init is not None
                    else None
                ),
                span=stmt.span,
                is_const=stmt.is_const,
                is_uninit=stmt.is_uninit,
            )
        if isinstance(stmt, BlockYieldStmt):
            return BlockYieldStmt(
                value=self._lower_expr(stmt.value) if stmt.value is not None else None,
                span=stmt.span,
                label=stmt.label,
            )
        if isinstance(stmt, AssignStmt):
            return AssignStmt(
                target=self._lower_expr(stmt.target),  # type: ignore[arg-type]
                value=self._lower_expr(stmt.value),
                span=stmt.span,
                op=stmt.op,
            )
        if isinstance(stmt, WhileStmt):
            self.ev._push_scope()
            try:
                new_inits: List[CondInit] = []
                for ci in stmt.cond_inits:
                    l_init = self._lower_expr(ci.init, expected_type=ci.type_expr)
                    if ci.kind == "decl":
                        self.ev.scopes[-1][ci.name] = _CtVal(_NON_CONST_SENTINEL, None)
                    new_inits.append(
                        CondInit(
                            kind=ci.kind,
                            name=ci.name,
                            type_expr=ci.type_expr,
                            init=l_init,
                            span=ci.span,
                        )
                    )
                new_cond = self._lower_expr(stmt.cond)
                new_invs = tuple(self._lower_expr(inv) for inv in stmt.invariants)
                new_dec = self._lower_expr(stmt.decreases) if stmt.decreases is not None else None
                new_body = self._lower_block(stmt.body)
            finally:
                self.ev._pop_scope()
            return WhileStmt(
                cond=new_cond,
                body=new_body,
                span=stmt.span,
                label=stmt.label,
                cond_inits=tuple(new_inits),
                is_bare_decl_cond=stmt.is_bare_decl_cond,
                attrs=stmt.attrs,
                invariants=new_invs,
                decreases=new_dec,
                repeat_guard=stmt.repeat_guard,
            )
        if isinstance(stmt, ForEachStmt):
            new_iter = self._lower_expr(stmt.iterable)
            self.ev._push_scope()
            self.ev.scopes[-1][stmt.var] = _CtVal(_NON_CONST_SENTINEL, None)
            try:
                new_invs = tuple(self._lower_expr(inv) for inv in stmt.invariants)
                new_body = self._lower_block(stmt.body)
            finally:
                self.ev._pop_scope()
            return ForEachStmt(
                var=stmt.var,
                iterable=new_iter,
                body=new_body,
                span=stmt.span,
                label=stmt.label,
                attrs=stmt.attrs,
                invariants=new_invs,
            )
        if isinstance(stmt, ForStmt):
            new_start = self._lower_expr(stmt.start)
            new_end = self._lower_expr(stmt.end)
            self.ev._push_scope()
            self.ev.scopes[-1][stmt.var] = _CtVal(_NON_CONST_SENTINEL, None)
            try:
                new_invs = tuple(self._lower_expr(inv) for inv in stmt.invariants)
                new_dec = self._lower_expr(stmt.decreases) if stmt.decreases is not None else None
                new_body = self._lower_block(stmt.body)
            finally:
                self.ev._pop_scope()
            return ForStmt(
                var=stmt.var,
                start=new_start,
                end=new_end,
                body=new_body,
                span=stmt.span,
                label=stmt.label,
                inclusive=stmt.inclusive,
                attrs=stmt.attrs,
                invariants=new_invs,
                decreases=new_dec,
            )
        if isinstance(stmt, ParForStmt):
            new_start = self._lower_expr(stmt.start)
            new_end = self._lower_expr(stmt.end)
            new_gidx = self._lower_expr(stmt.gpu_index) if stmt.gpu_index is not None else None
            new_tile = self._lower_expr(stmt.tile) if stmt.tile is not None else None
            new_halo = self._lower_expr(stmt.halo) if stmt.halo is not None else None
            new_threads = self._lower_expr(stmt.threads) if stmt.threads is not None else None
            self.ev._push_scope()
            self.ev.scopes[-1][stmt.var] = _CtVal(_NON_CONST_SENTINEL, None)
            try:
                new_body = self._lower_block(stmt.body)
            finally:
                self.ev._pop_scope()
            return ParForStmt(
                var=stmt.var,
                start=new_start,
                end=new_end,
                body=new_body,
                span=stmt.span,
                inclusive=stmt.inclusive,
                attrs=stmt.attrs,
                exec_space=stmt.exec_space,
                gpu_index=new_gidx,
                tile=new_tile,
                halo=new_halo,
                threads=new_threads,
            )
        if isinstance(stmt, ReturnStmt):
            return ReturnStmt(
                value=self._lower_expr(stmt.value) if stmt.value is not None else None,
                span=stmt.span,
            )
        if isinstance(stmt, DeferStmt):
            return DeferStmt(
                body=self._lower_block(stmt.body),
                is_errdefer=stmt.is_errdefer,
                span=stmt.span,
            )
        if isinstance(stmt, GhostStmt):
            return GhostStmt(body=self._lower_block(stmt.body), span=stmt.span)
        if isinstance(stmt, ExprStmt):
            return ExprStmt(expr=self._lower_expr(stmt.expr), span=stmt.span)
        return stmt

    def _lower_expr(
        self, expr: Expr, *, expected_type: Optional[TypeExpr] = None
    ) -> Expr:
        if isinstance(expr, ComptimeIfExpr):
            chosen = self._select_comptime_if(expr)
            if chosen is None:
                return LitExpr(kind="unit", value=None, suffix=None, span=expr.span)
            return self._lower_block(chosen)

        if isinstance(expr, ComptimeBlockExpr):
            self.ev.reset_budget()
            res = self.ev.eval_block(expr.body, create_scope=True)
            res = self.ev._coerce_for_type_expr(res, expected_type, expr.span)
            return _ct_val_to_ast(res, expected_type, expr.span)

        if isinstance(expr, CallExpr):
            if (
                isinstance(expr.callee, IdentExpr)
                and expr.callee.name in self.ev.comptime_fns
            ):
                self.ev.reset_budget()
                res = self.ev.call_comptime_fn(
                    self.ev.comptime_fns[expr.callee.name], expr.args, expr.span
                )
                res = self.ev._coerce_for_type_expr(res, expected_type, expr.span)
                return _ct_val_to_ast(res, expected_type, expr.span)
            return CallExpr(
                callee=self._lower_expr(expr.callee),
                args=tuple(self._lower_expr(a) for a in expr.args),
                span=expr.span,
                turbofish_args=expr.turbofish_args,
            )

        if isinstance(expr, Block):
            return self._lower_block(expr)
        if isinstance(expr, IfExpr):
            self.ev._push_scope()
            try:
                new_inits: List[CondInit] = []
                for ci in expr.cond_inits:
                    l_init = self._lower_expr(ci.init, expected_type=ci.type_expr)
                    if ci.kind == "decl":
                        self.ev.scopes[-1][ci.name] = _CtVal(_NON_CONST_SENTINEL, None)
                    new_inits.append(
                        CondInit(
                            kind=ci.kind,
                            name=ci.name,
                            type_expr=ci.type_expr,
                            init=l_init,
                            span=ci.span,
                        )
                    )
                new_cond = self._lower_expr(expr.cond)
                new_then = self._lower_block(expr.then_block)
            finally:
                self.ev._pop_scope()
            new_else = (
                self._lower_expr(expr.else_branch)  # type: ignore[arg-type]
                if expr.else_branch is not None
                else None
            )
            return IfExpr(
                cond=new_cond,
                then_block=new_then,
                else_branch=new_else,
                span=expr.span,
                branch_hint=expr.branch_hint,
                cond_inits=tuple(new_inits),
                is_bare_decl_cond=expr.is_bare_decl_cond,
                must_diverge=expr.must_diverge,
            )
        if isinstance(expr, MatchExpr):
            new_scrut = self._lower_expr(expr.scrutinee)
            new_arms: List[MatchArm] = []
            for arm in expr.arms:
                pat_names: List[str] = []
                self._collect_pat_names(arm.pattern, pat_names)
                self.ev._push_scope()
                for pn in pat_names:
                    self.ev.scopes[-1][pn] = _CtVal(_NON_CONST_SENTINEL, None)
                try:
                    new_arm_body = self._lower_expr(arm.body)
                finally:
                    self.ev._pop_scope()
                new_arms.append(
                    MatchArm(
                        pattern=arm.pattern,
                        body=new_arm_body,
                        span=arm.span,
                    )
                )
            return MatchExpr(
                scrutinee=new_scrut,
                arms=tuple(new_arms),
                span=expr.span,
            )
        if isinstance(expr, RegionExpr):
            return RegionExpr(body=self._lower_block(expr.body), span=expr.span)
        if isinstance(expr, RawBlockExpr):
            return RawBlockExpr(body=self._lower_block(expr.body), span=expr.span)
        if isinstance(expr, ParallelExpr):
            return ParallelExpr(
                left=self._lower_expr(expr.left),
                right=self._lower_expr(expr.right),
                shared=self._lower_expr(expr.shared),
                span=expr.span,
            )
        if isinstance(expr, ClosureExpr):
            self.ev._push_scope()
            for cp in expr.params:
                self.ev.scopes[-1][cp.name] = _CtVal(_NON_CONST_SENTINEL, None)
            try:
                new_cbody = self._lower_expr(expr.body)
            finally:
                self.ev._pop_scope()
            return ClosureExpr(
                params=expr.params,
                return_type=expr.return_type,
                body=new_cbody,
                span=expr.span,
            )
        if isinstance(expr, BinExpr):
            return BinExpr(
                op=expr.op,
                left=self._lower_expr(expr.left),
                right=self._lower_expr(expr.right),
                span=expr.span,
            )
        if isinstance(expr, ChainedCmpExpr):
            return ChainedCmpExpr(
                operands=tuple(self._lower_expr(o) for o in expr.operands),
                ops=expr.ops,
                span=expr.span,
            )
        if isinstance(expr, TernaryExpr):
            return TernaryExpr(
                cond=self._lower_expr(expr.cond),
                then_expr=self._lower_expr(expr.then_expr, expected_type=expected_type),
                else_expr=self._lower_expr(expr.else_expr, expected_type=expected_type),
                span=expr.span,
            )
        if isinstance(expr, UnaryExpr):
            return UnaryExpr(
                op=expr.op,
                operand=self._lower_expr(expr.operand),
                span=expr.span,
            )
        if isinstance(expr, TryExpr):
            return TryExpr(expr=self._lower_expr(expr.expr), span=expr.span)
        if isinstance(expr, StructLitExpr):
            return StructLitExpr(
                name=expr.name,
                fields=tuple((fn, self._lower_expr(fe)) for fn, fe in expr.fields),
                span=expr.span,
            )
        if isinstance(expr, IndexExpr):
            return IndexExpr(
                target=self._lower_expr(expr.target),
                index=self._lower_expr(expr.index),
                span=expr.span,
            )
        if isinstance(expr, SubSliceExpr):
            return SubSliceExpr(
                target=self._lower_expr(expr.target),
                start=self._lower_expr(expr.start),
                end=self._lower_expr(expr.end),
                is_mut=expr.is_mut,
                span=expr.span,
                inclusive=expr.inclusive,
            )
        if isinstance(expr, FieldExpr):
            return FieldExpr(
                target=self._lower_expr(expr.target),
                field=expr.field,
                span=expr.span,
            )
        if isinstance(expr, TupleIndexExpr):
            return TupleIndexExpr(
                target=self._lower_expr(expr.target),
                index=expr.index,
                span=expr.span,
            )
        if isinstance(expr, CastExpr):
            return CastExpr(
                expr=self._lower_expr(expr.expr),
                target_type=expr.target_type,
                span=expr.span,
            )
        if isinstance(expr, VarArrayNewExpr):
            return VarArrayNewExpr(
                elem_type=expr.elem_type,
                cap=self._lower_expr(expr.cap),
                span=expr.span,
            )
        if isinstance(expr, VarArrayLitExpr):
            return VarArrayLitExpr(
                elem_type=expr.elem_type,
                elems=tuple(self._lower_expr(e) for e in expr.elems),
                span=expr.span,
            )
        if isinstance(expr, ArrayRepeatExpr):
            return ArrayRepeatExpr(
                value=self._lower_expr(expr.value),
                count=expr.count,
                span=expr.span,
            )
        if isinstance(expr, ArrayLitExpr):
            return ArrayLitExpr(
                elems=tuple(self._lower_expr(e) for e in expr.elems),
                span=expr.span,
            )
        if isinstance(expr, ArrayFillExpr):
            return ArrayFillExpr(
                prefix=tuple(self._lower_expr(e) for e in expr.prefix),
                entries=tuple(
                    ArrayInitEntry(
                        start=self._lower_expr(ent.start),
                        end=self._lower_expr(ent.end) if ent.end is not None else None,
                        inclusive=ent.inclusive,
                        value=self._lower_expr(ent.value),
                        span=ent.span,
                    )
                    for ent in expr.entries
                ),
                fill=self._lower_expr(expr.fill) if expr.fill is not None else None,
                span=expr.span,
            )
        if isinstance(expr, RangeExpr):
            return RangeExpr(
                start=self._lower_expr(expr.start),
                end=self._lower_expr(expr.end),
                span=expr.span,
                inclusive=expr.inclusive,
            )
        if isinstance(expr, ParReduceExpr):
            new_s = self._lower_expr(expr.start)
            new_e = self._lower_expr(expr.end)
            new_gidx = self._lower_expr(expr.gpu_index) if expr.gpu_index is not None else None
            new_tile = self._lower_expr(expr.tile) if expr.tile is not None else None
            new_halo = self._lower_expr(expr.halo) if expr.halo is not None else None
            new_threads = self._lower_expr(expr.threads) if expr.threads is not None else None
            self.ev._push_scope()
            self.ev.scopes[-1][expr.var] = _CtVal(_NON_CONST_SENTINEL, None)
            try:
                new_b = self._lower_block(expr.body)
            finally:
                self.ev._pop_scope()
            return ParReduceExpr(
                op=expr.op,
                var=expr.var,
                start=new_s,
                end=new_e,
                body=new_b,
                span=expr.span,
                inclusive=expr.inclusive,
                exec_space=expr.exec_space,
                gpu_index=new_gidx,
                tile=new_tile,
                halo=new_halo,
                threads=new_threads,
            )
        if isinstance(expr, ChanNewExpr):
            return ChanNewExpr(
                elem_type=expr.elem_type,
                producers=(
                    self._lower_expr(expr.producers)
                    if expr.producers is not None
                    else None
                ),
                cap=self._lower_expr(expr.cap),
                span=expr.span,
            )
        if isinstance(expr, TupleExpr):
            return TupleExpr(
                elems=tuple(self._lower_expr(e) for e in expr.elems),
                span=expr.span,
            )
        return expr


def expand_imports_cimports_and_comptime(
    prog: Program,
    filename: str = "<input>",
    *,
    include_dirs: Sequence[str] = (),
    stdlib_dir: Path,
    csrc_dir: Path,
    target: Optional[TargetInfo] = None,
    cimport_preprocess: bool = False,
    cimport_cc: Optional[str] = None,
    cimport_defines: Sequence[str] = (),
    dep_tracker: Optional[Dict[str, List[Path]]] = None,
) -> Tuple[Program, Tuple[Path, ...]]:
    """Expand `import`, `cimport`, `csource`, `link`, top-level `comptime if`, `comptime fn`, and `comptime { ... }`."""
    tgt = target if target is not None else resolve_target_info()
    evaluator = ComptimeEvaluator(tgt)

    merged: List[TopItem] = []
    loaded_zc: Set[Path] = set()
    zc_stack: List[Path] = []
    loaded_c_headers: Set[Path] = set()
    cimport_const_vals: Dict[str, int] = {}
    cimport_headers: List[str] = list(prog.cimport_headers)
    cimport_header_dirs: List[Path] = []
    seen_header_dirs: Set[Path] = set()
    csource_files: List[str] = list(prog.csource_files)
    seen_csources: Set[Path] = {Path(p).resolve() for p in csource_files}
    module_links: Dict[Path, List[str]] = {}

    def _dedupe_links_last(libs: Sequence[str]) -> List[str]:
        seen: Set[str] = set()
        rev: List[str] = []
        for lb in reversed(libs):
            if lb not in seen:
                seen.add(lb)
                rev.append(lb)
        rev.reverse()
        return rev

    is_virtual = filename.startswith("<") and filename.endswith(">")
    if is_virtual:
        root_dir = Path.cwd().resolve()
        root_key: Optional[Path] = None
    else:
        root_key = Path(filename).resolve()
        root_dir = root_key.parent
        zc_stack.append(root_key)
        if dep_tracker is not None:
            dep_tracker.setdefault("zc_files", []).append(root_key)

    def _register_header_dir(d: Path) -> None:
        rd = d.resolve()
        if rd not in seen_header_dirs:
            seen_header_dirs.add(rd)
            cimport_header_dirs.append(rd)

    def _process_items(
        items: Sequence[TopItem],
        cur_dir: Path,
        own_links: List[str],
        imported_links: List[str],
    ) -> None:
        # Pre-register any `comptime fn` in this item list so earlier `comptime if` / `const` can call them
        for it in items:
            if isinstance(it, FnDef) and it.is_comptime:
                evaluator.comptime_fns[it.name] = it

        for item in items:
            if isinstance(item, ComptimeIfTop):
                cond_val = evaluator.eval_bool_cond(item.cond)
                branch = item.then_items if cond_val else item.else_items
                _process_items(branch, cur_dir, own_links, imported_links)
                continue

            if isinstance(item, ImportDecl):
                target_path = _find_zc_import_path(item.path, cur_dir, include_dirs, stdlib_dir)
                if target_path is None:
                    expected_p = (cur_dir / item.path).resolve()
                    raise ZcError.single(
                        code="E0002",
                        message=f"cannot find imported module `{item.path}` (looked at `{expected_p}`)",
                        span=item.span,
                        exit_code=EXIT_CLI_IO,
                    )
                if target_path in zc_stack:
                    chain = " -> ".join(p.name for p in (*zc_stack, target_path))
                    raise ZcError.single(
                        code="E1009",
                        message=f"circular import detected: `{chain}`",
                        span=item.span,
                    )
                if target_path in loaded_zc:
                    imported_links.extend(module_links.get(target_path, ()))
                    continue
                try:
                    imp_src = target_path.read_text(encoding="utf-8")
                except OSError as exc:
                    raise ZcError.single(
                        code="E0002",
                        message=f"cannot read imported module `{target_path}`: {exc}",
                        span=item.span,
                        exit_code=EXIT_CLI_IO,
                    ) from exc
                imp_prog = parse_source(imp_src, filename=str(target_path))
                if dep_tracker is not None:
                    dep_tracker.setdefault("zc_files", []).append(target_path)
                child_own: List[str] = list(imp_prog.link_libs)
                child_imp: List[str] = []
                zc_stack.append(target_path)
                _process_items(imp_prog.items, target_path.parent, child_own, child_imp)
                zc_stack.pop()
                loaded_zc.add(target_path)
                child_links = _dedupe_links_last([*child_own, *child_imp])
                module_links[target_path] = child_links
                imported_links.extend(child_links)
                continue

            if isinstance(item, CSourceDecl):
                found_cs = _find_csource_path(item.path, cur_dir, include_dirs, csrc_dir)
                if found_cs is None:
                    expected_c = (cur_dir / item.path).resolve()
                    raise ZcError.single(
                        code="E0002",
                        message=f"cannot find C source `{item.path}` for `csource` (looked at `{expected_c}`, `-I` dirs, and `{csrc_dir}`)",
                        span=item.span,
                        exit_code=EXIT_CLI_IO,
                    )
                if dep_tracker is not None and item.span is not None:
                    # C code can run on its own (constructors): `[caps]` needs to know who adds it.
                    dep_tracker.setdefault("c_attach", []).append((item.span.file, "csource", item.path, item.span))
                canon_cs = found_cs.resolve()
                if canon_cs not in seen_csources:
                    seen_csources.add(canon_cs)
                    csource_files.append(str(canon_cs))
                continue

            if isinstance(item, LinkDecl):
                if dep_tracker is not None and item.span is not None:
                    # C code can run on its own (constructors): `[caps]` needs to know who adds it.
                    dep_tracker.setdefault("c_attach", []).append((item.span.file, "link", item.lib, item.span))
                own_links.append(item.lib)
                continue

            if isinstance(item, CImportDecl):
                found_hdr = find_cimport_header_with_root(item.path, cur_dir, include_dirs, csrc_dir)
                if found_hdr is None:
                    expected_h = (cur_dir / item.path).resolve()
                    raise ZcError.single(
                        code="E0002",
                        message=f"cannot find C header `{item.path}` for `cimport` (looked at `{expected_h}`, `-I` dirs, and `{csrc_dir}`)",
                        span=item.span,
                        exit_code=EXIT_CLI_IO,
                    )
                if dep_tracker is not None and item.span is not None:
                    # C code can run on its own (constructors): `[caps]` needs to know who adds it.
                    dep_tracker.setdefault("c_attach", []).append((item.span.file, "cimport", item.path, item.span))
                hdr_path, inc_root = found_hdr
                canon = hdr_path.resolve()
                if canon in loaded_c_headers:
                    continue
                loaded_c_headers.add(canon)
                if dep_tracker is not None:
                    dep_tracker.setdefault("c_headers", []).append(canon)
                res = parse_c_header(
                    canon,
                    include_name=item.path,
                    span=item.span,
                    preprocess=cimport_preprocess,
                    cc=cimport_cc,
                    include_dirs=(*include_dirs, str(inc_root), str(csrc_dir)),
                    defines=cimport_defines,
                )
                if res.include_name not in cimport_headers:
                    cimport_headers.append(res.include_name)
                _register_header_dir(inc_root)
                for cname, cval in res.const_values.items():
                    evaluator.consts[cname] = _CtVal(cval, None)
                for c_item in res.items:
                    if isinstance(c_item, ConstDef):
                        c_val = res.const_values.get(c_item.name)
                        if (
                            c_val is not None
                            and c_item.name in cimport_const_vals
                            and cimport_const_vals[c_item.name] == c_val
                        ):
                            continue
                        if c_val is not None:
                            cimport_const_vals[c_item.name] = c_val
                    merged.append(c_item)
                continue

            if isinstance(item, FnDef) and item.is_comptime:
                evaluator.comptime_fns[item.name] = item
                continue

            if isinstance(item, ConstDef):
                try:
                    evaluator.reset_budget()
                    cv = evaluator.eval_expr(item.init)
                    cv = evaluator._coerce_for_type_expr(cv, item.type_expr, item.span)
                    evaluator.consts[item.name] = cv
                except ZcError:
                    # Will be lowered/validated in Pass 2 or typecheck
                    pass
                merged.append(item)
                continue

            merged.append(item)

    root_own_links: List[str] = list(prog.link_libs)
    root_imported_links: List[str] = []
    _process_items(prog.items, root_dir, root_own_links, root_imported_links)
    if root_key is not None:
        zc_stack.pop()
        loaded_zc.add(root_key)
    link_libs = _dedupe_links_last([*root_own_links, *root_imported_links])

    lowerer = _ComptimeLowerer(evaluator)
    lowered_prog = lowerer.lower_program(
        merged,
        prog.span,
        tuple(cimport_headers),
        csource_files=tuple(csource_files),
        link_libs=tuple(link_libs),
    )
    from zclang.tasks import lower_tasks

    return lower_tasks(lowered_prog), tuple(cimport_header_dirs)


__all__ = [
    "MAX_COMPTIME_STEPS",
    "TargetInfo",
    "resolve_target_info",
    "ComptimeEvaluator",
    "expand_imports_cimports_and_comptime",
]
