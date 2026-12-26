"""Pre-pass monomorphization & inherent `impl` lowering for ZcLang v4.5.

Runs after `resolve_imports` and before `check_program` so every specialized
generic function and lowered `impl` method receives full bidirectional
typechecking, QTT/region safety, storage coloring, exact-rational AARA
certification, BCE, and zero-overhead C11 codegen.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple, Union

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
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ChanNewExpr,
    ChanType,
    ClosureExpr,
    ClosureParam,
    CondInit,
    ConstDef,
    ContinueStmt,
    ContractDecl,
    ContractMethod,
    CtorPat,
    EnumDef,
    Expr,
    DeferStmt,
    ExprStmt,
    GhostStmt,
    ExternBlock,
    ExternFn,
    Field,
    FieldExpr,
    FixedArrayType,
    FlagsDef,
    FnDef,
    FnType,
    ForEachStmt,
    ForStmt,
    GenericParam,
    IdentBind,
    IdentExpr,
    IfExpr,
    ImplBlock,
    IncrementalViewDef,
    IndexExpr,
    LetBind,
    LetStmt,
    LitExpr,
    LitPat,
    MatchArm,
    MatchExpr,
    NamedType,
    OpaqueDef,
    OptionType,
    ParForStmt,
    ParReduceExpr,
    ParallelExpr,
    Param,
    PathExpr,
    Pattern,
    PhaseDef,
    SwarmInteractDef,
    SwarmWireDef,
    PrimType,
    Program,
    PtrType,
    RangeExpr,
    RangePat,
    RawBlockExpr,
    RefType,
    RegionExpr,
    ResultType,
    ReturnStmt,
    SizeofExpr,
    SliceType,
    StateTransitionExpr,
    Stmt,
    StructDef,
    StructLitExpr,
    SubSliceExpr,
    TableDef,
    TernaryExpr,
    TopItem,
    TryExpr,
    TupleBind,
    TupleExpr,
    TupleIndexExpr,
    TuplePat,
    TupleType,
    TypeExpr,
    UnaryExpr,
    UninitExpr,
    VarArrayLitExpr,
    VarArrayNewExpr,
    VarArrayType,
    VarPat,
    WhileStmt,
    WildcardPat,
)
from zclang.errors import SourceSpan, ZcError
from zclang.typesys import (
    BOOL_TY,
    CSTR_TY,
    F32_TY,
    F64_TY,
    I32_TY,
    I64_TY,
    U8_TY,
    U16_TY,
    U32_TY,
    U64_TY,
    UNIT_TY,
    UNKNOWN_TY,
    VOID_TY,
    ChanTy,
    EnumTy,
    FixedArrayTy,
    FlagsTy,
    FnTy,
    OpaqueTy,
    OptionTy,
    PrimTy,
    PtrTy,
    RangeTy,
    ResultTy,
    RowViewTy,
    SliceTy,
    StructTy,
    TableRefTy,
    TupleTy,
    Type,
    VarArrayTy,
    ViewRefTy,
    is_float_type,
    is_int_type,
    parse_int_prim_name,
    resolve_type_expr,
)


MAX_MONO_DEPTH = 32
MAX_MONO_TYPE_NODES = 128
MAX_MONO_INSTANCES_PER_TEMPLATE = 64


def _type_node_count(ty: Type, limit: int = MAX_MONO_TYPE_NODES + 1) -> int:
    """Count structural AST nodes in `ty` (short-circuiting at `limit`) to catch exponential tuple/nested growth."""
    if isinstance(ty, (PrimTy, StructTy, EnumTy, FlagsTy, OpaqueTy)):
        return 1
    if isinstance(ty, (FixedArrayTy, VarArrayTy, SliceTy, ChanTy, OptionTy, PtrTy, RangeTy)):
        return 1 + _type_node_count(ty.elem, limit - 1)
    if isinstance(ty, ResultTy):
        c1 = 1 + _type_node_count(ty.ok, limit - 1)
        if c1 >= limit:
            return c1
        return c1 + _type_node_count(ty.err, limit - c1)
    if isinstance(ty, TupleTy):
        total = 1
        for e in ty.elems:
            total += _type_node_count(e, limit - total)
            if total >= limit:
                return total
        return total
    if isinstance(ty, FnTy):
        total = 1 + _type_node_count(ty.return_type, limit - 1)
        if total >= limit:
            return total
        for p in ty.params:
            total += _type_node_count(p, limit - total)
            if total >= limit:
                return total
        return total
    return 1


def _mangle_type_key(ty: Type) -> str:
    if isinstance(ty, PrimTy):
        return ty.name
    if isinstance(ty, StructTy):
        return f"S_{ty.name}"
    if isinstance(ty, EnumTy):
        return f"E_{ty.name}"
    if isinstance(ty, FlagsTy):
        return f"F_{ty.name}"
    if isinstance(ty, OpaqueTy):
        return f"O_{ty.name}"
    if isinstance(ty, FixedArrayTy):
        return f"arr_{_mangle_type_key(ty.elem)}_{ty.size}"
    if isinstance(ty, VarArrayTy):
        return f"va_{_mangle_type_key(ty.elem)}"
    if isinstance(ty, SliceTy):
        p = "msl" if ty.is_mut else "sl"
        return f"{p}_{_mangle_type_key(ty.elem)}"
    if isinstance(ty, ChanTy):
        return f"ch_{_mangle_type_key(ty.elem)}"
    if isinstance(ty, OptionTy):
        return f"opt_{_mangle_type_key(ty.elem)}"
    if isinstance(ty, ResultTy):
        return f"res_{_mangle_type_key(ty.ok)}_{_mangle_type_key(ty.err)}"
    if isinstance(ty, PtrTy):
        return f"ptr_{_mangle_type_key(ty.elem)}"
    if isinstance(ty, TupleTy):
        return "tup_" + "_".join(_mangle_type_key(e) for e in ty.elems)
    if isinstance(ty, FnTy):
        ps = "_".join(_mangle_type_key(p) for p in ty.params) or "void"
        return f"fn_{ps}_r_{_mangle_type_key(ty.return_type)}"
    return "unk"


def _type_to_ast(ty: Type, span: SourceSpan) -> TypeExpr:
    if isinstance(ty, PrimTy):
        return PrimType(name=ty.name, span=span)
    if isinstance(ty, (StructTy, EnumTy, FlagsTy, OpaqueTy)):
        return NamedType(name=ty.name, span=span)
    if isinstance(ty, FixedArrayTy):
        return FixedArrayType(elem=_type_to_ast(ty.elem, span), size=ty.size, span=span)
    if isinstance(ty, VarArrayTy):
        return VarArrayType(elem=_type_to_ast(ty.elem, span), span=span)
    if isinstance(ty, SliceTy):
        return SliceType(elem=_type_to_ast(ty.elem, span), is_mut=ty.is_mut, span=span)
    if isinstance(ty, ChanTy):
        return ChanType(elem=_type_to_ast(ty.elem, span), span=span)
    if isinstance(ty, OptionTy):
        return OptionType(elem=_type_to_ast(ty.elem, span), span=span)
    if isinstance(ty, ResultTy):
        return ResultType(
            ok_type=_type_to_ast(ty.ok, span),
            err_type=_type_to_ast(ty.err, span),
            span=span,
        )
    if isinstance(ty, PtrTy):
        return PtrType(elem=_type_to_ast(ty.elem, span), span=span, is_const=ty.is_const)
    if isinstance(ty, TupleTy):
        return TupleType(elems=tuple(_type_to_ast(e, span) for e in ty.elems), span=span)
    if isinstance(ty, FnTy):
        ret_te: Optional[TypeExpr] = (
            None if ty.return_type == UNIT_TY else _type_to_ast(ty.return_type, span)
        )
        return FnType(
            params=tuple(_type_to_ast(p, span) for p in ty.params),
            return_type=ret_te,
            span=span,
        )
    raise ZcError.single(
        code="E2001",
        message=f"cannot concretize generic type `{ty.pretty()}`",
        span=span,
    )


def _is_unsuffixed_int_lit(expr: Expr) -> bool:
    if isinstance(expr, LitExpr) and expr.kind == "int" and expr.suffix is None:
        return True
    if isinstance(expr, UnaryExpr) and expr.op == "-":
        return _is_unsuffixed_int_lit(expr.operand)
    return False


def _is_unsuffixed_float_lit(expr: Expr) -> bool:
    if isinstance(expr, LitExpr) and expr.kind == "float" and expr.suffix is None:
        return True
    if isinstance(expr, UnaryExpr) and expr.op == "-":
        return _is_unsuffixed_float_lit(expr.operand)
    return False


def _is_unsuffixed_literal_expr(expr: Expr) -> bool:
    if _is_unsuffixed_int_lit(expr) or _is_unsuffixed_float_lit(expr):
        return True
    if isinstance(expr, ArrayRepeatExpr):
        return _is_unsuffixed_literal_expr(expr.value)
    if isinstance(expr, ArrayLitExpr) and expr.elems:
        return all(_is_unsuffixed_literal_expr(el) for el in expr.elems)
    if isinstance(expr, TupleExpr) and expr.elems:
        return all(_is_unsuffixed_literal_expr(el) for el in expr.elems)
    return False


@dataclass(frozen=True)
class _MethodEntry:
    target_name: str
    method_name: str
    fdef: FnDef
    gparams: Tuple[GenericParam, ...]
    has_self: bool
    is_mut_self: bool
    concrete_name: Optional[str]  # non-None iff non-generic


@dataclass(frozen=True)
class _GenericImplMethodEntry:
    struct_name: str
    method_name: str
    fdef: FnDef
    impl_gparams: Tuple[GenericParam, ...]
    method_gparams: Tuple[GenericParam, ...]
    target_type_args: Tuple[Union[TypeExpr, int], ...]
    has_self: bool
    is_mut_self: bool


def _subst_type_expr(
    te: TypeExpr,
    type_subst: Dict[str, TypeExpr],
    const_subst: Dict[str, int],
    self_target: Optional[str],
) -> TypeExpr:
    if isinstance(te, PrimType):
        return PrimType(name=te.name, span=te.span)
    if isinstance(te, NamedType):
        if self_target is not None and te.name == "Self":
            return NamedType(name=self_target, span=te.span)
        if not te.type_args and te.name in type_subst:
            return _subst_type_expr(type_subst[te.name], {}, {}, None)
        if te.type_args:
            new_targs: List[Union[TypeExpr, int]] = []
            for a in te.type_args:
                if isinstance(a, TypeExpr):
                    if isinstance(a, NamedType) and not a.type_args and a.name in const_subst:
                        new_targs.append(const_subst[a.name])
                    else:
                        new_targs.append(_subst_type_expr(a, type_subst, const_subst, self_target))
                else:
                    new_targs.append(a)
            return NamedType(name=te.name, span=te.span, type_args=tuple(new_targs))
        return NamedType(name=te.name, span=te.span)
    if isinstance(te, FixedArrayType):
        if (
            isinstance(te.size, str)
            and te.size in type_subst
            and isinstance(te.elem, NamedType)
            and not te.elem.type_args
        ):
            sub_arg = _subst_type_expr(type_subst[te.size], {}, {}, None)
            return NamedType(name=te.elem.name, span=te.span, type_args=(sub_arg,))
        new_elem = _subst_type_expr(te.elem, type_subst, const_subst, self_target)
        new_sz: Union[int, str] = te.size
        if isinstance(te.size, str) and te.size in const_subst:
            new_sz = const_subst[te.size]
        return FixedArrayType(elem=new_elem, size=new_sz, span=te.span, is_const=te.is_const)
    if isinstance(te, VarArrayType):
        new_cap: Optional[Union[int, str]] = te.cap
        if isinstance(te.cap, str) and te.cap in const_subst:
            new_cap = const_subst[te.cap]
        return VarArrayType(
            elem=_subst_type_expr(te.elem, type_subst, const_subst, self_target),
            span=te.span,
            cap=new_cap,
            is_const=te.is_const,
        )
    if isinstance(te, SliceType):
        return SliceType(
            elem=_subst_type_expr(te.elem, type_subst, const_subst, self_target),
            is_mut=te.is_mut,
            span=te.span,
        )
    if isinstance(te, ChanType):
        new_ccap: Optional[Union[int, str]] = te.cap
        if isinstance(te.cap, str) and te.cap in const_subst:
            new_ccap = const_subst[te.cap]
        return ChanType(
            elem=_subst_type_expr(te.elem, type_subst, const_subst, self_target),
            span=te.span,
            cap=new_ccap,
        )
    if isinstance(te, OptionType):
        return OptionType(
            elem=_subst_type_expr(te.elem, type_subst, const_subst, self_target),
            span=te.span,
        )
    if isinstance(te, ResultType):
        return ResultType(
            ok_type=_subst_type_expr(te.ok_type, type_subst, const_subst, self_target),
            err_type=_subst_type_expr(te.err_type, type_subst, const_subst, self_target),
            span=te.span,
        )
    if isinstance(te, PtrType):
        return PtrType(
            elem=_subst_type_expr(te.elem, type_subst, const_subst, self_target),
            span=te.span,
            is_const=te.is_const,
        )
    if isinstance(te, RefType):
        return RefType(
            elem=_subst_type_expr(te.elem, type_subst, const_subst, self_target),
            span=te.span,
        )
    if isinstance(te, TupleType):
        return TupleType(
            elems=tuple(
                _subst_type_expr(e, type_subst, const_subst, self_target)
                for e in te.elems
            ),
            span=te.span,
        )
    if isinstance(te, FnType):
        return FnType(
            params=tuple(
                _subst_type_expr(p, type_subst, const_subst, self_target)
                for p in te.params
            ),
            return_type=(
                _subst_type_expr(te.return_type, type_subst, const_subst, self_target)
                if te.return_type is not None
                else None
            ),
            span=te.span,
        )
    return te


def _clone_let_bind(bind: LetBind) -> Tuple[LetBind, Set[str]]:
    if isinstance(bind, IdentBind):
        return (
            IdentBind(
                mult=bind.mult,
                is_mut=bind.is_mut,
                name=bind.name,
                span=bind.span,
            ),
            {bind.name},
        )
    if isinstance(bind, TupleBind):
        elems: List[LetBind] = []
        names: Set[str] = set()
        for e in bind.elems:
            ce, cn = _clone_let_bind(e)
            elems.append(ce)
            names.update(cn)
        return TupleBind(elems=tuple(elems), span=bind.span), names
    return bind, set()


def _clone_pattern(pat: Pattern) -> Tuple[Pattern, Set[str]]:
    if isinstance(pat, WildcardPat):
        return WildcardPat(span=pat.span), set()
    if isinstance(pat, LitPat):
        return (
            LitPat(
                kind=pat.kind,
                value=pat.value,
                suffix=pat.suffix,
                span=pat.span,
            ),
            set(),
        )
    if isinstance(pat, RangePat):
        cs, _ = _clone_pattern(pat.start)
        ce, _ = _clone_pattern(pat.end)
        assert isinstance(cs, LitPat) and isinstance(ce, LitPat)
        return RangePat(start=cs, end=ce, span=pat.span, inclusive=pat.inclusive), set()
    if isinstance(pat, VarPat):
        return VarPat(name=pat.name, span=pat.span), {pat.name}
    if isinstance(pat, TuplePat):
        elems: List[Pattern] = []
        names: Set[str] = set()
        for e in pat.elems:
            ce, cn = _clone_pattern(e)
            elems.append(ce)
            names.update(cn)
        return TuplePat(elems=tuple(elems), span=pat.span), names
    if isinstance(pat, CtorPat):
        args: List[Pattern] = []
        names = set()
        for a in pat.args:
            ca, cn = _clone_pattern(a)
            args.append(ca)
            names.update(cn)
        return (
            CtorPat(
                enum_name=pat.enum_name,
                ctor_name=pat.ctor_name,
                args=tuple(args),
                span=pat.span,
            ),
            names,
        )
    return pat, set()


def _subst_expr(
    expr: Expr,
    type_subst: Dict[str, TypeExpr],
    const_subst: Dict[str, int],
    self_target: Optional[str],
    shadowed: Set[str],
) -> Expr:
    if isinstance(expr, LitExpr):
        return LitExpr(
            kind=expr.kind, value=expr.value, suffix=expr.suffix, span=expr.span
        )
    if isinstance(expr, BytesLitExpr):
        return BytesLitExpr(
            value=expr.value,
            span=expr.span,
            from_plain_str=expr.from_plain_str,
            str_value=expr.str_value,
        )
    if isinstance(expr, IdentExpr):
        if self_target is not None and expr.name == "Self" and "Self" not in shadowed:
            return IdentExpr(name=self_target, span=expr.span)
        if expr.name in const_subst and expr.name not in shadowed:
            return LitExpr(
                kind="int",
                value=const_subst[expr.name],
                suffix=None,
                span=expr.span,
            )
        return IdentExpr(name=expr.name, span=expr.span)
    if isinstance(expr, PathExpr):
        q = self_target if (self_target is not None and expr.qualifier == "Self") else expr.qualifier
        new_p_targs: List[Union[TypeExpr, int]] = []
        for a in expr.type_args:
            if isinstance(a, TypeExpr):
                if isinstance(a, NamedType) and not a.type_args and a.name in const_subst:
                    new_p_targs.append(const_subst[a.name])
                else:
                    new_p_targs.append(_subst_type_expr(a, type_subst, const_subst, self_target))
            else:
                new_p_targs.append(a)
        return PathExpr(
            qualifier=q,
            member=expr.member,
            span=expr.span,
            type_args=tuple(new_p_targs),
        )
    if isinstance(expr, StructLitExpr):
        sname = self_target if (self_target is not None and expr.name == "Self") else expr.name
        new_sl_targs: List[Union[TypeExpr, int]] = []
        for a in expr.type_args:
            if isinstance(a, TypeExpr):
                if isinstance(a, NamedType) and not a.type_args and a.name in const_subst:
                    new_sl_targs.append(const_subst[a.name])
                else:
                    new_sl_targs.append(_subst_type_expr(a, type_subst, const_subst, self_target))
            else:
                new_sl_targs.append(a)
        return StructLitExpr(
            name=sname,
            fields=tuple(
                (fn, _subst_expr(fe, type_subst, const_subst, self_target, shadowed))
                for fn, fe in expr.fields
            ),
            span=expr.span,
            type_args=tuple(new_sl_targs),
        )
    if isinstance(expr, Block):
        return _subst_block(expr, type_subst, const_subst, self_target, shadowed)
    if isinstance(expr, RegionExpr):
        return RegionExpr(
            body=_subst_block(expr.body, type_subst, const_subst, self_target, shadowed),
            span=expr.span,
        )
    if isinstance(expr, RawBlockExpr):
        return RawBlockExpr(
            body=_subst_block(expr.body, type_subst, const_subst, self_target, shadowed),
            span=expr.span,
        )
    if isinstance(expr, ChainedCmpExpr):
        return ChainedCmpExpr(
            operands=tuple(
                _subst_expr(opnd, type_subst, const_subst, self_target, shadowed)
                for opnd in expr.operands
            ),
            ops=expr.ops,
            span=expr.span,
        )
    if isinstance(expr, TernaryExpr):
        return TernaryExpr(
            cond=_subst_expr(expr.cond, type_subst, const_subst, self_target, shadowed),
            then_expr=_subst_expr(expr.then_expr, type_subst, const_subst, self_target, shadowed),
            else_expr=_subst_expr(expr.else_expr, type_subst, const_subst, self_target, shadowed),
            span=expr.span,
        )
    if isinstance(expr, SizeofExpr):
        return SizeofExpr(
            target_type=_subst_type_expr(expr.target_type, type_subst, const_subst, self_target),
            span=expr.span,
        )
    if isinstance(expr, IfExpr):
        if_shadow = set(shadowed)
        new_inits: List[CondInit] = []
        for ci in expr.cond_inits:
            ci_init = _subst_expr(ci.init, type_subst, const_subst, self_target, if_shadow)
            ci_ty = (
                _subst_type_expr(ci.type_expr, type_subst, const_subst, self_target)
                if ci.type_expr is not None
                else None
            )
            if ci.kind == "decl":
                if_shadow.add(ci.name)
            new_inits.append(
                CondInit(kind=ci.kind, name=ci.name, type_expr=ci_ty, init=ci_init, span=ci.span)
            )
        el_b: Optional[Union[IfExpr, Block]] = None
        if isinstance(expr.else_branch, Block):
            el_b = _subst_block(
                expr.else_branch, type_subst, const_subst, self_target, shadowed
            )
        elif isinstance(expr.else_branch, IfExpr):
            sub_if = _subst_expr(
                expr.else_branch, type_subst, const_subst, self_target, shadowed
            )
            assert isinstance(sub_if, IfExpr)
            el_b = sub_if
        return IfExpr(
            cond=_subst_expr(expr.cond, type_subst, const_subst, self_target, if_shadow),
            then_block=_subst_block(
                expr.then_block, type_subst, const_subst, self_target, if_shadow
            ),
            else_branch=el_b,
            span=expr.span,
            branch_hint=expr.branch_hint,
            cond_inits=tuple(new_inits),
            is_bare_decl_cond=expr.is_bare_decl_cond,
            must_diverge=expr.must_diverge,
        )
    if isinstance(expr, MatchExpr):
        new_arms: List[MatchArm] = []
        for arm in expr.arms:
            cpat, pnames = _clone_pattern(arm.pattern)
            arm_shadow = shadowed | pnames
            new_arms.append(
                MatchArm(
                    pattern=cpat,
                    body=_subst_expr(
                        arm.body, type_subst, const_subst, self_target, arm_shadow
                    ),
                    span=arm.span,
                )
            )
        return MatchExpr(
            scrutinee=_subst_expr(
                expr.scrutinee, type_subst, const_subst, self_target, shadowed
            ),
            arms=tuple(new_arms),
            span=expr.span,
        )
    if isinstance(expr, ParallelExpr):
        return ParallelExpr(
            left=_subst_expr(expr.left, type_subst, const_subst, self_target, shadowed),
            right=_subst_expr(expr.right, type_subst, const_subst, self_target, shadowed),
            shared=_subst_expr(expr.shared, type_subst, const_subst, self_target, shadowed),
            span=expr.span,
        )
    if isinstance(expr, ParReduceExpr):
        new_s = _subst_expr(expr.start, type_subst, const_subst, self_target, shadowed)
        new_e = _subst_expr(expr.end, type_subst, const_subst, self_target, shadowed)
        r_shadow = shadowed | {expr.var}
        return ParReduceExpr(
            op=expr.op,
            var=expr.var,
            start=new_s,
            end=new_e,
            body=_subst_block(expr.body, type_subst, const_subst, self_target, r_shadow),
            span=expr.span,
            inclusive=expr.inclusive,
            exec_space=expr.exec_space,
            gpu_index=_subst_expr(expr.gpu_index, type_subst, const_subst, self_target, shadowed) if expr.gpu_index is not None else None,
            tile=_subst_expr(expr.tile, type_subst, const_subst, self_target, shadowed) if expr.tile is not None else None,
            halo=_subst_expr(expr.halo, type_subst, const_subst, self_target, shadowed) if expr.halo is not None else None,
            threads=_subst_expr(expr.threads, type_subst, const_subst, self_target, shadowed) if expr.threads is not None else None,
        )
    if isinstance(expr, ClosureExpr):
        new_params: List[ClosureParam] = []
        c_shadow = set(shadowed)
        for cp in expr.params:
            c_shadow.add(cp.name)
            new_params.append(
                ClosureParam(
                    name=cp.name,
                    type_expr=(
                        _subst_type_expr(
                            cp.type_expr, type_subst, const_subst, self_target
                        )
                        if cp.type_expr is not None
                        else None
                    ),
                    span=cp.span,
                )
            )
        new_ret = (
            _subst_type_expr(expr.return_type, type_subst, const_subst, self_target)
            if expr.return_type is not None
            else None
        )
        return ClosureExpr(
            params=tuple(new_params),
            return_type=new_ret,
            body=_subst_expr(expr.body, type_subst, const_subst, self_target, c_shadow),
            span=expr.span,
        )
    if isinstance(expr, BinExpr):
        return BinExpr(
            op=expr.op,
            left=_subst_expr(expr.left, type_subst, const_subst, self_target, shadowed),
            right=_subst_expr(expr.right, type_subst, const_subst, self_target, shadowed),
            span=expr.span,
        )
    if isinstance(expr, UnaryExpr):
        return UnaryExpr(
            op=expr.op,
            operand=_subst_expr(
                expr.operand, type_subst, const_subst, self_target, shadowed
            ),
            span=expr.span,
        )
    if isinstance(expr, CallExpr):
        new_tf: List[Union[TypeExpr, int]] = []
        for ta in expr.turbofish_args:
            if isinstance(ta, int):
                new_tf.append(ta)
            elif isinstance(ta, NamedType) and ta.name in const_subst:
                new_tf.append(const_subst[ta.name])
            else:
                new_tf.append(_subst_type_expr(ta, type_subst, const_subst, self_target))
        return CallExpr(
            callee=_subst_expr(expr.callee, type_subst, const_subst, self_target, shadowed),
            args=tuple(
                _subst_expr(a, type_subst, const_subst, self_target, shadowed)
                for a in expr.args
            ),
            span=expr.span,
            turbofish_args=tuple(new_tf),
        )
    if isinstance(expr, TryExpr):
        return TryExpr(
            expr=_subst_expr(expr.expr, type_subst, const_subst, self_target, shadowed),
            span=expr.span,
        )
    if isinstance(expr, IndexExpr):
        return IndexExpr(
            target=_subst_expr(expr.target, type_subst, const_subst, self_target, shadowed),
            index=_subst_expr(expr.index, type_subst, const_subst, self_target, shadowed),
            span=expr.span,
        )
    if isinstance(expr, SubSliceExpr):
        return SubSliceExpr(
            target=_subst_expr(expr.target, type_subst, const_subst, self_target, shadowed),
            start=_subst_expr(expr.start, type_subst, const_subst, self_target, shadowed),
            end=_subst_expr(expr.end, type_subst, const_subst, self_target, shadowed),
            is_mut=expr.is_mut,
            span=expr.span,
            inclusive=expr.inclusive,
        )
    if isinstance(expr, FieldExpr):
        return FieldExpr(
            target=_subst_expr(expr.target, type_subst, const_subst, self_target, shadowed),
            field=expr.field,
            span=expr.span,
        )
    if isinstance(expr, TupleIndexExpr):
        return TupleIndexExpr(
            target=_subst_expr(expr.target, type_subst, const_subst, self_target, shadowed),
            index=expr.index,
            span=expr.span,
        )
    if isinstance(expr, CastExpr):
        return CastExpr(
            expr=_subst_expr(expr.expr, type_subst, const_subst, self_target, shadowed),
            target_type=_subst_type_expr(
                expr.target_type, type_subst, const_subst, self_target
            ),
            span=expr.span,
        )
    if isinstance(expr, VarArrayNewExpr):
        return VarArrayNewExpr(
            elem_type=_subst_type_expr(
                expr.elem_type, type_subst, const_subst, self_target
            ),
            cap=_subst_expr(expr.cap, type_subst, const_subst, self_target, shadowed),
            span=expr.span,
        )
    if isinstance(expr, VarArrayLitExpr):
        return VarArrayLitExpr(
            elem_type=_subst_type_expr(
                expr.elem_type, type_subst, const_subst, self_target
            ),
            elems=tuple(
                _subst_expr(e, type_subst, const_subst, self_target, shadowed)
                for e in expr.elems
            ),
            span=expr.span,
        )
    if isinstance(expr, ArrayRepeatExpr):
        new_cnt: Union[int, str] = expr.count
        if isinstance(expr.count, str) and expr.count in const_subst:
            new_cnt = const_subst[expr.count]
        return ArrayRepeatExpr(
            value=_subst_expr(expr.value, type_subst, const_subst, self_target, shadowed),
            count=new_cnt,
            span=expr.span,
        )
    if isinstance(expr, ArrayLitExpr):
        return ArrayLitExpr(
            elems=tuple(
                _subst_expr(e, type_subst, const_subst, self_target, shadowed)
                for e in expr.elems
            ),
            span=expr.span,
        )
    if isinstance(expr, ArrayFillExpr):
        return ArrayFillExpr(
            prefix=tuple(
                _subst_expr(e, type_subst, const_subst, self_target, shadowed)
                for e in expr.prefix
            ),
            entries=tuple(
                ArrayInitEntry(
                    start=_subst_expr(ent.start, type_subst, const_subst, self_target, shadowed),
                    end=(
                        _subst_expr(ent.end, type_subst, const_subst, self_target, shadowed)
                        if ent.end is not None
                        else None
                    ),
                    inclusive=ent.inclusive,
                    value=_subst_expr(ent.value, type_subst, const_subst, self_target, shadowed),
                    span=ent.span,
                )
                for ent in expr.entries
            ),
            fill=(
                _subst_expr(expr.fill, type_subst, const_subst, self_target, shadowed)
                if expr.fill is not None
                else None
            ),
            span=expr.span,
        )
    if isinstance(expr, RangeExpr):
        return RangeExpr(
            start=_subst_expr(expr.start, type_subst, const_subst, self_target, shadowed),
            end=_subst_expr(expr.end, type_subst, const_subst, self_target, shadowed),
            span=expr.span,
            inclusive=expr.inclusive,
        )
    if isinstance(expr, UninitExpr):
        return UninitExpr(span=expr.span)
    if isinstance(expr, ChanNewExpr):
        return ChanNewExpr(
            elem_type=_subst_type_expr(
                expr.elem_type, type_subst, const_subst, self_target
            ),
            producers=(
                _subst_expr(
                    expr.producers, type_subst, const_subst, self_target, shadowed
                )
                if expr.producers is not None
                else None
            ),
            cap=_subst_expr(expr.cap, type_subst, const_subst, self_target, shadowed),
            span=expr.span,
        )
    if isinstance(expr, TupleExpr):
        return TupleExpr(
            elems=tuple(
                _subst_expr(e, type_subst, const_subst, self_target, shadowed)
                for e in expr.elems
            ),
            span=expr.span,
        )
    return expr


def _subst_stmt(
    stmt: Stmt,
    type_subst: Dict[str, TypeExpr],
    const_subst: Dict[str, int],
    self_target: Optional[str],
    shadowed: Set[str],
) -> Stmt:
    if isinstance(stmt, LetStmt):
        new_init = (
            _subst_expr(stmt.init, type_subst, const_subst, self_target, shadowed)
            if stmt.init is not None
            else None
        )
        new_ty = (
            _subst_type_expr(stmt.type_expr, type_subst, const_subst, self_target)
            if stmt.type_expr is not None
            else None
        )
        new_bind, bnames = _clone_let_bind(stmt.bind)
        shadowed.update(bnames)
        return LetStmt(
            attrs=stmt.attrs,
            bind=new_bind,
            type_expr=new_ty,
            init=new_init,
            span=stmt.span,
            is_const=stmt.is_const,
            is_uninit=stmt.is_uninit,
        )
    if isinstance(stmt, BlockYieldStmt):
        return BlockYieldStmt(
            value=(
                _subst_expr(stmt.value, type_subst, const_subst, self_target, shadowed)
                if stmt.value is not None
                else None
            ),
            span=stmt.span,
            label=stmt.label,
        )
    if isinstance(stmt, AssignStmt):
        new_tgt = _subst_expr(stmt.target, type_subst, const_subst, self_target, shadowed)
        new_val = _subst_expr(stmt.value, type_subst, const_subst, self_target, shadowed)
        return AssignStmt(
            target=new_tgt,  # type: ignore[arg-type]
            value=new_val,
            span=stmt.span,
            op=stmt.op,
        )
    if isinstance(stmt, WhileStmt):
        w_shadow = set(shadowed)
        new_inits: List[CondInit] = []
        for ci in stmt.cond_inits:
            ci_init = _subst_expr(ci.init, type_subst, const_subst, self_target, w_shadow)
            ci_ty = (
                _subst_type_expr(ci.type_expr, type_subst, const_subst, self_target)
                if ci.type_expr is not None
                else None
            )
            if ci.kind == "decl":
                w_shadow.add(ci.name)
            new_inits.append(
                CondInit(kind=ci.kind, name=ci.name, type_expr=ci_ty, init=ci_init, span=ci.span)
            )
        return WhileStmt(
            cond=_subst_expr(stmt.cond, type_subst, const_subst, self_target, w_shadow),
            body=_subst_block(stmt.body, type_subst, const_subst, self_target, w_shadow),
            span=stmt.span,
            label=stmt.label,
            cond_inits=tuple(new_inits),
            is_bare_decl_cond=stmt.is_bare_decl_cond,
            attrs=stmt.attrs,
            invariants=tuple(_subst_expr(inv, type_subst, const_subst, self_target, w_shadow) for inv in stmt.invariants),
            decreases=_subst_expr(stmt.decreases, type_subst, const_subst, self_target, w_shadow) if stmt.decreases is not None else None,
        )
    if isinstance(stmt, ForEachStmt):
        new_it = _subst_expr(stmt.iterable, type_subst, const_subst, self_target, shadowed)
        f_shadow = shadowed | {stmt.var}
        return ForEachStmt(
            var=stmt.var,
            iterable=new_it,
            body=_subst_block(stmt.body, type_subst, const_subst, self_target, f_shadow),
            span=stmt.span,
            label=stmt.label,
            attrs=stmt.attrs,
            invariants=tuple(_subst_expr(inv, type_subst, const_subst, self_target, f_shadow) for inv in stmt.invariants),
        )
    if isinstance(stmt, ForStmt):
        new_s = _subst_expr(stmt.start, type_subst, const_subst, self_target, shadowed)
        new_e = _subst_expr(stmt.end, type_subst, const_subst, self_target, shadowed)
        f_shadow = shadowed | {stmt.var}
        return ForStmt(
            var=stmt.var,
            start=new_s,
            end=new_e,
            body=_subst_block(stmt.body, type_subst, const_subst, self_target, f_shadow),
            span=stmt.span,
            label=stmt.label,
            inclusive=stmt.inclusive,
            attrs=stmt.attrs,
            invariants=tuple(_subst_expr(inv, type_subst, const_subst, self_target, f_shadow) for inv in stmt.invariants),
            decreases=_subst_expr(stmt.decreases, type_subst, const_subst, self_target, f_shadow) if stmt.decreases is not None else None,
        )
    if isinstance(stmt, ParForStmt):
        new_s = _subst_expr(stmt.start, type_subst, const_subst, self_target, shadowed)
        new_e = _subst_expr(stmt.end, type_subst, const_subst, self_target, shadowed)
        f_shadow = shadowed | {stmt.var}
        return ParForStmt(
            var=stmt.var,
            start=new_s,
            end=new_e,
            body=_subst_block(stmt.body, type_subst, const_subst, self_target, f_shadow),
            span=stmt.span,
            inclusive=stmt.inclusive,
            attrs=stmt.attrs,
            exec_space=stmt.exec_space,
            gpu_index=_subst_expr(stmt.gpu_index, type_subst, const_subst, self_target, shadowed) if stmt.gpu_index is not None else None,
            tile=_subst_expr(stmt.tile, type_subst, const_subst, self_target, shadowed) if stmt.tile is not None else None,
            halo=_subst_expr(stmt.halo, type_subst, const_subst, self_target, shadowed) if stmt.halo is not None else None,
            threads=_subst_expr(stmt.threads, type_subst, const_subst, self_target, shadowed) if stmt.threads is not None else None,
        )
    if isinstance(stmt, ReturnStmt):
        return ReturnStmt(
            value=(
                _subst_expr(stmt.value, type_subst, const_subst, self_target, shadowed)
                if stmt.value is not None
                else None
            ),
            span=stmt.span,
        )
    if isinstance(stmt, BreakStmt):
        return BreakStmt(span=stmt.span, label=stmt.label)
    if isinstance(stmt, ContinueStmt):
        return ContinueStmt(span=stmt.span, label=stmt.label)
    if isinstance(stmt, DeferStmt):
        return DeferStmt(
            body=_subst_block(stmt.body, type_subst, const_subst, self_target, shadowed),
            is_errdefer=stmt.is_errdefer,
            span=stmt.span,
        )
    if isinstance(stmt, GhostStmt):
        return GhostStmt(
            body=_subst_block(stmt.body, type_subst, const_subst, self_target, shadowed),
            span=stmt.span,
        )
    if isinstance(stmt, ExprStmt):
        return ExprStmt(
            expr=_subst_expr(stmt.expr, type_subst, const_subst, self_target, shadowed),
            span=stmt.span,
        )
    return stmt


def _subst_block(
    block: Block,
    type_subst: Dict[str, TypeExpr],
    const_subst: Dict[str, int],
    self_target: Optional[str],
    shadowed: Set[str],
) -> Block:
    blk_shadow = set(shadowed)
    new_stmts = tuple(
        _subst_stmt(st, type_subst, const_subst, self_target, blk_shadow)
        for st in block.stmts
    )
    new_tail = (
        _subst_expr(block.tail_expr, type_subst, const_subst, self_target, blk_shadow)
        if block.tail_expr is not None
        else None
    )
    return Block(stmts=new_stmts, tail_expr=new_tail, span=block.span, label=block.label)


def _subst_fndef(
    fdef: FnDef,
    new_name: str,
    type_subst: Dict[str, TypeExpr],
    const_subst: Dict[str, int],
    self_target: Optional[str],
) -> FnDef:
    shadowed: Set[str] = set()
    new_params: List[Param] = []
    for p in fdef.params:
        shadowed.add(p.name)
        new_params.append(
            Param(
                mult=p.mult,
                is_mut=p.is_mut,
                name=p.name,
                type_expr=_subst_type_expr(
                    p.type_expr, type_subst, const_subst, self_target
                ),
                span=p.span,
                is_self=p.is_self,
                by_ref=p.by_ref,
                is_const_type=p.is_const_type,
            )
        )
    new_ret = (
        _subst_type_expr(fdef.return_type, type_subst, const_subst, self_target)
        if fdef.return_type is not None
        else None
    )
    new_body = _subst_block(fdef.body, type_subst, const_subst, self_target, shadowed)
    new_reqs = tuple(_subst_expr(r, type_subst, const_subst, self_target, shadowed) for r in fdef.requires)
    new_enss = tuple(_subst_expr(e, type_subst, const_subst, self_target, shadowed | {"result"}) for e in fdef.ensures)
    return FnDef(
        attrs=fdef.attrs,
        name=new_name,
        params=tuple(new_params),
        return_type=new_ret,
        body=new_body,
        span=fdef.span,
        is_pub=fdef.is_pub,
        extern_abi=fdef.extern_abi,
        generic_params=(),
        impl_target=fdef.impl_target,
        is_comptime=fdef.is_comptime,
        requires=new_reqs,
        ensures=new_enss,
    )


_UFCS_BUILTIN_METHODS = frozenset(
    {
        "push",
        "pop",
        "get",
        "set",
        "send",
        "recv",
        "try_send",
        "try_recv",
        "slice",
        "mut_slice",
        "as_ptr",
        "zeroed",
        "as_bytes_ptr",
        "as_mut_bytes_ptr",
    }
)


def _eval_const_int(expr: Expr, const_ints: Dict[str, int]) -> Optional[int]:
    if isinstance(expr, LitExpr) and expr.kind in ("int", "byte") and isinstance(expr.value, int):
        return expr.value
    if isinstance(expr, IdentExpr):
        return const_ints.get(expr.name)
    if isinstance(expr, UnaryExpr):
        v = _eval_const_int(expr.operand, const_ints)
        if v is None:
            return None
        if expr.op == "-":
            return -v
        if expr.op == "~":
            return ~v
        return None
    if isinstance(expr, BinExpr):
        lv = _eval_const_int(expr.left, const_ints)
        rv = _eval_const_int(expr.right, const_ints)
        if lv is None or rv is None:
            return None
        if expr.op == "+":
            return lv + rv
        if expr.op == "-":
            return lv - rv
        if expr.op == "*":
            return lv * rv
        if expr.op == "/" and rv != 0:
            return int(lv / rv) if lv * rv < 0 else lv // rv
        if expr.op == "%" and rv != 0:
            return lv % rv
        if expr.op == "<<" and 0 <= rv < 64:
            return lv << rv
        if expr.op == ">>" and 0 <= rv < 64:
            return lv >> rv
        if expr.op == "&":
            return lv & rv
        if expr.op == "|":
            return lv | rv
        if expr.op == "^":
            return lv ^ rv
    return None


_MONO_PRIM_TYPE_NAMES = frozenset(
    {
        "u8",
        "u16",
        "u32",
        "u64",
        "i32",
        "i64",
        "f32",
        "f64",
        "bool",
        "unit",
        "void",
        "cstr",
        "usize",
        "isize",
        "u8x16",
        "i32x4",
        "u32x4",
        "f32x4",
        "u8x32",
        "i32x8",
        "u32x8",
        "f32x8",
    }
)


def _is_prim_name(name: str) -> bool:
    return name in _MONO_PRIM_TYPE_NAMES or parse_int_prim_name(name) is not None


def _format_contract_sig(
    name: str,
    params: Sequence[Tuple[bool, Type]],
    ret_ty: Type,
) -> str:
    p_parts: List[str] = []
    for is_mut, pty in params:
        p_parts.append(f"&{pty.pretty()}" if is_mut else pty.pretty())
    ret_s = "" if ret_ty in (UNIT_TY, VOID_TY) else f" -> {ret_ty.pretty()}"
    return f"fn {name}({', '.join(p_parts)}){ret_s}"


class _Monomorphizer:
    """Monomorphizes generic functions/structs/methods, checks contracts, resolves const dims, lowers `impl` & UFCS."""

    def __init__(self, prog: Program) -> None:
        self.prog = prog
        self.enums: Dict[str, EnumDef] = {}
        self.flags: Dict[str, FlagsDef] = {}
        self.structs: Dict[str, StructDef] = {}
        self.generic_structs: Dict[str, StructDef] = {}
        self.contracts: Dict[str, ContractDecl] = {}
        self.opaques: Dict[str, OpaqueDef] = {}
        self.consts: Dict[str, ConstDef] = {}
        self.const_ints: Dict[str, int] = {}
        self.const_types: Dict[str, Type] = {}
        self.struct_fields: Dict[str, Dict[str, Type]] = {}
        self.enum_variants: Dict[str, Dict[str, Tuple[Type, ...]]] = {}
        self.extern_fns: Dict[str, ExternFn] = {}
        self.concrete_fns: Dict[str, FnDef] = {}
        self.generic_fns: Dict[str, FnDef] = {}
        self.ufcs_overloads: Dict[Tuple[str, Type], Tuple[str, FnDef]] = {}
        self.ufcs_overload_names: Set[str] = set()
        self.methods: Dict[Tuple[str, str], _MethodEntry] = {}
        self.generic_methods: Dict[Tuple[str, str], _GenericImplMethodEntry] = {}
        self.fn_ret_types: Dict[str, Type] = {}
        self.fn_param_types: Dict[str, Tuple[Type, ...]] = {}
        self._used_fn_names: Set[str] = set()
        self._used_struct_names: Set[str] = set()
        self._inst_cache: Dict[Tuple[str, Tuple[Tuple[str, Union[Type, int]], ...]], str] = {}
        self._struct_inst_cache: Dict[Tuple[str, Tuple[Tuple[str, Union[Type, int]], ...]], str] = {}
        self._struct_spec_origins: Dict[str, Tuple[str, Tuple[Union[Type, int], ...]]] = {}
        self._inst_counts: Dict[str, int] = {}
        self._emitted_specs: List[FnDef] = []
        self._emitted_struct_specs: List[StructDef] = []
        self._inst_depth: int = 0
        self._strict_pub_modules: Set[str] = set()
        self._private_by_file: Dict[Tuple[str, str], str] = {}
        self._private_orig_index: Dict[str, Tuple[str, str]] = {}
        for orig_n, mangled_n, kind, def_f in prog.private_symbol_origins:
            self._private_by_file[(def_f, orig_n)] = mangled_n
            self._private_orig_index.setdefault(orig_n, (kind, def_f))
        self.table_names: Set[str] = {
            item.name for item in prog.items if isinstance(item, TableDef)
        }
        self.view_names: Set[str] = {
            item.name for item in prog.items if isinstance(item, IncrementalViewDef)
        }

    def _check_private_orig_access(
        self,
        name: str,
        use_span: SourceSpan,
        *,
        allowed_kinds: Optional[Set[str]] = None,
    ) -> None:
        entry = self._private_orig_index.get(name)
        if entry is None:
            return
        kind, def_file = entry
        if (allowed_kinds is None or kind in allowed_kinds) and use_span.file != def_file:
            raise ZcError.single(
                code="E2009",
                message=f"{kind} `{name}` is private to module `{def_file}`",
                span=use_span,
                hint=f"prefix `{name}` with `pub` in `{def_file}` to export it across modules",
            )

    def _check_const_visibility(self, name: str, use_span: SourceSpan) -> None:
        cdef = self.consts.get(name)
        if cdef is None:
            self._check_private_orig_access(name, use_span, allowed_kinds={"constant"})
            return
        def_file = cdef.span.file
        if use_span.file != def_file and def_file in self._strict_pub_modules and not cdef.is_pub:
            raise ZcError.single(
                code="E2009",
                message=f"constant `{name}` is private to module `{def_file}`",
                span=use_span,
                hint=f"prefix `{name}` with `pub` in `{def_file}` to export it across modules",
            )

    def _check_type_expr_const_visibility(self, te: TypeExpr) -> None:
        if isinstance(te, FixedArrayType):
            self._check_type_expr_const_visibility(te.elem)
            if isinstance(te.size, str):
                self._check_const_visibility(te.size, te.span)
        elif isinstance(te, VarArrayType):
            self._check_type_expr_const_visibility(te.elem)
            if isinstance(te.cap, str):
                self._check_const_visibility(te.cap, te.span)
        elif isinstance(te, ChanType):
            self._check_type_expr_const_visibility(te.elem)
            if isinstance(te.cap, str):
                self._check_const_visibility(te.cap, te.span)
        elif isinstance(te, (SliceType, OptionType, PtrType, RefType)):
            self._check_type_expr_const_visibility(te.elem)
        elif isinstance(te, ResultType):
            self._check_type_expr_const_visibility(te.ok_type)
            self._check_type_expr_const_visibility(te.err_type)
        elif isinstance(te, TupleType):
            for el in te.elems:
                self._check_type_expr_const_visibility(el)
        elif isinstance(te, FnType):
            for pt in te.params:
                self._check_type_expr_const_visibility(pt)
            if te.return_type is not None:
                self._check_type_expr_const_visibility(te.return_type)
        elif isinstance(te, NamedType) and te.type_args:
            for a in te.type_args:
                if isinstance(a, TypeExpr):
                    self._check_type_expr_const_visibility(a)

    def _subst_global_const_te(self, te: TypeExpr) -> TypeExpr:
        self._check_type_expr_const_visibility(te)
        if not self.const_ints:
            return te
        return _subst_type_expr(te, {}, self.const_ints, None)

    def _alloc_unique_name(self, base: str) -> str:
        cand = base
        idx = 1
        while cand in self._used_fn_names:
            cand = f"{base}_{idx}"
            idx += 1
        self._used_fn_names.add(cand)
        return cand

    def _alloc_unique_struct_name(self, base: str) -> str:
        cand = base
        idx = 1
        while cand in self._used_struct_names or cand in self.enums or cand in self.opaques:
            cand = f"{base}_{idx}"
            idx += 1
        self._used_struct_names.add(cand)
        return cand

    def _validate_generic_param_bounds(
        self, gparams: Sequence[GenericParam], display_name: str
    ) -> None:
        """Ensure every contract bound `T: C` names an existing, accessible `contract`."""
        for gp in gparams:
            for bname in gp.bounds:
                cdecl = self.contracts.get(bname)
                if cdecl is None:
                    raise ZcError.single(
                        code="E2011",
                        message=f"unknown contract `{bname}` in bound `{gp.name}: {bname}` on `{display_name}`",
                        span=gp.span,
                        hint=f"declare `contract {bname}[T] {{ ... }}` or import the module defining it",
                    )
                if (
                    gp.span.file != cdecl.span.file
                    and cdecl.span.file in self._strict_pub_modules
                    and not cdecl.is_pub
                ):
                    raise ZcError.single(
                        code="E2011",
                        message=f"contract `{bname}` is private to module `{cdecl.span.file}`",
                        span=gp.span,
                        hint=f"prefix `contract {bname}` with `pub` in `{cdecl.span.file}` to export it across modules",
                    )
                if len(cdecl.type_params) != 1 or cdecl.type_params[0].is_const:
                    raise ZcError.single(
                        code="E2011",
                        message=f"contract `{bname}` used as unary bound `{gp.name}: {bname}` must declare exactly one type parameter",
                        span=gp.span,
                    )

    def _resolve_fn_sig_for_contract(
        self, fn_node: Union[FnDef, ExternFn], self_target: Optional[str] = None
    ) -> Tuple[Tuple[Tuple[bool, Type], ...], Type]:
        params_sig: List[Tuple[bool, Type]] = []
        for p in fn_node.params:
            te = _subst_type_expr(p.type_expr, {}, {}, self_target) if self_target else p.type_expr
            te = self._normalize_struct_type_expr(self._subst_global_const_te(te))
            resolved_ty = self._resolve_te(te, allow_void=False, allow_ref=True)
            is_ref_mut = isinstance(te, RefType) or (
                (p.is_mut or p.by_ref) and not isinstance(resolved_ty, SliceTy)
            )
            params_sig.append((is_ref_mut, resolved_ty))
        if fn_node.return_type is None:
            rty: Type = UNIT_TY
        else:
            rte = (
                _subst_type_expr(fn_node.return_type, {}, {}, self_target)
                if self_target
                else fn_node.return_type
            )
            rte = self._normalize_struct_type_expr(self._subst_global_const_te(rte))
            rty = self._resolve_te(rte, allow_void=True)
            if rty == VOID_TY:
                rty = UNIT_TY
        return tuple(params_sig), rty

    def _generic_fn_satisfies_contract_method(
        self,
        gf: FnDef,
        exp_params: Tuple[Tuple[bool, Type], ...],
        exp_ret: Type,
        call_span: SourceSpan,
    ) -> bool:
        if len(gf.params) != len(exp_params):
            return False
        for gp_p, (exp_mut, exp_ty) in zip(gf.params, exp_params):
            gp_is_ref = isinstance(gp_p.type_expr, RefType) or (
                (gp_p.is_mut or gp_p.by_ref) and not isinstance(exp_ty, SliceTy)
            )
            if gp_is_ref != exp_mut:
                return False
        tp_names = {gp.name for gp in gf.generic_params if not gp.is_const}
        cp_names = {gp.name for gp in gf.generic_params if gp.is_const}
        tmap: Dict[str, Type] = {}
        cmap: Dict[str, int] = {}
        try:
            for gp_p, (_exp_mut, exp_ty) in zip(gf.params, exp_params):
                self._unify_type_expr(gp_p.type_expr, exp_ty, tp_names, cp_names, tmap, cmap, call_span)
            if gf.return_type is not None:
                self._unify_type_expr(gf.return_type, exp_ret, tp_names, cp_names, tmap, cmap, call_span)
        except ZcError:
            return False
        if any((gp.name not in (cmap if gp.is_const else tmap)) for gp in gf.generic_params):
            return False
        tsub = {k: _type_to_ast(v, gf.span) for k, v in tmap.items()}
        for gp_p, (_exp_mut, exp_ty) in zip(gf.params, exp_params):
            sub_te = self._normalize_struct_type_expr(
                self._subst_global_const_te(_subst_type_expr(gp_p.type_expr, tsub, cmap, None))
            )
            if self._resolve_te(sub_te, allow_ref=True) != exp_ty:
                return False
        if gf.return_type is None:
            actual_ret: Type = UNIT_TY
        else:
            sub_ret = self._normalize_struct_type_expr(
                self._subst_global_const_te(_subst_type_expr(gf.return_type, tsub, cmap, None))
            )
            actual_ret = self._resolve_te(sub_ret, allow_void=True)
            if actual_ret == VOID_TY:
                actual_ret = UNIT_TY
        return actual_ret == exp_ret

    def _verify_contract_bounds(
        self,
        gparams: Sequence[GenericParam],
        type_map: Dict[str, Type],
        display_name: str,
        call_span: SourceSpan,
    ) -> None:
        """Verify all `T: ContractName` bounds for concrete bindings in `type_map` (emitting `E2011`)."""
        for gp in gparams:
            if gp.is_const or not gp.bounds:
                continue
            concrete_ty = type_map[gp.name]
            concrete_ast = _type_to_ast(concrete_ty, call_span)
            for bound_name in gp.bounds:
                cdecl = self.contracts.get(bound_name)
                if cdecl is None:
                    raise ZcError.single(
                        code="E2011",
                        message=f"unknown contract `{bound_name}` in bound `{gp.name}: {bound_name}` on `{display_name}`",
                        span=call_span,
                        hint=f"declare `contract {bound_name}[T] {{ ... }}` or import the module defining it",
                    )
                if (
                    gp.span.file != cdecl.span.file
                    and cdecl.span.file in self._strict_pub_modules
                    and not cdecl.is_pub
                ):
                    raise ZcError.single(
                        code="E2011",
                        message=f"contract `{bound_name}` is private to module `{cdecl.span.file}`",
                        span=call_span,
                        hint=f"prefix `contract {bound_name}` with `pub` in `{cdecl.span.file}`",
                    )
                if len(cdecl.type_params) != 1 or cdecl.type_params[0].is_const:
                    raise ZcError.single(
                        code="E2011",
                        message=f"contract `{bound_name}` must declare exactly one type parameter for bound `{gp.name}: {bound_name}`",
                        span=call_span,
                    )
                c_tp_name = cdecl.type_params[0].name
                c_subst: Dict[str, TypeExpr] = {c_tp_name: concrete_ast}

                for cm in cdecl.methods:
                    exp_params_list: List[Tuple[bool, Type]] = []
                    for cp in cm.params:
                        sub_te = _subst_type_expr(cp.type_expr, c_subst, {}, None)
                        sub_te = self._normalize_struct_type_expr(self._subst_global_const_te(sub_te))
                        try:
                            exp_ty = resolve_type_expr(
                                sub_te,
                                self.enums,
                                self.structs,
                                opaques=self.opaques,
                                flags=self.flags,
                                allow_void=False,
                                allow_ref=True,
                            )
                        except ZcError as exc:
                            raise ZcError.single(
                                code="E2011",
                                message=(
                                    f"cannot resolve parameter type for contract `{bound_name}` method "
                                    f"`{cm.name}` instantiated with `{concrete_ty.pretty()}`: {exc.diagnostics[0].message}"
                                ),
                                span=call_span,
                            ) from exc
                        cp_is_ref = isinstance(sub_te, RefType) or (
                            (cp.is_mut or cp.by_ref) and not isinstance(exp_ty, SliceTy)
                        )
                        exp_params_list.append((cp_is_ref, exp_ty))
                    exp_params = tuple(exp_params_list)
                    if cm.return_type is None:
                        exp_ret: Type = UNIT_TY
                    else:
                        sub_ret = _subst_type_expr(cm.return_type, c_subst, {}, None)
                        sub_ret = self._normalize_struct_type_expr(self._subst_global_const_te(sub_ret))
                        try:
                            exp_ret = resolve_type_expr(
                                sub_ret,
                                self.enums,
                                self.structs,
                                opaques=self.opaques,
                                flags=self.flags,
                                allow_void=True,
                            )
                        except ZcError as exc:
                            raise ZcError.single(
                                code="E2011",
                                message=(
                                    f"cannot resolve return type for contract `{bound_name}` method "
                                    f"`{cm.name}` instantiated with `{concrete_ty.pretty()}`: {exc.diagnostics[0].message}"
                                ),
                                span=call_span,
                            ) from exc
                        if exp_ret == VOID_TY:
                            exp_ret = UNIT_TY

                    exp_sig = _format_contract_sig(cm.name, exp_params, exp_ret)

                    # Locate candidate function in dispatch precedence order:
                    # 1. Inherent `impl` method on `concrete_ty`
                    # 2. UFCS receiver overload matching `(cm.name, concrete_ty)`
                    # 3. Single top-level concrete function `cm.name`
                    # 4. Extern C function `cm.name`
                    # 5. Generic top-level function `cm.name`
                    cand_node: Optional[Union[FnDef, ExternFn]] = None
                    cand_self_target: Optional[str] = None
                    if isinstance(concrete_ty, (StructTy, EnumTy)):
                        mentry = self.methods.get((concrete_ty.name, cm.name))
                        if mentry is not None and mentry.concrete_name is not None:
                            cand_node = mentry.fdef
                            cand_self_target = concrete_ty.name
                        elif isinstance(concrete_ty, StructTy) and concrete_ty.name in self._struct_spec_origins:
                            orig_s, orig_args = self._struct_spec_origins[concrete_ty.name]
                            gentry = self.generic_methods.get((orig_s, cm.name))
                            if gentry is not None and not gentry.method_gparams:
                                impl_tmap, impl_cmap = self._bind_generic_impl_args(
                                    gentry, orig_args, call_span
                                )
                                type_subst_ast = {
                                    k: _type_to_ast(v, gentry.fdef.span)
                                    for k, v in impl_tmap.items()
                                }
                                cand_node = _subst_fndef(
                                    gentry.fdef,
                                    gentry.fdef.name,
                                    type_subst_ast,
                                    impl_cmap,
                                    self_target=concrete_ty.name,
                                )
                                cand_self_target = concrete_ty.name
                    if cand_node is None and (cm.name, concrete_ty) in self.ufcs_overloads:
                        cand_node = self.ufcs_overloads[(cm.name, concrete_ty)][1]
                    if cand_node is None and cm.name in self.concrete_fns:
                        cand_node = self.concrete_fns[cm.name]
                    if cand_node is None and cm.name in self.extern_fns:
                        cand_node = self.extern_fns[cm.name]
                    if cand_node is None and cm.name in self.generic_fns:
                        gf = self.generic_fns[cm.name]
                        if self._generic_fn_satisfies_contract_method(gf, exp_params, exp_ret, call_span):
                            continue

                    if cand_node is None:
                        priv_entry = self._private_orig_index.get(cm.name)
                        if (
                            priv_entry is not None
                            and priv_entry[0] == "function"
                            and call_span.file != priv_entry[1]
                        ):
                            raise ZcError.single(
                                code="E2011",
                                message=(
                                    f"type `{concrete_ty.pretty()}` does not satisfy contract `{bound_name}` "
                                    f"required by `{display_name}`: function `{cm.name}` is private to module `{priv_entry[1]}`"
                                ),
                                span=call_span,
                                hint=f"prefix `fn {cm.name}` with `pub` in `{priv_entry[1]}`",
                            )
                        other_ov_types = [
                            t.pretty()
                            for (oname, t) in self.ufcs_overloads
                            if oname == cm.name
                        ]
                        extra_note = (
                            f" (overloads of `{cm.name}` exist only for: {', '.join(other_ov_types)})"
                            if other_ov_types
                            else ""
                        )
                        raise ZcError.single(
                            code="E2011",
                            message=(
                                f"type `{concrete_ty.pretty()}` does not satisfy contract `{bound_name}` "
                                f"required by `{display_name}`: missing required function `{exp_sig}`{extra_note}"
                            ),
                            span=call_span,
                            hint=f"define `{exp_sig}` in scope",
                        )

                    # Module visibility check for candidate function
                    if (
                        isinstance(cand_node, FnDef)
                        and call_span.file != cand_node.span.file
                        and cand_node.span.file in self._strict_pub_modules
                        and not cand_node.is_pub
                    ):
                        raise ZcError.single(
                            code="E2011",
                            message=(
                                f"type `{concrete_ty.pretty()}` does not satisfy contract `{bound_name}` "
                                f"required by `{display_name}`: function `{cm.name}` is private to module `{cand_node.span.file}`"
                            ),
                            span=call_span,
                            hint=f"prefix `fn {cm.name}` with `pub` in `{cand_node.span.file}`",
                        )

                    actual_params, actual_ret = self._resolve_fn_sig_for_contract(
                        cand_node, self_target=cand_self_target
                    )
                    actual_sig = _format_contract_sig(cm.name, actual_params, actual_ret)

                    mismatch_reason: Optional[str] = None
                    if len(actual_params) != len(exp_params):
                        mismatch_reason = (
                            f"parameter count mismatch: expected {len(exp_params)}, found {len(actual_params)}"
                        )
                    else:
                        for pidx, ((e_mut, e_ty), (a_mut, a_ty)) in enumerate(
                            zip(exp_params, actual_params), start=1
                        ):
                            if a_mut != e_mut:
                                exp_m_s = "`mut`" if e_mut else "immutable"
                                act_m_s = "`mut`" if a_mut else "immutable"
                                mismatch_reason = (
                                    f"parameter {pidx} mutability mismatch: expected {exp_m_s}, found {act_m_s}"
                                )
                                break
                            if a_ty != e_ty:
                                mismatch_reason = (
                                    f"parameter {pidx} type mismatch: expected `{e_ty.pretty()}`, found `{a_ty.pretty()}`"
                                )
                                break
                    if mismatch_reason is None and actual_ret != exp_ret:
                        mismatch_reason = (
                            f"return type mismatch: expected `{exp_ret.pretty()}`, found `{actual_ret.pretty()}`"
                        )

                    if mismatch_reason is not None:
                        raise ZcError.single(
                            code="E2011",
                            message=(
                                f"type `{concrete_ty.pretty()}` does not satisfy contract `{bound_name}` "
                                f"required by `{display_name}`: function `{cm.name}` has incompatible signature "
                                f"({mismatch_reason})\n  expected: `{exp_sig}`\n  found:    `{actual_sig}`"
                            ),
                            span=call_span,
                            hint=f"implement `{exp_sig}` to satisfy `{bound_name}`",
                        )

    def _instantiate_generic_struct(
        self,
        struct_name: str,
        raw_args: Sequence[Union[TypeExpr, int]],
        use_span: SourceSpan,
    ) -> str:
        """Instantiate generic `struct Name[...]` with concrete args, checking contract bounds."""
        gs = self.generic_structs[struct_name]
        gparams = gs.generic_params
        if len(raw_args) != len(gparams):
            raise ZcError.single(
                code="E2001",
                message=f"generic struct `{struct_name}` expects {len(gparams)} generic argument(s), found {len(raw_args)}",
                span=use_span,
            )
        type_map: Dict[str, Type] = {}
        const_map: Dict[str, int] = {}
        for gp, targ in zip(gparams, raw_args):
            if gp.is_const:
                if isinstance(targ, NamedType) and not targ.type_args and targ.name in self.const_ints:
                    self._check_const_visibility(targ.name, targ.span)
                    targ = self.const_ints[targ.name]
                if not isinstance(targ, int) or targ <= 0:
                    raise ZcError.single(
                        code="E2001",
                        message=f"const generic parameter `{gp.name}` on struct `{struct_name}` expects a positive integer",
                        span=use_span,
                    )
                const_map[gp.name] = targ
            else:
                if not isinstance(targ, TypeExpr):
                    raise ZcError.single(
                        code="E2001",
                        message=f"type generic parameter `{gp.name}` on struct `{struct_name}` expects a type, not an integer",
                        span=use_span,
                    )
                norm_targ = self._normalize_struct_type_expr(self._subst_global_const_te(targ))
                resolved = resolve_type_expr(
                    norm_targ,
                    self.enums,
                    self.structs,
                    opaques=self.opaques,
                    flags=self.flags,
                    allow_void=False,
                )
                type_map[gp.name] = resolved

        # Verify contract bounds BEFORE caching / emitting the concrete struct!
        self._verify_contract_bounds(gparams, type_map, struct_name, use_span)

        bindings_key = tuple(
            (gp.name, const_map[gp.name] if gp.is_const else type_map[gp.name])
            for gp in gparams
        )
        cache_key = (struct_name, bindings_key)
        if cache_key in self._struct_inst_cache:
            return self._struct_inst_cache[cache_key]

        suf_parts = [
            str(const_map[gp.name]) if gp.is_const else _mangle_type_key(type_map[gp.name])
            for gp in gparams
        ]
        spec_name = self._alloc_unique_struct_name(f"{struct_name}__{'_'.join(suf_parts)}")
        self._struct_inst_cache[cache_key] = spec_name
        self._struct_spec_origins[spec_name] = (
            struct_name,
            tuple(const_map[gp.name] if gp.is_const else type_map[gp.name] for gp in gparams),
        )

        type_subst_ast: Dict[str, TypeExpr] = {
            k: _type_to_ast(v, gs.span) for k, v in type_map.items()
        }
        new_fields: List[Field] = []
        fmap: Dict[str, Type] = {}
        for f in gs.fields:
            sub_ft = _subst_type_expr(f.type_expr, type_subst_ast, const_map, None)
            sub_ft = self._normalize_struct_type_expr(self._subst_global_const_te(sub_ft))
            new_fields.append(
                Field(name=f.name, type_expr=sub_ft, span=f.span, is_pub=f.is_pub, is_const=f.is_const)
            )
            fmap[f.name] = self._resolve_te(sub_ft)

        spec_def = StructDef(
            attrs=gs.attrs,
            name=spec_name,
            fields=tuple(new_fields),
            span=gs.span,
            is_pub=gs.is_pub,
            layout=gs.layout,
            cimport_header=gs.cimport_header,
            generic_params=(),
            is_linear=gs.is_linear,
        )
        self.structs[spec_name] = spec_def
        self.struct_fields[spec_name] = fmap
        self._emitted_struct_specs.append(spec_def)
        return spec_name

    def _normalize_struct_type_expr(self, te: TypeExpr) -> TypeExpr:
        """Lower any generic struct instantiation (`Pipe[T]`, `Pipe<T>`) inside `te` to concrete `NamedType`."""
        if not self.generic_structs:
            return te
        if (
            isinstance(te, FixedArrayType)
            and isinstance(te.elem, NamedType)
            and not te.elem.type_args
            and te.elem.name in self.generic_structs
        ):
            gs = self.generic_structs[te.elem.name]
            if len(gs.generic_params) == 1:
                gp0 = gs.generic_params[0]
                if gp0.is_const:
                    targ: Union[TypeExpr, int] = (
                        te.size
                        if isinstance(te.size, int)
                        else NamedType(name=te.size, span=te.span)
                    )
                else:
                    if isinstance(te.size, int):
                        targ = te.size
                    elif _is_prim_name(te.size):
                        targ = PrimType(
                            name=("u64" if te.size == "usize" else ("i64" if te.size == "isize" else te.size)),
                            span=te.span,
                        )
                    else:
                        targ = NamedType(name=te.size, span=te.span)
                spec_name = self._instantiate_generic_struct(te.elem.name, (targ,), te.span)
                return NamedType(name=spec_name, span=te.span)
        if isinstance(te, NamedType):
            if te.type_args:
                if te.name not in self.generic_structs:
                    raise ZcError.single(
                        code="E2001",
                        message=f"struct `{te.name}` is not generic",
                        span=te.span,
                    )
                norm_args: List[Union[TypeExpr, int]] = [
                    self._normalize_struct_type_expr(a) if isinstance(a, TypeExpr) else a
                    for a in te.type_args
                ]
                spec_name = self._instantiate_generic_struct(te.name, norm_args, te.span)
                return NamedType(name=spec_name, span=te.span)
            return te
        if isinstance(te, FixedArrayType):
            return FixedArrayType(
                elem=self._normalize_struct_type_expr(te.elem),
                size=te.size,
                span=te.span,
                is_const=te.is_const,
            )
        if isinstance(te, VarArrayType):
            return VarArrayType(
                elem=self._normalize_struct_type_expr(te.elem),
                span=te.span,
                cap=te.cap,
                is_const=te.is_const,
            )
        if isinstance(te, SliceType):
            return SliceType(
                elem=self._normalize_struct_type_expr(te.elem),
                is_mut=te.is_mut,
                span=te.span,
            )
        if isinstance(te, ChanType):
            return ChanType(
                elem=self._normalize_struct_type_expr(te.elem),
                span=te.span,
                cap=te.cap,
            )
        if isinstance(te, OptionType):
            return OptionType(elem=self._normalize_struct_type_expr(te.elem), span=te.span)
        if isinstance(te, ResultType):
            return ResultType(
                ok_type=self._normalize_struct_type_expr(te.ok_type),
                err_type=self._normalize_struct_type_expr(te.err_type),
                span=te.span,
            )
        if isinstance(te, PtrType):
            return PtrType(
                elem=self._normalize_struct_type_expr(te.elem),
                span=te.span,
                is_const=te.is_const,
            )
        if isinstance(te, RefType):
            return RefType(
                elem=self._normalize_struct_type_expr(te.elem),
                span=te.span,
            )
        if isinstance(te, TupleType):
            return TupleType(
                elems=tuple(self._normalize_struct_type_expr(e) for e in te.elems),
                span=te.span,
            )
        if isinstance(te, FnType):
            return FnType(
                params=tuple(self._normalize_struct_type_expr(p) for p in te.params),
                return_type=(
                    self._normalize_struct_type_expr(te.return_type)
                    if te.return_type is not None
                    else None
                ),
                span=te.span,
            )
        return te

    def _resolve_te(self, te: TypeExpr, *, allow_void: bool = False, allow_ref: bool = False) -> Type:
        try:
            return resolve_type_expr(
                te,
                self.enums,
                self.structs,
                opaques=self.opaques,
                flags=self.flags,
                allow_void=allow_void,
                allow_ref=allow_ref,
            )
        except ZcError:
            return UNKNOWN_TY

    def _register_concrete_sig(self, fdef: FnDef) -> None:
        ptys = tuple(self._resolve_te(p.type_expr, allow_void=False, allow_ref=True) for p in fdef.params)
        if fdef.return_type is None:
            rty: Type = UNIT_TY
        else:
            rty = self._resolve_te(fdef.return_type, allow_void=True)
            if rty == VOID_TY:
                rty = UNIT_TY
        self.fn_param_types[fdef.name] = ptys
        self.fn_ret_types[fdef.name] = rty

    def run(self) -> Program:
        # Pass 0: collect top-level `const` definitions & strict pub modules
        for item in self.prog.items:
            if isinstance(item, FnDef) and item.is_pub:
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, StructDef) and (item.is_pub or any(f.is_pub for f in item.fields)):
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, EnumDef) and item.is_pub:
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, FlagsDef) and item.is_pub:
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, ContractDecl) and item.is_pub:
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, ConstDef):
                self.consts[item.name] = item
                if item.is_pub:
                    self._strict_pub_modules.add(item.span.file)
        changed = True
        while changed:
            changed = False
            for cname, cdef in self.consts.items():
                if cname in self.const_ints:
                    continue
                iv = _eval_const_int(cdef.init, self.const_ints)
                if iv is not None:
                    self.const_ints[cname] = iv
                    changed = True

        # Pass 1: collect type definitions, contracts, and function names (resolving top-level const dims)
        normalized_items: List[TopItem] = []
        for item in self.prog.items:
            if isinstance(item, StructDef) and self.const_ints and not item.generic_params:
                new_fields = tuple(
                    Field(
                        name=f.name,
                        type_expr=self._subst_global_const_te(f.type_expr),
                        span=f.span,
                        is_pub=f.is_pub,
                        is_const=f.is_const,
                    )
                    for f in item.fields
                )
                item = StructDef(
                    attrs=item.attrs,
                    name=item.name,
                    fields=new_fields,
                    span=item.span,
                    is_pub=item.is_pub,
                    layout=item.layout,
                    cimport_header=item.cimport_header,
                    generic_params=item.generic_params,
                    is_linear=item.is_linear,
                )
            elif isinstance(item, FnDef) and self.const_ints and not item.generic_params:
                new_params = tuple(
                    Param(
                        mult=p.mult,
                        is_mut=p.is_mut,
                        name=p.name,
                        type_expr=self._subst_global_const_te(p.type_expr),
                        span=p.span,
                        is_self=p.is_self,
                        by_ref=p.by_ref,
                        is_const_type=p.is_const_type,
                    )
                    for p in item.params
                )
                new_ret = (
                    self._subst_global_const_te(item.return_type)
                    if item.return_type is not None
                    else None
                )
                item = FnDef(
                    attrs=item.attrs,
                    name=item.name,
                    params=new_params,
                    return_type=new_ret,
                    body=item.body,
                    span=item.span,
                    is_pub=item.is_pub,
                    extern_abi=item.extern_abi,
                    generic_params=item.generic_params,
                    impl_target=item.impl_target,
                    is_comptime=item.is_comptime,
                    requires=item.requires,
                    ensures=item.ensures,
                )
            normalized_items.append(item)

        for item in normalized_items:
            if isinstance(item, ContractDecl):
                if item.name in self.contracts:
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate contract definition `{item.name}`",
                        span=item.span,
                    )
                self.contracts[item.name] = item
            elif isinstance(item, EnumDef):
                self.enums[item.name] = item
            elif isinstance(item, FlagsDef):
                self.flags[item.name] = item
            elif isinstance(item, StructDef):
                self._used_struct_names.add(item.name)
                if item.generic_params:
                    seen_sgp: Set[str] = set()
                    for gp in item.generic_params:
                        if gp.name in seen_sgp:
                            raise ZcError.single(
                                code="E2004",
                                message=f"duplicate generic parameter `{gp.name}` on struct `{item.name}`",
                                span=gp.span,
                            )
                        seen_sgp.add(gp.name)
                    self.generic_structs[item.name] = item
                else:
                    self.structs[item.name] = item
            elif isinstance(item, OpaqueDef):
                self.opaques[item.name] = item
            elif isinstance(item, ExternBlock):
                for efn in item.fns:
                    self.extern_fns[efn.name] = efn
                    self._used_fn_names.add(efn.name)
            elif isinstance(item, FnDef):
                self._used_fn_names.add(item.name)

        # Validate contract bound names on generic structs
        for sname, gs in self.generic_structs.items():
            self._validate_generic_param_bounds(gs.generic_params, sname)

        for cname, cdef in self.consts.items():
            if cdef.type_expr is not None:
                self.const_types[cname] = self._resolve_te(self._subst_global_const_te(cdef.type_expr))
            elif isinstance(cdef.init, LitExpr):
                if cdef.init.kind == "int":
                    self.const_types[cname] = PrimTy(cdef.init.suffix) if cdef.init.suffix else I64_TY
                elif cdef.init.kind == "byte":
                    self.const_types[cname] = U8_TY
                elif cdef.init.kind == "float":
                    self.const_types[cname] = PrimTy(cdef.init.suffix) if cdef.init.suffix else F64_TY
                elif cdef.init.kind == "bool":
                    self.const_types[cname] = BOOL_TY
                elif cdef.init.kind == "str":
                    self.const_types[cname] = CSTR_TY
                else:
                    self.const_types[cname] = UNKNOWN_TY
            elif isinstance(cdef.init, BytesLitExpr):
                self.const_types[cname] = SliceTy(U8_TY, is_mut=False)
            elif cname in self.const_ints:
                self.const_types[cname] = I64_TY
            else:
                self.const_types[cname] = UNKNOWN_TY

        for ename, edef in self.enums.items():
            vmap: Dict[str, Tuple[Type, ...]] = {}
            for v in edef.variants:
                vmap[v.name] = tuple(self._resolve_te(pt) for pt in v.payload_types)
            self.enum_variants[ename] = vmap

        for ename, efn in self.extern_fns.items():
            if efn.return_type is None:
                self.fn_ret_types[ename] = UNIT_TY
            else:
                rt = self._resolve_te(efn.return_type, allow_void=True)
                self.fn_ret_types[ename] = UNIT_TY if rt == VOID_TY else rt
            self.fn_param_types[ename] = tuple(
                self._resolve_te(p.type_expr) for p in efn.params
            )

        # Register top-level functions (concrete, UFCS receiver overloads, and generic)
        concrete_groups: Dict[str, List[FnDef]] = {}
        for item in normalized_items:
            if isinstance(item, FnDef):
                if item.generic_params:
                    seen_gp: Set[str] = set()
                    for gp in item.generic_params:
                        if gp.name in seen_gp:
                            raise ZcError.single(
                                code="E2004",
                                message=f"duplicate generic parameter `{gp.name}` on function `{item.name}`",
                                span=gp.span,
                            )
                        seen_gp.add(gp.name)
                    self._validate_generic_param_bounds(item.generic_params, item.name)
                    self.generic_fns[item.name] = item
                else:
                    concrete_groups.setdefault(item.name, []).append(item)

        ufcs_overload_replacements: Dict[int, FnDef] = {}
        for fn_name, group in concrete_groups.items():
            if len(group) == 1:
                fdef = group[0]
                self.concrete_fns[fn_name] = fdef
                self._register_concrete_sig(fdef)
            else:
                # Check if all functions in `group` have distinct non-UNKNOWN 1st-param types (UFCS overloads)
                can_overload = True
                p0_types: List[Type] = []
                seen_p0: Set[Type] = set()
                for fdef in group:
                    if fdef.extern_abi is not None or not fdef.params:
                        can_overload = False
                        break
                    p0_ty = self._resolve_te(fdef.params[0].type_expr, allow_ref=True)
                    if p0_ty == UNKNOWN_TY or p0_ty in seen_p0:
                        can_overload = False
                        break
                    seen_p0.add(p0_ty)
                    p0_types.append(p0_ty)
                if can_overload:
                    self.ufcs_overload_names.add(fn_name)
                    for fdef, p0_ty in zip(group, p0_types):
                        mangled = self._alloc_unique_name(f"{fn_name}__ufcs_{_mangle_type_key(p0_ty)}")
                        lowered_ov = FnDef(
                            attrs=fdef.attrs,
                            name=mangled,
                            params=fdef.params,
                            return_type=fdef.return_type,
                            body=fdef.body,
                            span=fdef.span,
                            is_pub=fdef.is_pub,
                            extern_abi=fdef.extern_abi,
                            generic_params=(),
                            impl_target=fdef.impl_target,
                            is_comptime=fdef.is_comptime,
                            requires=fdef.requires,
                            ensures=fdef.ensures,
                        )
                        self.ufcs_overloads[(fn_name, p0_ty)] = (mangled, lowered_ov)
                        self.concrete_fns[mangled] = lowered_ov
                        self._register_concrete_sig(lowered_ov)
                        ufcs_overload_replacements[id(fdef)] = lowered_ov
                else:
                    # Leave un-mangled so typecheck.py emits E2004 duplicate function error
                    for fdef in group:
                        self.concrete_fns[fn_name] = fdef
                        self._register_concrete_sig(fdef)

        # Pass 2: collect `impl` blocks (non-generic, specialized generic, and generic `impl[T] Box[T]`)
        lowered_non_generic_methods: List[FnDef] = []
        for item in normalized_items:
            if not isinstance(item, ImplBlock):
                continue
            tname = item.target_name
            if tname in self.generic_structs:
                gs = self.generic_structs[tname]
                if not item.generic_params:
                    # Concrete specialized impl: `impl Box[i64] { ... }`
                    if not item.target_type_args:
                        raise ZcError.single(
                            code="E2001",
                            message=f"generic struct `{tname}` requires explicit type arguments in `impl` (e.g. `impl[T] {tname}[T]` or `impl {tname}[i64]`)",
                            span=item.span,
                        )
                    if len(item.target_type_args) != len(gs.generic_params):
                        raise ZcError.single(
                            code="E2001",
                            message=f"generic struct `{tname}` expects {len(gs.generic_params)} generic argument(s), found {len(item.target_type_args)}",
                            span=item.span,
                        )
                    norm_targs = [
                        self._normalize_struct_type_expr(self._subst_global_const_te(a))
                        if isinstance(a, TypeExpr)
                        else a
                        for a in item.target_type_args
                    ]
                    spec_name = self._instantiate_generic_struct(tname, norm_targs, item.span)
                    for m in item.methods:
                        key = (spec_name, m.name)
                        if key in self.methods:
                            raise ZcError.single(
                                code="E2004",
                                message=f"duplicate method `{m.name}` in `impl {spec_name}`",
                                span=m.span,
                            )
                        all_gparams = m.generic_params
                        seen_gp: Set[str] = set()
                        for gp in all_gparams:
                            if gp.name in seen_gp:
                                raise ZcError.single(
                                    code="E2004",
                                    message=f"duplicate generic parameter `{gp.name}` on method `{tname}::{m.name}`",
                                    span=gp.span,
                                )
                            seen_gp.add(gp.name)
                        if all_gparams:
                            self._validate_generic_param_bounds(all_gparams, f"{tname}::{m.name}")
                        has_self = bool(m.params) and m.params[0].is_self
                        is_mut_self = has_self and m.params[0].by_ref
                        rew_params = tuple(
                            Param(
                                mult=p.mult,
                                is_mut=p.is_mut,
                                name=p.name,
                                type_expr=(
                                    NamedType(name=spec_name, span=p.type_expr.span)
                                    if p.is_self
                                    else self._normalize_struct_type_expr(self._subst_global_const_te(p.type_expr))
                                ),
                                span=p.span,
                                is_self=p.is_self,
                                by_ref=p.by_ref,
                                is_const_type=p.is_const_type,
                            )
                            for p in m.params
                        )
                        rew_ret = (
                            self._normalize_struct_type_expr(self._subst_global_const_te(m.return_type))
                            if m.return_type is not None
                            else None
                        )
                        m_spec = FnDef(
                            attrs=m.attrs,
                            name=m.name,
                            params=rew_params,
                            return_type=rew_ret,
                            body=m.body,
                            span=m.span,
                            is_pub=m.is_pub,
                            extern_abi=m.extern_abi,
                            generic_params=m.generic_params,
                            impl_target=spec_name,
                            is_comptime=m.is_comptime,
                            requires=m.requires,
                            ensures=m.ensures,
                        )
                        if not all_gparams:
                            cname = self._alloc_unique_name(f"{spec_name}__{m.name}")
                            lowered = _subst_fndef(m_spec, cname, {}, {}, self_target=spec_name)
                            self.concrete_fns[cname] = lowered
                            self._register_concrete_sig(lowered)
                            lowered_non_generic_methods.append(lowered)
                            self.methods[key] = _MethodEntry(
                                target_name=spec_name,
                                method_name=m.name,
                                fdef=lowered,
                                gparams=(),
                                has_self=has_self,
                                is_mut_self=is_mut_self,
                                concrete_name=cname,
                            )
                        else:
                            self.methods[key] = _MethodEntry(
                                target_name=spec_name,
                                method_name=m.name,
                                fdef=m_spec,
                                gparams=all_gparams,
                                has_self=has_self,
                                is_mut_self=is_mut_self,
                                concrete_name=None,
                            )
                    continue

                # Generic impl on generic struct: `impl[T] Box[T]`, `impl[T, const N: usize] FixedBuf[T, N]`, or shorthand `impl[T] Box`
                if not item.target_type_args:
                    if len(item.generic_params) != len(gs.generic_params) or any(
                        gp1.is_const != gp2.is_const
                        for gp1, gp2 in zip(item.generic_params, gs.generic_params)
                    ):
                        raise ZcError.single(
                            code="E2001",
                            message=f"shorthand `impl[...] {tname}` generic parameters must match `struct {tname}` parameters",
                            span=item.span,
                        )
                    eff_targs: Tuple[Union[TypeExpr, int], ...] = tuple(
                        NamedType(name=gp.name, span=gp.span) for gp in item.generic_params
                    )
                else:
                    if len(item.target_type_args) != len(gs.generic_params):
                        raise ZcError.single(
                            code="E2001",
                            message=f"generic struct `{tname}` expects {len(gs.generic_params)} generic argument(s), found {len(item.target_type_args)}",
                            span=item.span,
                        )
                    eff_targs = item.target_type_args

                # F13: every `impl[...]` generic parameter must appear in target type arguments
                used_in_targs: Set[str] = set()

                def _collect_targ_names(te_obj: Any) -> None:
                    if isinstance(te_obj, NamedType):
                        used_in_targs.add(te_obj.name)
                        for ta in te_obj.type_args:
                            _collect_targ_names(ta)
                    elif isinstance(te_obj, FixedArrayType):
                        _collect_targ_names(te_obj.elem)
                        if isinstance(te_obj.size, str):
                            used_in_targs.add(te_obj.size)
                    elif isinstance(te_obj, VarArrayType):
                        _collect_targ_names(te_obj.elem)
                    elif isinstance(te_obj, SliceType):
                        _collect_targ_names(te_obj.elem)
                    elif isinstance(te_obj, OptionType):
                        _collect_targ_names(te_obj.elem)
                    elif isinstance(te_obj, ResultType):
                        _collect_targ_names(te_obj.ok_type)
                        _collect_targ_names(te_obj.err_type)
                    elif isinstance(te_obj, TupleType):
                        for el in te_obj.elems:
                            _collect_targ_names(el)
                    elif isinstance(te_obj, PtrType):
                        _collect_targ_names(te_obj.elem)
                    elif isinstance(te_obj, FnType):
                        for pt in te_obj.params:
                            _collect_targ_names(pt)
                        _collect_targ_names(te_obj.return_type)
                    elif isinstance(te_obj, str):
                        used_in_targs.add(te_obj)

                for ta in eff_targs:
                    _collect_targ_names(ta)
                for gp in item.generic_params:
                    if gp.name not in used_in_targs:
                        raise ZcError.single(
                            code="E2001",
                            message=f"generic parameter `{gp.name}` in `impl` for `{tname}` is not constrained by target type arguments",
                            span=gp.span,
                            hint=f"remove unused type parameter `{gp.name}` or bind it in `{tname}[...]`",
                        )

                for m in item.methods:
                    gkey = (tname, m.name)
                    if gkey in self.generic_methods:
                        raise ZcError.single(
                            code="E2004",
                            message=f"duplicate method `{m.name}` in `impl {tname}`",
                            span=m.span,
                        )
                    all_gparams = item.generic_params + m.generic_params
                    seen_gp = set()
                    for gp in all_gparams:
                        if gp.name in seen_gp:
                            raise ZcError.single(
                                code="E2004",
                                message=f"duplicate generic parameter `{gp.name}` on method `{tname}::{m.name}`",
                                span=gp.span,
                            )
                        seen_gp.add(gp.name)
                    self._validate_generic_param_bounds(all_gparams, f"{tname}::{m.name}")
                    has_self = bool(m.params) and m.params[0].is_self
                    is_mut_self = has_self and m.params[0].by_ref
                    eff_m = m
                    if (
                        has_self
                        and isinstance(m.params[0].type_expr, NamedType)
                        and not m.params[0].type_expr.type_args
                    ):
                        p0 = m.params[0]
                        new_p0 = Param(
                            mult=p0.mult,
                            is_mut=p0.is_mut,
                            name=p0.name,
                            type_expr=NamedType(
                                name=tname,
                                span=p0.type_expr.span,
                                type_args=eff_targs,
                            ),
                            span=p0.span,
                            is_self=True,
                            by_ref=p0.by_ref,
                            is_const_type=p0.is_const_type,
                        )
                        eff_m = FnDef(
                            attrs=m.attrs,
                            name=m.name,
                            params=(new_p0, *m.params[1:]),
                            return_type=m.return_type,
                            body=m.body,
                            span=m.span,
                            is_pub=m.is_pub,
                            extern_abi=m.extern_abi,
                            generic_params=m.generic_params,
                            impl_target=m.impl_target,
                            is_comptime=m.is_comptime,
                            requires=m.requires,
                            ensures=m.ensures,
                        )
                    self.generic_methods[gkey] = _GenericImplMethodEntry(
                        struct_name=tname,
                        method_name=m.name,
                        fdef=eff_m,
                        impl_gparams=item.generic_params,
                        method_gparams=m.generic_params,
                        target_type_args=eff_targs,
                        has_self=has_self,
                        is_mut_self=is_mut_self,
                    )
                continue

            if item.target_type_args:
                raise ZcError.single(
                    code="E2001",
                    message=f"type `{tname}` is not generic and does not accept type arguments in `impl`",
                    span=item.span,
                )
            if tname not in self.structs and tname not in self.enums:
                raise ZcError.single(
                    code="E2001",
                    message=f"cannot define `impl` block for unknown type `{tname}`",
                    span=item.span,
                )
            for m in item.methods:
                key = (tname, m.name)
                if key in self.methods:
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate method `{m.name}` in `impl {tname}`",
                        span=m.span,
                    )
                all_gparams = item.generic_params + m.generic_params
                seen_gp = set()
                for gp in all_gparams:
                    if gp.name in seen_gp:
                        raise ZcError.single(
                            code="E2004",
                            message=f"duplicate generic parameter `{gp.name}` on method `{tname}::{m.name}`",
                            span=gp.span,
                        )
                    seen_gp.add(gp.name)
                if all_gparams:
                    self._validate_generic_param_bounds(all_gparams, f"{tname}::{m.name}")
                has_self = bool(m.params) and m.params[0].is_self
                is_mut_self = has_self and m.params[0].by_ref
                if not all_gparams:
                    cname = self._alloc_unique_name(f"{tname}__{m.name}")
                    lowered = _subst_fndef(m, cname, {}, {}, self_target=tname)
                    self.concrete_fns[cname] = lowered
                    self._register_concrete_sig(lowered)
                    lowered_non_generic_methods.append(lowered)
                    self.methods[key] = _MethodEntry(
                        target_name=tname,
                        method_name=m.name,
                        fdef=lowered,
                        gparams=(),
                        has_self=has_self,
                        is_mut_self=is_mut_self,
                        concrete_name=cname,
                    )
                else:
                    self.methods[key] = _MethodEntry(
                        target_name=tname,
                        method_name=m.name,
                        fdef=m,
                        gparams=all_gparams,
                        has_self=has_self,
                        is_mut_self=is_mut_self,
                        concrete_name=None,
                    )

        # Normalize generic struct instantiations in concrete StructDef fields and concrete FnDef signatures
        if self.generic_structs:
            updated_items: List[TopItem] = []
            for item in normalized_items:
                if isinstance(item, StructDef) and not item.generic_params:
                    new_fields = tuple(
                        Field(
                            name=f.name,
                            type_expr=self._normalize_struct_type_expr(f.type_expr),
                            span=f.span,
                            is_pub=f.is_pub,
                            is_const=f.is_const,
                        )
                        for f in item.fields
                    )
                    item = StructDef(
                        attrs=item.attrs,
                        name=item.name,
                        fields=new_fields,
                        span=item.span,
                        is_pub=item.is_pub,
                        layout=item.layout,
                        cimport_header=item.cimport_header,
                        generic_params=(),
                        is_linear=item.is_linear,
                    )
                    self.structs[item.name] = item
                elif isinstance(item, FnDef) and not item.generic_params:
                    target_fn = ufcs_overload_replacements.get(id(item), item)
                    new_params = tuple(
                        Param(
                            mult=p.mult,
                            is_mut=p.is_mut,
                            name=p.name,
                            type_expr=self._normalize_struct_type_expr(p.type_expr),
                            span=p.span,
                            is_self=p.is_self,
                            by_ref=p.by_ref,
                            is_const_type=p.is_const_type,
                        )
                        for p in target_fn.params
                    )
                    new_ret = (
                        self._normalize_struct_type_expr(target_fn.return_type)
                        if target_fn.return_type is not None
                        else None
                    )
                    norm_fn = FnDef(
                        attrs=target_fn.attrs,
                        name=target_fn.name,
                        params=new_params,
                        return_type=new_ret,
                        body=target_fn.body,
                        span=target_fn.span,
                        is_pub=target_fn.is_pub,
                        extern_abi=target_fn.extern_abi,
                        generic_params=(),
                        impl_target=target_fn.impl_target,
                        is_comptime=target_fn.is_comptime,
                        requires=target_fn.requires,
                        ensures=target_fn.ensures,
                    )
                    if id(item) in ufcs_overload_replacements:
                        ufcs_overload_replacements[id(item)] = norm_fn
                    else:
                        item = norm_fn
                    self.concrete_fns[norm_fn.name] = norm_fn
                    self._register_concrete_sig(norm_fn)
                updated_items.append(item)
            normalized_items = updated_items

        # Resolve concrete struct fields for lightweight type inference
        for sname, sdef in list(self.structs.items()):
            fmap: Dict[str, Type] = {}
            for f in sdef.fields:
                fmap[f.name] = self._resolve_te(f.type_expr)
            self.struct_fields[sname] = fmap

        # Pass 3: rewrite all concrete functions & non-generic impl methods
        non_fn_items: List[TopItem] = []
        fn_items: List[FnDef] = []
        for item in normalized_items:
            if isinstance(item, (ImplBlock, ContractDecl)):
                continue
            if isinstance(item, StructDef):
                if item.generic_params:
                    continue
                non_fn_items.append(item)
            elif isinstance(item, FnDef):
                if item.generic_params:
                    continue
                eff_fn = ufcs_overload_replacements.get(id(item), item)
                fn_items.append(self._rewrite_fndef(eff_fn))
            elif isinstance(item, SwarmInteractDef):
                env_sw: List[Dict[str, Type]] = [{
                    item.lhs.name: self._resolve_te(item.lhs.type_expr),
                    item.rhs.name: self._resolve_te(item.rhs.type_expr),
                }]
                ret_sw = self._resolve_te(item.return_type) if item.return_type is not None else UNIT_TY
                new_body_sw, _ = self._rewrite_block(item.body, env_sw, ret_sw)
                non_fn_items.append(
                    SwarmInteractDef(
                        attrs=item.attrs,
                        name=item.name,
                        lhs=item.lhs,
                        rhs=item.rhs,
                        return_type=item.return_type,
                        body=new_body_sw,
                        span=item.span,
                        is_pub=item.is_pub,
                    )
                )
            elif isinstance(item, SwarmWireDef):
                non_fn_items.append(item)
            elif isinstance(item, PhaseDef):
                env_p: List[Dict[str, Type]] = [{}]
                for p in item.params:
                    env_p[0][p.name] = self._resolve_te(p.type_expr)
                new_body_p, _ = self._rewrite_block(item.body, env_p, UNIT_TY)
                non_fn_items.append(
                    PhaseDef(
                        attrs=item.attrs,
                        name=item.name,
                        params=item.params,
                        reads=item.reads,
                        writes=item.writes,
                        transitions=item.transitions,
                        body=new_body_p,
                        span=item.span,
                        is_pub=item.is_pub,
                        exec_space=item.exec_space,
                    )
                )
            else:
                non_fn_items.append(item)

        for lm in lowered_non_generic_methods:
            fn_items.append(self._rewrite_fndef(lm))

        out_items: List[TopItem] = [
            *non_fn_items,
            *self._emitted_struct_specs,
            *fn_items,
            *self._emitted_specs,
        ]
        return Program(
            items=tuple(out_items),
            span=self.prog.span,
            cimport_headers=self.prog.cimport_headers,
            csource_files=self.prog.csource_files,
            link_libs=self.prog.link_libs,
            private_symbol_origins=self.prog.private_symbol_origins,
        )

    def _rewrite_fndef(self, fdef: FnDef) -> FnDef:
        env: List[Dict[str, Type]] = [{}]
        for p in fdef.params:
            env[0][p.name] = self._resolve_te(p.type_expr, allow_ref=True)
        ret_ty = self.fn_ret_types.get(fdef.name, UNIT_TY)
        new_reqs = tuple(self._rewrite_expr(r, env, ret_ty, expected=BOOL_TY)[0] for r in fdef.requires)
        env_ens = env + [{"result": ret_ty}]
        new_enss = tuple(self._rewrite_expr(e, env_ens, ret_ty, expected=BOOL_TY)[0] for e in fdef.ensures)
        new_body, _ = self._rewrite_block(fdef.body, env, ret_ty, expected=ret_ty)
        return FnDef(
            attrs=fdef.attrs,
            name=fdef.name,
            params=fdef.params,
            return_type=fdef.return_type,
            body=new_body,
            span=fdef.span,
            is_pub=fdef.is_pub,
            extern_abi=fdef.extern_abi,
            generic_params=(),
            impl_target=fdef.impl_target,
            is_comptime=fdef.is_comptime,
            requires=new_reqs,
            ensures=new_enss,
        )

    def _lookup_env(self, env: List[Dict[str, Type]], name: str) -> Optional[Type]:
        for scope in reversed(env):
            if name in scope:
                return scope[name]
        return None

    def _bind_let_env(self, bind: LetBind, ty: Type, env: List[Dict[str, Type]]) -> None:
        if isinstance(bind, IdentBind):
            env[-1][bind.name] = ty
        elif isinstance(bind, TupleBind):
            if isinstance(ty, TupleTy) and len(ty.elems) == len(bind.elems):
                for sb, st in zip(bind.elems, ty.elems):
                    self._bind_let_env(sb, st, env)
            else:
                for sb in bind.elems:
                    self._bind_let_env(sb, UNKNOWN_TY, env)

    def _bind_pat_env(self, pat: Pattern, ty: Type, env: List[Dict[str, Type]]) -> None:
        if isinstance(pat, VarPat):
            if isinstance(ty, OptionTy) and pat.name == "None":
                return
            if isinstance(ty, EnumTy) and ty.name in self.enum_variants:
                if pat.name in self.enum_variants[ty.name]:
                    return
            env[-1][pat.name] = ty
        elif isinstance(pat, TuplePat):
            if isinstance(ty, TupleTy) and len(ty.elems) == len(pat.elems):
                for sp, st in zip(pat.elems, ty.elems):
                    self._bind_pat_env(sp, st, env)
        elif isinstance(pat, CtorPat):
            if isinstance(ty, OptionTy) and pat.ctor_name == "Some" and len(pat.args) == 1:
                self._bind_pat_env(pat.args[0], ty.elem, env)
            elif isinstance(ty, ResultTy) and len(pat.args) == 1:
                if pat.ctor_name == "Ok":
                    self._bind_pat_env(pat.args[0], ty.ok, env)
                elif pat.ctor_name == "Err":
                    self._bind_pat_env(pat.args[0], ty.err, env)
            elif isinstance(ty, EnumTy) and ty.name in self.enum_variants:
                vpts = self.enum_variants[ty.name].get(pat.ctor_name, ())
                for sp, pt in zip(pat.args, vpts):
                    self._bind_pat_env(sp, pt, env)

    def _rewrite_block(
        self,
        block: Block,
        env: List[Dict[str, Type]],
        fn_ret: Type,
        *,
        expected: Optional[Type] = None,
    ) -> Tuple[Block, Type]:
        env.append({})
        new_stmts: List[Stmt] = []
        for st in block.stmts:
            new_stmts.append(self._rewrite_stmt(st, env, fn_ret))
        tail_ty: Type = UNIT_TY
        new_tail: Optional[Expr] = None
        if block.tail_expr is not None:
            new_tail, tail_ty = self._rewrite_expr(
                block.tail_expr, env, fn_ret, expected=expected
            )
        env.pop()
        return Block(stmts=tuple(new_stmts), tail_expr=new_tail, span=block.span, label=block.label), tail_ty

    def _rewrite_stmt(
        self, stmt: Stmt, env: List[Dict[str, Type]], fn_ret: Type
    ) -> Stmt:
        if isinstance(stmt, LetStmt):
            te = (
                self._normalize_struct_type_expr(self._subst_global_const_te(stmt.type_expr))
                if stmt.type_expr is not None
                else None
            )
            ann_ty = self._resolve_te(te) if te is not None else None
            if stmt.init is None:
                new_init: Optional[Expr] = None
                init_ty: Type = UNKNOWN_TY
            else:
                new_init, init_ty = self._rewrite_expr(
                    stmt.init, env, fn_ret, expected=ann_ty
                )
            eff_ty = ann_ty if (ann_ty is not None and ann_ty != UNKNOWN_TY) else init_ty
            self._bind_let_env(stmt.bind, eff_ty, env)
            return LetStmt(
                attrs=stmt.attrs,
                bind=stmt.bind,
                type_expr=te,
                init=new_init,
                span=stmt.span,
                is_const=stmt.is_const,
                is_uninit=stmt.is_uninit,
            )
        if isinstance(stmt, BlockYieldStmt):
            new_yv = (
                self._rewrite_expr(stmt.value, env, fn_ret)[0]
                if stmt.value is not None
                else None
            )
            return BlockYieldStmt(value=new_yv, span=stmt.span, label=stmt.label)
        if isinstance(stmt, AssignStmt):
            new_tgt, tgt_ty = self._rewrite_expr(stmt.target, env, fn_ret)
            exp_rhs = tgt_ty if (tgt_ty != UNKNOWN_TY and stmt.op not in ("<<", ">>")) else None
            new_val, _ = self._rewrite_expr(stmt.value, env, fn_ret, expected=exp_rhs)
            return AssignStmt(
                target=new_tgt,  # type: ignore[arg-type]
                value=new_val,
                span=stmt.span,
                op=stmt.op,
            )
        if isinstance(stmt, WhileStmt):
            env.append({})
            new_inits: List[CondInit] = []
            for ci in stmt.cond_inits:
                ci_te = (
                    self._normalize_struct_type_expr(self._subst_global_const_te(ci.type_expr))
                    if ci.type_expr is not None
                    else None
                )
                ci_ann = self._resolve_te(ci_te) if ci_te is not None else None
                new_ci_init, ci_ity = self._rewrite_expr(ci.init, env, fn_ret, expected=ci_ann)
                eff_ci_ty = ci_ann if (ci_ann is not None and ci_ann != UNKNOWN_TY) else ci_ity
                if ci.kind == "decl":
                    if stmt.is_bare_decl_cond and isinstance(eff_ci_ty, OptionTy):
                        env[-1][ci.name] = eff_ci_ty.elem
                    else:
                        env[-1][ci.name] = eff_ci_ty
                new_inits.append(
                    CondInit(kind=ci.kind, name=ci.name, type_expr=ci_te, init=new_ci_init, span=ci.span)
                )
            new_c, _ = self._rewrite_expr(stmt.cond, env, fn_ret, expected=(None if stmt.is_bare_decl_cond else BOOL_TY))
            new_invs = tuple(self._rewrite_expr(inv, env, fn_ret, expected=BOOL_TY)[0] for inv in stmt.invariants)
            new_dec = self._rewrite_expr(stmt.decreases, env, fn_ret)[0] if stmt.decreases is not None else None
            new_b, _ = self._rewrite_block(stmt.body, env, fn_ret)
            env.pop()
            return WhileStmt(
                cond=new_c,
                body=new_b,
                span=stmt.span,
                label=stmt.label,
                cond_inits=tuple(new_inits),
                is_bare_decl_cond=stmt.is_bare_decl_cond,
                attrs=stmt.attrs,
                invariants=new_invs,
                decreases=new_dec,
            )
        if isinstance(stmt, ForEachStmt):
            new_it, _ = self._rewrite_expr(stmt.iterable, env, fn_ret)
            env.append({stmt.var: UNKNOWN_TY})
            new_invs = tuple(self._rewrite_expr(inv, env, fn_ret, expected=BOOL_TY)[0] for inv in stmt.invariants)
            new_b, _ = self._rewrite_block(stmt.body, env, fn_ret)
            env.pop()
            return ForEachStmt(
                var=stmt.var,
                iterable=new_it,
                body=new_b,
                span=stmt.span,
                label=stmt.label,
                attrs=stmt.attrs,
                invariants=new_invs,
            )
        if isinstance(stmt, ForStmt):
            new_s, s_ty = self._rewrite_expr(stmt.start, env, fn_ret)
            new_e, e_ty = self._rewrite_expr(stmt.end, env, fn_ret)
            idx_ty = s_ty
            if _is_unsuffixed_int_lit(stmt.start) and is_int_type(e_ty):
                idx_ty = e_ty
            env.append({stmt.var: idx_ty})
            new_invs = tuple(self._rewrite_expr(inv, env, fn_ret, expected=BOOL_TY)[0] for inv in stmt.invariants)
            new_dec = self._rewrite_expr(stmt.decreases, env, fn_ret)[0] if stmt.decreases is not None else None
            new_b, _ = self._rewrite_block(stmt.body, env, fn_ret)
            env.pop()
            return ForStmt(
                var=stmt.var,
                start=new_s,
                end=new_e,
                body=new_b,
                span=stmt.span,
                label=stmt.label,
                inclusive=stmt.inclusive,
                attrs=stmt.attrs,
                invariants=new_invs,
                decreases=new_dec,
            )
        if isinstance(stmt, ParForStmt):
            new_s, s_ty = self._rewrite_expr(stmt.start, env, fn_ret)
            new_e, e_ty = self._rewrite_expr(stmt.end, env, fn_ret)
            new_gidx = self._rewrite_expr(stmt.gpu_index, env, fn_ret)[0] if stmt.gpu_index is not None else None
            new_tile = self._rewrite_expr(stmt.tile, env, fn_ret)[0] if stmt.tile is not None else None
            new_halo = self._rewrite_expr(stmt.halo, env, fn_ret)[0] if stmt.halo is not None else None
            new_threads = self._rewrite_expr(stmt.threads, env, fn_ret)[0] if stmt.threads is not None else None
            idx_ty = s_ty
            if _is_unsuffixed_int_lit(stmt.start) and is_int_type(e_ty):
                idx_ty = e_ty
            env.append({stmt.var: idx_ty})
            new_b, _ = self._rewrite_block(stmt.body, env, fn_ret)
            env.pop()
            return ParForStmt(
                var=stmt.var,
                start=new_s,
                end=new_e,
                body=new_b,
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
            if stmt.value is not None:
                new_v, _ = self._rewrite_expr(stmt.value, env, fn_ret, expected=fn_ret)
                return ReturnStmt(value=new_v, span=stmt.span)
            return stmt
        if isinstance(stmt, (BreakStmt, ContinueStmt)):
            return stmt
        if isinstance(stmt, ExprStmt):
            new_e, _ = self._rewrite_expr(stmt.expr, env, fn_ret)
            return ExprStmt(expr=new_e, span=stmt.span)
        return stmt

    def _rewrite_expr(
        self,
        expr: Expr,
        env: List[Dict[str, Type]],
        fn_ret: Type,
        *,
        expected: Optional[Type] = None,
    ) -> Tuple[Expr, Type]:
        if isinstance(expr, LitExpr):
            if expr.kind == "int":
                if expr.suffix is not None:
                    return expr, PrimTy(expr.suffix)
                if expected is not None and is_int_type(expected):
                    return expr, expected
                return expr, I64_TY
            if expr.kind == "byte":
                return expr, U8_TY
            if expr.kind == "float":
                if expr.suffix is not None:
                    return expr, PrimTy(expr.suffix)
                if expected is not None and is_float_type(expected):
                    return expr, expected
                return expr, F64_TY
            if expr.kind == "bool":
                return expr, BOOL_TY
            if expr.kind == "str":
                return expr, CSTR_TY
            return expr, UNIT_TY

        if isinstance(expr, BytesLitExpr):
            if (
                isinstance(expected, FixedArrayTy)
                and expected.elem == U8_TY
                and len(expr.value) == expected.size
            ):
                return expr, expected
            return expr, SliceTy(U8_TY, is_mut=False)

        if isinstance(expr, IdentExpr):
            local_ty = self._lookup_env(env, expr.name)
            if local_ty is not None:
                return expr, local_ty
            if expr.name in self.const_types:
                return expr, self.const_types[expr.name]
            if expr.name == "None" and isinstance(expected, OptionTy):
                return expr, expected
            for ename, vmap in self.enum_variants.items():
                if expr.name in vmap and len(vmap[expr.name]) == 0:
                    return expr, EnumTy(ename)
            if expr.name in self.fn_param_types and expr.name in self.fn_ret_types:
                return expr, FnTy(self.fn_param_types[expr.name], self.fn_ret_types[expr.name])
            return expr, UNKNOWN_TY

        if isinstance(expr, PathExpr):
            if expr.qualifier == "Option" and expr.member == "None":
                return expr, (expected if isinstance(expected, OptionTy) else UNKNOWN_TY)
            if expr.qualifier in self.enums:
                return expr, EnumTy(expr.qualifier)
            return expr, UNKNOWN_TY

        if isinstance(expr, StructLitExpr):
            if expr.name in self.generic_structs:
                gs = self.generic_structs[expr.name]
                if expr.type_args:
                    norm_targs: List[Union[TypeExpr, int]] = [
                        self._normalize_struct_type_expr(self._subst_global_const_te(a))
                        if isinstance(a, TypeExpr)
                        else a
                        for a in expr.type_args
                    ]
                    spec_name = self._instantiate_generic_struct(expr.name, norm_targs, expr.span)
                    fmap = self.struct_fields.get(spec_name, {})
                    new_fields = []
                    for fn, fe in expr.fields:
                        nfe, _ = self._rewrite_expr(fe, env, fn_ret, expected=fmap.get(fn))
                        new_fields.append((fn, nfe))
                    return (
                        StructLitExpr(name=spec_name, fields=tuple(new_fields), span=expr.span),
                        StructTy(spec_name),
                    )
                # Infer generic struct args from field expressions (and expected type if available)
                new_fields = []
                field_val_tys: Dict[str, Type] = {}
                for fn, fe in expr.fields:
                    nfe, fty = self._rewrite_expr(fe, env, fn_ret)
                    new_fields.append((fn, nfe))
                    field_val_tys[fn] = fty
                tp_names = {gp.name for gp in gs.generic_params if not gp.is_const}
                cp_names = {gp.name for gp in gs.generic_params if gp.is_const}
                tmap: Dict[str, Type] = {}
                cmap: Dict[str, int] = {}
                if isinstance(expected, StructTy) and expected.name in self._struct_spec_origins:
                    orig_s, orig_args = self._struct_spec_origins[expected.name]
                    if orig_s == expr.name and len(orig_args) == len(gs.generic_params):
                        for gp, oa in zip(gs.generic_params, orig_args):
                            if gp.is_const and isinstance(oa, int):
                                cmap[gp.name] = oa
                            elif not gp.is_const and isinstance(oa, Type):
                                tmap[gp.name] = oa
                for f in gs.fields:
                    if f.name in field_val_tys:
                        self._unify_type_expr(
                            f.type_expr,
                            field_val_tys[f.name],
                            tp_names,
                            cp_names,
                            tmap,
                            cmap,
                            expr.span,
                        )
                inferred_args: List[Union[TypeExpr, int]] = []
                for gp in gs.generic_params:
                    if gp.is_const:
                        if gp.name not in cmap:
                            raise ZcError.single(
                                code="E2001",
                                message=f"cannot infer const generic parameter `{gp.name}` for struct `{expr.name}`; specify `{expr.name}[...]`",
                                span=expr.span,
                            )
                        inferred_args.append(cmap[gp.name])
                    else:
                        if gp.name not in tmap:
                            raise ZcError.single(
                                code="E2001",
                                message=f"cannot infer type parameter `{gp.name}` for struct `{expr.name}`; specify `{expr.name}[...]`",
                                span=expr.span,
                            )
                        inferred_args.append(_type_to_ast(tmap[gp.name], expr.span))
                spec_name = self._instantiate_generic_struct(expr.name, inferred_args, expr.span)
                return (
                    StructLitExpr(name=spec_name, fields=tuple(new_fields), span=expr.span),
                    StructTy(spec_name),
                )
            if expr.type_args:
                raise ZcError.single(
                    code="E2001",
                    message=f"struct `{expr.name}` is not generic and does not accept type arguments",
                    span=expr.span,
                )
            fmap = self.struct_fields.get(expr.name, {})
            new_fields = []
            for fn, fe in expr.fields:
                nfe, _ = self._rewrite_expr(fe, env, fn_ret, expected=fmap.get(fn))
                new_fields.append((fn, nfe))
            return (
                StructLitExpr(name=expr.name, fields=tuple(new_fields), span=expr.span),
                StructTy(expr.name) if expr.name in self.structs else UNKNOWN_TY,
            )

        if isinstance(expr, Block):
            return self._rewrite_block(expr, env, fn_ret, expected=expected)

        if isinstance(expr, RegionExpr):
            nb, ty = self._rewrite_block(expr.body, env, fn_ret, expected=expected)
            return RegionExpr(body=nb, span=expr.span), ty

        if isinstance(expr, RawBlockExpr):
            nb, ty = self._rewrite_block(expr.body, env, fn_ret, expected=expected)
            return RawBlockExpr(body=nb, span=expr.span), ty

        if isinstance(expr, ChainedCmpExpr):
            new_ops = tuple(self._rewrite_expr(o, env, fn_ret)[0] for o in expr.operands)
            return ChainedCmpExpr(operands=new_ops, ops=expr.ops, span=expr.span), BOOL_TY

        if isinstance(expr, TernaryExpr):
            nc, _ = self._rewrite_expr(expr.cond, env, fn_ret, expected=BOOL_TY)
            nt, tt = self._rewrite_expr(expr.then_expr, env, fn_ret, expected=expected)
            exp_el = expected if expected is not None else (tt if tt != UNKNOWN_TY else None)
            ne, et = self._rewrite_expr(expr.else_expr, env, fn_ret, expected=exp_el)
            res_ty = expected if expected is not None else (tt if tt != UNKNOWN_TY else et)
            return TernaryExpr(cond=nc, then_expr=nt, else_expr=ne, span=expr.span), res_ty

        if isinstance(expr, SizeofExpr):
            te = self._normalize_struct_type_expr(self._subst_global_const_te(expr.target_type))
            return SizeofExpr(target_type=te, span=expr.span), U64_TY

        if isinstance(expr, IfExpr):
            env.append({})
            new_inits: List[CondInit] = []
            for ci in expr.cond_inits:
                ci_te = (
                    self._normalize_struct_type_expr(self._subst_global_const_te(ci.type_expr))
                    if ci.type_expr is not None
                    else None
                )
                ci_ann = self._resolve_te(ci_te) if ci_te is not None else None
                new_ci_init, ci_ity = self._rewrite_expr(ci.init, env, fn_ret, expected=ci_ann)
                eff_ci_ty = ci_ann if (ci_ann is not None and ci_ann != UNKNOWN_TY) else ci_ity
                if ci.kind == "decl":
                    if expr.is_bare_decl_cond and isinstance(eff_ci_ty, OptionTy):
                        env[-1][ci.name] = eff_ci_ty.elem
                    else:
                        env[-1][ci.name] = eff_ci_ty
                new_inits.append(
                    CondInit(kind=ci.kind, name=ci.name, type_expr=ci_te, init=new_ci_init, span=ci.span)
                )
            nc, _ = self._rewrite_expr(expr.cond, env, fn_ret, expected=(None if expr.is_bare_decl_cond else BOOL_TY))
            nt, tt = self._rewrite_block(expr.then_block, env, fn_ret, expected=expected)
            env.pop()
            if expr.else_branch is None:
                return (
                    IfExpr(
                        cond=nc,
                        then_block=nt,
                        else_branch=None,
                        span=expr.span,
                        branch_hint=expr.branch_hint,
                        cond_inits=tuple(new_inits),
                        is_bare_decl_cond=expr.is_bare_decl_cond,
            must_diverge=expr.must_diverge,
                    ),
                    UNIT_TY,
                )
            exp_el = expected if expected is not None else (tt if tt != UNKNOWN_TY else None)
            if isinstance(expr.else_branch, Block):
                ne, et = self._rewrite_block(expr.else_branch, env, fn_ret, expected=exp_el)
            else:
                ne_expr, et = self._rewrite_expr(expr.else_branch, env, fn_ret, expected=exp_el)
                assert isinstance(ne_expr, IfExpr)
                ne = ne_expr
            res_ty = expected if expected is not None else (tt if tt != UNKNOWN_TY else et)
            return (
                IfExpr(
                    cond=nc,
                    then_block=nt,
                    else_branch=ne,
                    span=expr.span,
                    branch_hint=expr.branch_hint,
                    cond_inits=tuple(new_inits),
                    is_bare_decl_cond=expr.is_bare_decl_cond,
            must_diverge=expr.must_diverge,
                ),
                res_ty,
            )

        if isinstance(expr, MatchExpr):
            ns, st = self._rewrite_expr(expr.scrutinee, env, fn_ret)
            new_arms: List[MatchArm] = []
            res_ty: Type = expected if expected is not None else UNKNOWN_TY
            for arm in expr.arms:
                env.append({})
                self._bind_pat_env(arm.pattern, st, env)
                exp_arm = expected if expected is not None else (res_ty if res_ty != UNKNOWN_TY else None)
                nb, at = self._rewrite_expr(arm.body, env, fn_ret, expected=exp_arm)
                env.pop()
                if res_ty == UNKNOWN_TY and at != UNKNOWN_TY:
                    res_ty = at
                new_arms.append(MatchArm(pattern=arm.pattern, body=nb, span=arm.span))
            return MatchExpr(scrutinee=ns, arms=tuple(new_arms), span=expr.span), res_ty

        if isinstance(expr, ParallelExpr):
            nsh, _ = self._rewrite_expr(expr.shared, env, fn_ret)
            exp_l = expected.elems[0] if (isinstance(expected, TupleTy) and len(expected.elems) == 2) else None
            exp_r = expected.elems[1] if (isinstance(expected, TupleTy) and len(expected.elems) == 2) else None
            nl, tl = self._rewrite_expr(expr.left, env, fn_ret, expected=exp_l)
            nr, tr = self._rewrite_expr(expr.right, env, fn_ret, expected=exp_r)
            return ParallelExpr(left=nl, right=nr, shared=nsh, span=expr.span), TupleTy((tl, tr))

        if isinstance(expr, ParReduceExpr):
            new_s, s_ty = self._rewrite_expr(expr.start, env, fn_ret)
            new_e, e_ty = self._rewrite_expr(expr.end, env, fn_ret)
            new_gidx = self._rewrite_expr(expr.gpu_index, env, fn_ret)[0] if expr.gpu_index is not None else None
            new_tile = self._rewrite_expr(expr.tile, env, fn_ret)[0] if expr.tile is not None else None
            new_halo = self._rewrite_expr(expr.halo, env, fn_ret)[0] if expr.halo is not None else None
            new_threads = self._rewrite_expr(expr.threads, env, fn_ret)[0] if expr.threads is not None else None
            idx_ty = s_ty
            if _is_unsuffixed_int_lit(expr.start) and is_int_type(e_ty):
                idx_ty = e_ty
            env.append({expr.var: idx_ty})
            new_b, b_ty = self._rewrite_block(expr.body, env, fn_ret, expected=expected)
            env.pop()
            return (
                ParReduceExpr(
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
                ),
                b_ty,
            )

        if isinstance(expr, ClosureExpr):
            exp_fn = expected if isinstance(expected, FnTy) else None
            c_scope: Dict[str, Type] = {}
            ptys: List[Type] = []
            for idx, cp in enumerate(expr.params):
                if cp.type_expr is not None:
                    pt = self._resolve_te(cp.type_expr)
                elif exp_fn is not None and idx < len(exp_fn.params):
                    pt = exp_fn.params[idx]
                else:
                    pt = UNKNOWN_TY
                c_scope[cp.name] = pt
                ptys.append(pt)
            c_ret = (
                self._resolve_te(expr.return_type, allow_void=True)
                if expr.return_type is not None
                else (exp_fn.return_type if exp_fn is not None else UNKNOWN_TY)
            )
            env.append(c_scope)
            nb, bt = self._rewrite_expr(
                expr.body,
                env,
                c_ret if c_ret != UNKNOWN_TY else UNIT_TY,
                expected=(c_ret if c_ret != UNKNOWN_TY else None),
            )
            env.pop()
            eff_ret = c_ret if c_ret != UNKNOWN_TY else bt
            return (
                ClosureExpr(
                    params=expr.params,
                    return_type=expr.return_type,
                    body=nb,
                    span=expr.span,
                ),
                FnTy(tuple(ptys), eff_ret),
            )

        if isinstance(expr, UnaryExpr):
            no, ot = self._rewrite_expr(expr.operand, env, fn_ret, expected=expected)
            rty = BOOL_TY if expr.op == "!" else ot
            return UnaryExpr(op=expr.op, operand=no, span=expr.span), rty

        if isinstance(expr, BinExpr):
            if expr.op == "??":
                exp_opt = OptionTy(expected) if expected is not None else None
                nl, lt = self._rewrite_expr(expr.left, env, fn_ret, expected=exp_opt)
                elem_exp = lt.elem if isinstance(lt, OptionTy) else expected
                nr, rt = self._rewrite_expr(expr.right, env, fn_ret, expected=elem_exp)
                res_t = lt.elem if isinstance(lt, OptionTy) else rt
                return BinExpr(op=expr.op, left=nl, right=nr, span=expr.span), res_t
            if expr.op in ("&&", "||"):
                nl, _ = self._rewrite_expr(expr.left, env, fn_ret, expected=BOOL_TY)
                nr, _ = self._rewrite_expr(expr.right, env, fn_ret, expected=BOOL_TY)
                return BinExpr(op=expr.op, left=nl, right=nr, span=expr.span), BOOL_TY
            nl, lt = self._rewrite_expr(expr.left, env, fn_ret)
            nr, rt = self._rewrite_expr(expr.right, env, fn_ret)
            if expr.op in ("==", "!=", "<", "<=", ">", ">="):
                return BinExpr(op=expr.op, left=nl, right=nr, span=expr.span), BOOL_TY
            if expr.op in ("<<", ">>"):
                return BinExpr(op=expr.op, left=nl, right=nr, span=expr.span), lt
            if _is_unsuffixed_int_lit(expr.left) and is_int_type(rt):
                res_t = rt
            elif _is_unsuffixed_float_lit(expr.left) and is_float_type(rt):
                res_t = rt
            elif lt != UNKNOWN_TY:
                res_t = lt
            else:
                res_t = rt
            return BinExpr(op=expr.op, left=nl, right=nr, span=expr.span), res_t

        if isinstance(expr, CastExpr):
            ne, _ = self._rewrite_expr(expr.expr, env, fn_ret)
            te = self._normalize_struct_type_expr(self._subst_global_const_te(expr.target_type))
            dt = self._resolve_te(te)
            return CastExpr(expr=ne, target_type=te, span=expr.span), dt

        if isinstance(expr, TupleExpr):
            exp_elems = (
                expected.elems
                if (isinstance(expected, TupleTy) and len(expected.elems) == len(expr.elems))
                else (None,) * len(expr.elems)
            )
            new_elems: List[Expr] = []
            elem_tys: List[Type] = []
            for el, et in zip(expr.elems, exp_elems):
                nel, nty = self._rewrite_expr(el, env, fn_ret, expected=et)
                new_elems.append(nel)
                elem_tys.append(nty)
            return TupleExpr(elems=tuple(new_elems), span=expr.span), TupleTy(tuple(elem_tys))

        if isinstance(expr, TupleIndexExpr):
            nt, tt = self._rewrite_expr(expr.target, env, fn_ret)
            et = (
                tt.elems[expr.index]
                if (isinstance(tt, TupleTy) and 0 <= expr.index < len(tt.elems))
                else UNKNOWN_TY
            )
            return TupleIndexExpr(target=nt, index=expr.index, span=expr.span), et

        if isinstance(expr, FieldExpr):
            # Dot-qualified 0-ary enum variant `Enum.Variant` or flags member `Flags.Member`
            if (
                isinstance(expr.target, IdentExpr)
                and self._lookup_env(env, expr.target.name) is None
            ):
                if expr.target.name in self.enums:
                    return (
                        PathExpr(qualifier=expr.target.name, member=expr.field, span=expr.span),
                        EnumTy(expr.target.name),
                    )
                if expr.target.name in self.flags:
                    fdef = self.flags[expr.target.name]
                    u_ty = (
                        PrimTy(fdef.underlying_type.name)
                        if isinstance(fdef.underlying_type, PrimType)
                        else U32_TY
                    )
                    return expr, FlagsTy(expr.target.name, u_ty)
            nt, tt = self._rewrite_expr(expr.target, env, fn_ret)
            ft = UNKNOWN_TY
            if isinstance(tt, StructTy) and tt.name in self.struct_fields:
                ft = self.struct_fields[tt.name].get(expr.field, UNKNOWN_TY)
            return FieldExpr(target=nt, field=expr.field, span=expr.span), ft

        if isinstance(expr, IndexExpr):
            nt, tt = self._rewrite_expr(expr.target, env, fn_ret)
            ni, _ = self._rewrite_expr(expr.index, env, fn_ret)
            et = tt.elem if isinstance(tt, (FixedArrayTy, VarArrayTy, SliceTy)) else UNKNOWN_TY
            return IndexExpr(target=nt, index=ni, span=expr.span), et

        if isinstance(expr, SubSliceExpr):
            nt, tt = self._rewrite_expr(expr.target, env, fn_ret)
            ns, _ = self._rewrite_expr(expr.start, env, fn_ret)
            ne, _ = self._rewrite_expr(expr.end, env, fn_ret)
            rt = (
                SliceTy(tt.elem, is_mut=expr.is_mut)
                if isinstance(tt, (FixedArrayTy, VarArrayTy, SliceTy))
                else UNKNOWN_TY
            )
            return (
                SubSliceExpr(
                    target=nt,
                    start=ns,
                    end=ne,
                    is_mut=expr.is_mut,
                    span=expr.span,
                    inclusive=expr.inclusive,
                ),
                rt,
            )

        if isinstance(expr, ArrayRepeatExpr):
            exp_el = expected.elem if isinstance(expected, FixedArrayTy) else None
            nv, vt = self._rewrite_expr(expr.value, env, fn_ret, expected=exp_el)
            cnt: Union[int, str] = expr.count
            if isinstance(cnt, str):
                self._check_const_visibility(cnt, expr.span)
                if cnt in self.const_ints:
                    cnt = self.const_ints[cnt]
            rt = (
                FixedArrayTy(vt, cnt)
                if (isinstance(cnt, int) and vt != UNKNOWN_TY)
                else UNKNOWN_TY
            )
            return ArrayRepeatExpr(value=nv, count=cnt, span=expr.span), rt

        if isinstance(expr, ArrayLitExpr):
            exp_el = expected.elem if isinstance(expected, (FixedArrayTy, VarArrayTy)) else None
            new_els: List[Expr] = []
            el_tys: List[Type] = []
            for el in expr.elems:
                nel, nty = self._rewrite_expr(el, env, fn_ret, expected=exp_el)
                new_els.append(nel)
                el_tys.append(nty)
            if isinstance(expected, VarArrayTy):
                return (
                    VarArrayLitExpr(
                        elem_type=_type_to_ast(expected.elem, expr.span),
                        elems=tuple(new_els),
                        span=expr.span,
                    ),
                    expected,
                )
            eff_el = exp_el if exp_el is not None else UNKNOWN_TY
            if eff_el == UNKNOWN_TY:
                for el, et in zip(expr.elems, el_tys):
                    if not _is_unsuffixed_int_lit(el) and not _is_unsuffixed_float_lit(el) and et != UNKNOWN_TY:
                        eff_el = et
                        break
            if eff_el == UNKNOWN_TY and el_tys:
                eff_el = el_tys[0]
            rt = FixedArrayTy(eff_el, len(new_els)) if eff_el != UNKNOWN_TY else UNKNOWN_TY
            return ArrayLitExpr(elems=tuple(new_els), span=expr.span), rt

        if isinstance(expr, ArrayFillExpr):
            exp_el = expected.elem if isinstance(expected, FixedArrayTy) else None
            new_prefix = tuple(
                self._rewrite_expr(el, env, fn_ret, expected=exp_el)[0]
                for el in expr.prefix
            )
            new_entries = tuple(
                ArrayInitEntry(
                    start=self._rewrite_expr(ent.start, env, fn_ret)[0],
                    end=(
                        self._rewrite_expr(ent.end, env, fn_ret)[0]
                        if ent.end is not None
                        else None
                    ),
                    inclusive=ent.inclusive,
                    value=self._rewrite_expr(ent.value, env, fn_ret, expected=exp_el)[0],
                    span=ent.span,
                )
                for ent in expr.entries
            )
            new_fill = (
                self._rewrite_expr(expr.fill, env, fn_ret, expected=exp_el)[0]
                if expr.fill is not None
                else None
            )
            return (
                ArrayFillExpr(
                    prefix=new_prefix,
                    entries=new_entries,
                    fill=new_fill,
                    span=expr.span,
                ),
                expected if isinstance(expected, FixedArrayTy) else UNKNOWN_TY,
            )

        if isinstance(expr, RangeExpr):
            ns, st = self._rewrite_expr(expr.start, env, fn_ret)
            ne, et = self._rewrite_expr(expr.end, env, fn_ret)
            el_t = st if st != UNKNOWN_TY else et
            return (
                RangeExpr(start=ns, end=ne, span=expr.span, inclusive=expr.inclusive),
                RangeTy(el_t, inclusive=expr.inclusive) if el_t != UNKNOWN_TY else UNKNOWN_TY,
            )

        if isinstance(expr, UninitExpr):
            return expr, (expected if expected is not None else UNKNOWN_TY)

        if isinstance(expr, VarArrayNewExpr):
            nc, _ = self._rewrite_expr(expr.cap, env, fn_ret)
            norm_et = self._normalize_struct_type_expr(self._subst_global_const_te(expr.elem_type))
            et = self._resolve_te(norm_et)
            return (
                VarArrayNewExpr(elem_type=norm_et, cap=nc, span=expr.span),
                VarArrayTy(et) if et != UNKNOWN_TY else UNKNOWN_TY,
            )

        if isinstance(expr, VarArrayLitExpr):
            norm_et = self._normalize_struct_type_expr(self._subst_global_const_te(expr.elem_type))
            et = self._resolve_te(norm_et)
            new_els = tuple(
                self._rewrite_expr(
                    e, env, fn_ret, expected=(et if et != UNKNOWN_TY else None)
                )[0]
                for e in expr.elems
            )
            return (
                VarArrayLitExpr(elem_type=norm_et, elems=new_els, span=expr.span),
                VarArrayTy(et) if et != UNKNOWN_TY else UNKNOWN_TY,
            )

        if isinstance(expr, ChanNewExpr):
            np = (
                self._rewrite_expr(expr.producers, env, fn_ret)[0]
                if expr.producers is not None
                else None
            )
            nc, _ = self._rewrite_expr(expr.cap, env, fn_ret)
            norm_et = self._normalize_struct_type_expr(self._subst_global_const_te(expr.elem_type))
            et = self._resolve_te(norm_et)
            return (
                ChanNewExpr(elem_type=norm_et, producers=np, cap=nc, span=expr.span),
                ChanTy(et) if et != UNKNOWN_TY else UNKNOWN_TY,
            )

        if isinstance(expr, TryExpr):
            exp_inner: Optional[Type] = None
            if expected is not None and isinstance(fn_ret, ResultTy):
                exp_inner = ResultTy(expected, fn_ret.err)
            elif expected is not None and isinstance(fn_ret, OptionTy):
                exp_inner = OptionTy(expected)
            ne, it = self._rewrite_expr(expr.expr, env, fn_ret, expected=exp_inner)
            if isinstance(it, ResultTy):
                return TryExpr(expr=ne, span=expr.span), it.ok
            if isinstance(it, OptionTy):
                return TryExpr(expr=ne, span=expr.span), it.elem
            return TryExpr(expr=ne, span=expr.span), UNKNOWN_TY

        if isinstance(expr, CallExpr):
            return self._rewrite_call_expr(expr, env, fn_ret, expected=expected)

        return expr, UNKNOWN_TY

    def _rewrite_call_expr(
        self,
        expr: CallExpr,
        env: List[Dict[str, Type]],
        fn_ret: Type,
        *,
        expected: Optional[Type] = None,
    ) -> Tuple[Expr, Type]:
        callee = expr.callee

        # 1. Associated function call `Type::method(...)`, `Type[T].method(...)`, or `Enum::Variant(...)`
        if isinstance(callee, PathExpr):
            if callee.type_args and callee.qualifier in self.generic_structs:
                norm_targs = [
                    self._normalize_struct_type_expr(self._subst_global_const_te(a))
                    if isinstance(a, TypeExpr)
                    else a
                    for a in callee.type_args
                ]
                spec_struct = self._instantiate_generic_struct(callee.qualifier, norm_targs, callee.span)
                if (spec_struct, callee.member) in self.methods:
                    return self._rewrite_call_expr(
                        CallExpr(
                            callee=PathExpr(qualifier=spec_struct, member=callee.member, span=callee.span),
                            args=expr.args,
                            span=expr.span,
                            turbofish_args=expr.turbofish_args,
                        ),
                        env,
                        fn_ret,
                        expected=expected,
                    )
                gkey_p = (callee.qualifier, callee.member)
                if gkey_p in self.generic_methods:
                    gentry = self.generic_methods[gkey_p]
                    _, orig_args = self._struct_spec_origins[spec_struct]
                    return self._rewrite_generic_impl_call(
                        gentry=gentry,
                        spec_struct=spec_struct,
                        orig_args=orig_args,
                        recv_arg=None,
                        raw_args=expr.args,
                        method_turbofish=expr.turbofish_args,
                        callee_span=callee.span,
                        call_span=expr.span,
                        env=env,
                        fn_ret=fn_ret,
                        expected=expected,
                    )
            if not callee.type_args and callee.qualifier in self._struct_spec_origins:
                orig_s, orig_args = self._struct_spec_origins[callee.qualifier]
                if (callee.qualifier, callee.member) not in self.methods and (orig_s, callee.member) in self.generic_methods:
                    return self._rewrite_generic_impl_call(
                        gentry=self.generic_methods[(orig_s, callee.member)],
                        spec_struct=callee.qualifier,
                        orig_args=orig_args,
                        recv_arg=None,
                        raw_args=expr.args,
                        method_turbofish=expr.turbofish_args,
                        callee_span=callee.span,
                        call_span=expr.span,
                        env=env,
                        fn_ret=fn_ret,
                        expected=expected,
                    )
            if not callee.type_args and (callee.qualifier, callee.member) in self.generic_methods:
                return self._rewrite_generic_impl_call(
                    gentry=self.generic_methods[(callee.qualifier, callee.member)],
                    spec_struct=None,
                    orig_args=None,
                    recv_arg=None,
                    raw_args=expr.args,
                    method_turbofish=expr.turbofish_args,
                    callee_span=callee.span,
                    call_span=expr.span,
                    env=env,
                    fn_ret=fn_ret,
                    expected=expected,
                )
            mkey = (callee.qualifier, callee.member)
            if mkey in self.methods:
                mentry = self.methods[mkey]
                exp_params_m: Tuple[Optional[Type], ...] = ()
                if mentry.concrete_name is not None:
                    exp_params_m = self.fn_param_types.get(mentry.concrete_name, ())
                elif expr.turbofish_args:
                    exp_params_m = self._turbofish_param_expectations(
                        mentry.fdef, mentry.gparams, callee.qualifier, expr.turbofish_args
                    )
                new_args: List[Expr] = []
                arg_tys: List[Type] = []
                for idx, a in enumerate(expr.args):
                    exp_a = exp_params_m[idx] if idx < len(exp_params_m) else None
                    if exp_a == UNKNOWN_TY:
                        exp_a = None
                    na, at = self._rewrite_expr(a, env, fn_ret, expected=exp_a)
                    new_args.append(na)
                    arg_tys.append(at)
                if mentry.concrete_name is not None:
                    if expr.turbofish_args:
                        raise ZcError.single(
                            code="E2001",
                            message=f"method `{callee.qualifier}::{callee.member}` is not generic",
                            span=expr.span,
                        )
                    cname = mentry.concrete_name
                    return (
                        CallExpr(
                            callee=IdentExpr(name=cname, span=callee.span),
                            args=tuple(new_args),
                            span=expr.span,
                        ),
                        self.fn_ret_types.get(cname, UNKNOWN_TY),
                    )
                spec_name = self._instantiate_generic(
                    template_id=f"impl:{callee.qualifier}::{callee.member}",
                    display_name=f"{callee.qualifier}::{callee.member}",
                    fdef=mentry.fdef,
                    gparams=mentry.gparams,
                    self_target=callee.qualifier,
                    turbofish_args=expr.turbofish_args,
                    arg_exprs=tuple(new_args),
                    arg_tys=tuple(arg_tys),
                    call_span=expr.span,
                    expected=expected,
                )
                return (
                    CallExpr(
                        callee=IdentExpr(name=spec_name, span=callee.span),
                        args=tuple(new_args),
                        span=expr.span,
                    ),
                    self.fn_ret_types.get(spec_name, UNKNOWN_TY),
                )

            # Result::Ok / Result::Err / Option::Some / Enum::Variant
            new_args = []
            arg_tys = []
            for idx, a in enumerate(expr.args):
                exp_a: Optional[Type] = None
                if callee.qualifier == "Result" and isinstance(expected, ResultTy):
                    exp_a = expected.ok if callee.member == "Ok" else expected.err
                elif callee.qualifier == "Option" and callee.member == "Some" and isinstance(expected, OptionTy):
                    exp_a = expected.elem
                na, at = self._rewrite_expr(a, env, fn_ret, expected=exp_a)
                new_args.append(na)
                arg_tys.append(at)
            rty = self._infer_ctor_call_ret(callee, arg_tys, expr.turbofish_args, expected)
            return (
                CallExpr(
                    callee=callee,
                    args=tuple(new_args),
                    span=expr.span,
                    turbofish_args=expr.turbofish_args,
                ),
                rty,
            )

        # 2. Method call `recv.method(args...)`, dot-qualified `Enum.Variant(...)`, `Flags.from_bits(...)`, or UFCS `x.f(args...)`
        if isinstance(callee, FieldExpr):
            # 2a-0. Associated flags call `Flags.from_bits(x)`
            if (
                isinstance(callee.target, IdentExpr)
                and self._lookup_env(env, callee.target.name) is None
                and callee.target.name in self.flags
            ):
                fdef = self.flags[callee.target.name]
                u_ty = (
                    PrimTy(fdef.underlying_type.name)
                    if isinstance(fdef.underlying_type, PrimType)
                    else U32_TY
                )
                new_args = [
                    self._rewrite_expr(a, env, fn_ret, expected=u_ty if callee.field == "from_bits" else None)[0]
                    for a in expr.args
                ]
                return (
                    CallExpr(
                        callee=callee,
                        args=tuple(new_args),
                        span=expr.span,
                        turbofish_args=expr.turbofish_args,
                    ),
                    FlagsTy(callee.target.name, u_ty),
                )
            # 2a-0b. Associated `#[wire]` struct call `Pkt.validate_wire(buf)` / `encode_wire` / `wire_size`
            if (
                isinstance(callee.target, IdentExpr)
                and self._lookup_env(env, callee.target.name) is None
                and callee.target.name in self.structs
                and callee.field in ("validate_wire", "encode_wire", "wire_size")
            ):
                new_args = [self._rewrite_expr(a, env, fn_ret)[0] for a in expr.args]
                if callee.field == "validate_wire":
                    ret_w: Type = ResultTy(StructTy(callee.target.name), I32_TY)
                elif callee.field == "encode_wire":
                    ret_w = ResultTy(U64_TY, I32_TY)
                else:
                    ret_w = U64_TY
                return (
                    CallExpr(
                        callee=callee,
                        args=tuple(new_args),
                        span=expr.span,
                        turbofish_args=expr.turbofish_args,
                    ),
                    ret_w,
                )
            # 2a-0c. Single-arg generic static associated call `Box[Point].new(...)` / `Fixed[64].empty()`
            if (
                isinstance(callee.target, IndexExpr)
                and isinstance(callee.target.target, IdentExpr)
                and self._lookup_env(env, callee.target.target.name) is None
                and callee.target.target.name in self.generic_structs
            ):
                qname = callee.target.target.name
                idx_e = callee.target.index
                targ_opt: Optional[Union[TypeExpr, int]] = None
                if isinstance(idx_e, IdentExpr):
                    if _is_prim_name(idx_e.name):
                        targ_opt = PrimType(
                            name=("u64" if idx_e.name == "usize" else ("i64" if idx_e.name == "isize" else idx_e.name)),
                            span=idx_e.span,
                        )
                    else:
                        targ_opt = NamedType(name=idx_e.name, span=idx_e.span)
                elif (
                    isinstance(idx_e, LitExpr)
                    and idx_e.kind == "int"
                    and idx_e.suffix is None
                    and isinstance(idx_e.value, int)
                    and idx_e.value > 0
                ):
                    targ_opt = idx_e.value
                if targ_opt is not None:
                    path_callee = PathExpr(
                        qualifier=qname,
                        member=callee.field,
                        span=callee.span,
                        type_args=(targ_opt,),
                    )
                    return self._rewrite_call_expr(
                        CallExpr(
                            callee=path_callee,
                            args=expr.args,
                            span=expr.span,
                            turbofish_args=expr.turbofish_args,
                        ),
                        env,
                        fn_ret,
                        expected=expected,
                    )
            # 2a. Dot-qualified enum variant or associated function `Type.member(...)`
            if (
                isinstance(callee.target, IdentExpr)
                and self._lookup_env(env, callee.target.name) is None
                and (
                    callee.target.name in self.enums
                    or (callee.target.name, callee.field) in self.methods
                    or (callee.target.name, callee.field) in self.generic_methods
                    or (
                        callee.target.name in self._struct_spec_origins
                        and (self._struct_spec_origins[callee.target.name][0], callee.field) in self.generic_methods
                    )
                )
            ):
                path_callee = PathExpr(
                    qualifier=callee.target.name, member=callee.field, span=callee.span
                )
                return self._rewrite_call_expr(
                    CallExpr(
                        callee=path_callee,
                        args=expr.args,
                        span=expr.span,
                        turbofish_args=expr.turbofish_args,
                    ),
                    env,
                    fn_ret,
                    expected=expected,
                )

            new_recv, recv_ty = self._rewrite_expr(callee.target, env, fn_ret)
            if isinstance(recv_ty, (StructTy, EnumTy)):
                mkey = (recv_ty.name, callee.field)
                if mkey in self.methods:
                    mentry = self.methods[mkey]
                    if not mentry.has_self:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`{recv_ty.name}::{callee.field}` is an associated function without `self`; call it as `{recv_ty.name}.{callee.field}(...)`",
                            span=callee.span,
                        )
                    exp_params_m2: Tuple[Optional[Type], ...] = ()
                    if mentry.concrete_name is not None:
                        exp_params_m2 = self.fn_param_types.get(mentry.concrete_name, ())[1:]
                    elif expr.turbofish_args:
                        exp_params_m2 = self._turbofish_param_expectations(
                            mentry.fdef, mentry.gparams, recv_ty.name, expr.turbofish_args
                        )[1:]
                    new_args = []
                    arg_tys = []
                    for idx, a in enumerate(expr.args):
                        exp_a = exp_params_m2[idx] if idx < len(exp_params_m2) else None
                        if exp_a == UNKNOWN_TY:
                            exp_a = None
                        na, at = self._rewrite_expr(a, env, fn_ret, expected=exp_a)
                        new_args.append(na)
                        arg_tys.append(at)
                    full_args = (new_recv, *new_args)
                    full_tys = (recv_ty, *arg_tys)
                    if mentry.concrete_name is not None:
                        if expr.turbofish_args:
                            raise ZcError.single(
                                code="E2001",
                                message=f"method `{recv_ty.name}::{callee.field}` is not generic",
                                span=expr.span,
                            )
                        cname = mentry.concrete_name
                        return (
                            CallExpr(
                                callee=IdentExpr(name=cname, span=callee.span),
                                args=full_args,
                                span=expr.span,
                            ),
                            self.fn_ret_types.get(cname, UNKNOWN_TY),
                        )
                    spec_name = self._instantiate_generic(
                        template_id=f"impl:{recv_ty.name}::{callee.field}",
                        display_name=f"{recv_ty.name}::{callee.field}",
                        fdef=mentry.fdef,
                        gparams=mentry.gparams,
                        self_target=recv_ty.name,
                        turbofish_args=expr.turbofish_args,
                        arg_exprs=full_args,
                        arg_tys=full_tys,
                        call_span=expr.span,
                        expected=expected,
                    )
                    return (
                        CallExpr(
                            callee=IdentExpr(name=spec_name, span=callee.span),
                            args=full_args,
                            span=expr.span,
                        ),
                        self.fn_ret_types.get(spec_name, UNKNOWN_TY),
                    )
                if isinstance(recv_ty, StructTy) and recv_ty.name in self._struct_spec_origins:
                    orig_s, orig_args = self._struct_spec_origins[recv_ty.name]
                    gkey_i = (orig_s, callee.field)
                    if gkey_i in self.generic_methods:
                        gentry = self.generic_methods[gkey_i]
                        if not gentry.has_self:
                            raise ZcError.single(
                                code="E2001",
                                message=f"`{orig_s}::{callee.field}` is an associated function without `self`; call it as `{orig_s}.{callee.field}(...)`",
                                span=callee.span,
                            )
                        return self._rewrite_generic_impl_call(
                            gentry=gentry,
                            spec_struct=recv_ty.name,
                            orig_args=orig_args,
                            recv_arg=(new_recv, recv_ty),
                            raw_args=expr.args,
                            method_turbofish=expr.turbofish_args,
                            callee_span=callee.span,
                            call_span=expr.span,
                            env=env,
                            fn_ret=fn_ret,
                            expected=expected,
                        )
            # Built-in `.has(f)` / `.any(m)` / `.bits()` on `flags`
            if isinstance(recv_ty, FlagsTy) and callee.field in ("has", "any", "bits"):
                new_args = [
                    self._rewrite_expr(
                        a, env, fn_ret, expected=(recv_ty if callee.field in ("has", "any") else None)
                    )[0]
                    for a in expr.args
                ]
                new_callee = FieldExpr(target=new_recv, field=callee.field, span=callee.span)
                ret_fl = recv_ty.underlying if callee.field == "bits" else BOOL_TY
                return (
                    CallExpr(callee=new_callee, args=tuple(new_args), span=expr.span),
                    ret_fl,
                )
            # Built-in `.len()` / `.cap()` on arrays/slices
            if callee.field in ("len", "cap") and isinstance(
                recv_ty, (FixedArrayTy, VarArrayTy, SliceTy)
            ):
                new_args = [self._rewrite_expr(a, env, fn_ret)[0] for a in expr.args]
                new_callee = FieldExpr(target=new_recv, field=callee.field, span=callee.span)
                return (
                    CallExpr(callee=new_callee, args=tuple(new_args), span=expr.span),
                    I64_TY,
                )
            # Callable struct field takes precedence over UFCS
            has_struct_field = (
                isinstance(recv_ty, StructTy)
                and recv_ty.name in self.struct_fields
                and callee.field in self.struct_fields[recv_ty.name]
            )
            if has_struct_field:
                new_args = [self._rewrite_expr(a, env, fn_ret)[0] for a in expr.args]
                new_callee = FieldExpr(target=new_recv, field=callee.field, span=callee.span)
                fty = self.struct_fields[recv_ty.name][callee.field]  # type: ignore[union-attr]
                rty = fty.return_type if isinstance(fty, FnTy) else UNKNOWN_TY
                return (
                    CallExpr(
                        callee=new_callee,
                        args=tuple(new_args),
                        span=expr.span,
                        turbofish_args=expr.turbofish_args,
                    ),
                    rty,
                )
            # 2a.5 UFCS receiver-overloaded free functions (`x.f(a, b)` -> `f__ufcs_<T>(x, a, b)`)
            priv_ufcs_name = self._private_by_file.get((callee.span.file, callee.field))
            ufcs_ov_key = (
                (callee.field, recv_ty)
                if (callee.field, recv_ty) in self.ufcs_overloads
                else (
                    (priv_ufcs_name, recv_ty)
                    if priv_ufcs_name is not None and (priv_ufcs_name, recv_ty) in self.ufcs_overloads
                    else None
                )
            )
            if ufcs_ov_key is not None:
                mangled_ov, _ = self.ufcs_overloads[ufcs_ov_key]
                exp_params_ov = self.fn_param_types.get(mangled_ov, ())[1:]
                new_args = []
                for idx, a in enumerate(expr.args):
                    exp_a = exp_params_ov[idx] if idx < len(exp_params_ov) else None
                    if exp_a == UNKNOWN_TY:
                        exp_a = None
                    na, _ = self._rewrite_expr(a, env, fn_ret, expected=exp_a)
                    new_args.append(na)
                return (
                    CallExpr(
                        callee=IdentExpr(name=mangled_ov, span=callee.span),
                        args=(new_recv, *new_args),
                        span=expr.span,
                    ),
                    self.fn_ret_types.get(mangled_ov, UNKNOWN_TY),
                )
            # ZC 2.0: preserve method calls on `table`, `table.State`, forked table, row view, and `incremental view` (never UFCS-rewrite `.get` / `.count` / etc.!)
            is_zc20_recv = isinstance(recv_ty, (TableRefTy, ViewRefTy, RowViewTy))
            if not is_zc20_recv:
                root_e: Expr = callee.target
                if isinstance(root_e, FieldExpr):
                    root_e = root_e.target
                if isinstance(root_e, IdentExpr) and self._lookup_env(env, root_e.name) is None:
                    if root_e.name in self.table_names or root_e.name in self.view_names:
                        is_zc20_recv = True
                elif isinstance(root_e, IdentExpr):
                    lt_r = self._lookup_env(env, root_e.name)
                    if isinstance(lt_r, (TableRefTy, ViewRefTy, RowViewTy)):
                        is_zc20_recv = True
            if is_zc20_recv:
                new_args = [self._rewrite_expr(a, env, fn_ret)[0] for a in expr.args]
                new_callee = FieldExpr(target=new_recv, field=callee.field, span=callee.span)
                ret_t: Type = UNKNOWN_TY
                if callee.field == "fork":
                    t_nm = recv_ty.table_name if isinstance(recv_ty, TableRefTy) else (
                        callee.target.name if isinstance(callee.target, IdentExpr) else ""
                    )
                    ret_t = TableRefTy(t_nm, None, is_instance=True)
                elif callee.field == "get" or callee.field.startswith("get_"):
                    t_nm = recv_ty.table_name if isinstance(recv_ty, TableRefTy) else ""
                    ret_t = RowViewTy(t_nm, "")
                return (
                    CallExpr(
                        callee=new_callee,
                        args=tuple(new_args),
                        span=expr.span,
                        turbofish_args=expr.turbofish_args,
                    ),
                    ret_t,
                )

            # 2b. UFCS (`x.f(a, b)` -> `f(x, a, b)`) for free functions & container/channel builtins!
            ufcs_target_name: Optional[str] = None
            if (
                callee.field in self.generic_fns
                or callee.field in self.concrete_fns
                or callee.field in self.extern_fns
                or callee.field in _UFCS_BUILTIN_METHODS
            ):
                ufcs_target_name = callee.field
            elif priv_ufcs_name is not None and (
                priv_ufcs_name in self.generic_fns
                or priv_ufcs_name in self.concrete_fns
                or priv_ufcs_name in self.extern_fns
            ):
                ufcs_target_name = priv_ufcs_name
            if ufcs_target_name is not None:
                ufcs_call = CallExpr(
                    callee=IdentExpr(name=ufcs_target_name, span=callee.span),
                    args=(new_recv, *expr.args),
                    span=expr.span,
                    turbofish_args=expr.turbofish_args,
                )
                return self._rewrite_call_expr(ufcs_call, env, fn_ret, expected=expected)

            new_args = [self._rewrite_expr(a, env, fn_ret)[0] for a in expr.args]
            new_callee = FieldExpr(target=new_recv, field=callee.field, span=callee.span)
            return (
                CallExpr(
                    callee=new_callee,
                    args=tuple(new_args),
                    span=expr.span,
                    turbofish_args=expr.turbofish_args,
                ),
                UNKNOWN_TY,
            )

        # 3. Direct identifier call: generic fn, concrete fn, builtin, struct ctor, local closure
        if isinstance(callee, IdentExpr):
            name = callee.name
            if self._lookup_env(env, name) is None and name in self.generic_fns:
                gf = self.generic_fns[name]
                exp_params_g: Tuple[Optional[Type], ...] = ()
                if expr.turbofish_args:
                    exp_params_g = self._turbofish_param_expectations(
                        gf, gf.generic_params, None, expr.turbofish_args
                    )
                new_args = []
                arg_tys = []
                for idx, a in enumerate(expr.args):
                    exp_a = exp_params_g[idx] if idx < len(exp_params_g) else None
                    if exp_a == UNKNOWN_TY:
                        exp_a = None
                    na, at = self._rewrite_expr(a, env, fn_ret, expected=exp_a)
                    new_args.append(na)
                    arg_tys.append(at)
                spec_name = self._instantiate_generic(
                    template_id=f"fn:{name}",
                    display_name=name,
                    fdef=gf,
                    gparams=gf.generic_params,
                    self_target=None,
                    turbofish_args=expr.turbofish_args,
                    arg_exprs=tuple(new_args),
                    arg_tys=tuple(arg_tys),
                    call_span=expr.span,
                    expected=expected,
                )
                return (
                    CallExpr(
                        callee=IdentExpr(name=spec_name, span=callee.span),
                        args=tuple(new_args),
                        span=expr.span,
                    ),
                    self.fn_ret_types.get(spec_name, UNKNOWN_TY),
                )

            # UFCS receiver-overloaded free function direct call `f(x, a, b)` -> `f__ufcs_<T>(x, a, b)`
            if self._lookup_env(env, name) is None and name in self.ufcs_overload_names:
                if not expr.args:
                    raise ZcError.single(
                        code="E2001",
                        message=f"overloaded function `{name}` requires at least one argument for receiver dispatch",
                        span=expr.span,
                    )
                first_arg, first_ty = self._rewrite_expr(expr.args[0], env, fn_ret)
                if (name, first_ty) in self.ufcs_overloads:
                    mangled_ov, _ = self.ufcs_overloads[(name, first_ty)]
                    exp_params_ov = self.fn_param_types.get(mangled_ov, ())[1:]
                    rest_args: List[Expr] = []
                    for idx, a in enumerate(expr.args[1:]):
                        exp_a = exp_params_ov[idx] if idx < len(exp_params_ov) else None
                        if exp_a == UNKNOWN_TY:
                            exp_a = None
                        na, _ = self._rewrite_expr(a, env, fn_ret, expected=exp_a)
                        rest_args.append(na)
                    return (
                        CallExpr(
                            callee=IdentExpr(name=mangled_ov, span=callee.span),
                            args=(first_arg, *rest_args),
                            span=expr.span,
                        ),
                        self.fn_ret_types.get(mangled_ov, UNKNOWN_TY),
                    )
                avail = ", ".join(t.pretty() for (oname, t) in self.ufcs_overloads if oname == name)
                raise ZcError.single(
                    code="E2001",
                    message=f"no overload of `{name}` matches first argument type `{first_ty.pretty()}` (available for: {avail})",
                    span=expr.span,
                )

            # Non-generic call
            exp_params = self.fn_param_types.get(name, ())
            new_args = []
            arg_tys = []
            for idx, a in enumerate(expr.args):
                exp_a = exp_params[idx] if idx < len(exp_params) else None
                if name == "Ok" and isinstance(expected, ResultTy):
                    exp_a = expected.ok
                elif name == "Err" and isinstance(expected, ResultTy):
                    exp_a = expected.err
                elif name == "Some" and isinstance(expected, OptionTy):
                    exp_a = expected.elem
                na, at = self._rewrite_expr(a, env, fn_ret, expected=exp_a)
                new_args.append(na)
                arg_tys.append(at)
            # Free-function-style call `m(recv, ...)` resolved to an inherent `impl` method if no top-level fn exists
            if (
                self._lookup_env(env, name) is None
                and name not in self.concrete_fns
                and name not in self.extern_fns
                and arg_tys
                and isinstance(arg_tys[0], (StructTy, EnumTy))
            ):
                if (arg_tys[0].name, name) in self.methods:
                    mentry = self.methods[(arg_tys[0].name, name)]
                    if mentry.concrete_name is not None:
                        cname = mentry.concrete_name
                        return (
                            CallExpr(
                                callee=IdentExpr(name=cname, span=callee.span),
                                args=tuple(new_args),
                                span=expr.span,
                            ),
                            self.fn_ret_types.get(cname, UNKNOWN_TY),
                        )
                elif isinstance(arg_tys[0], StructTy) and arg_tys[0].name in self._struct_spec_origins:
                    orig_s, orig_args = self._struct_spec_origins[arg_tys[0].name]
                    if (orig_s, name) in self.generic_methods and self.generic_methods[(orig_s, name)].has_self:
                        return self._rewrite_generic_impl_call(
                            gentry=self.generic_methods[(orig_s, name)],
                            spec_struct=arg_tys[0].name,
                            orig_args=orig_args,
                            recv_arg=(new_args[0], arg_tys[0]),
                            raw_args=expr.args[1:],
                            method_turbofish=expr.turbofish_args,
                            callee_span=callee.span,
                            call_span=expr.span,
                            env=env,
                            fn_ret=fn_ret,
                            expected=expected,
                        )
            rty = self._infer_ident_call_ret(
                name, arg_tys, expr.turbofish_args, env, expected
            )
            return (
                CallExpr(
                    callee=callee,
                    args=tuple(new_args),
                    span=expr.span,
                    turbofish_args=expr.turbofish_args,
                ),
                rty,
            )

        # 4. General expression callee
        nc, cty = self._rewrite_expr(callee, env, fn_ret)
        new_args = [self._rewrite_expr(a, env, fn_ret)[0] for a in expr.args]
        rty = cty.return_type if isinstance(cty, FnTy) else UNKNOWN_TY
        return (
            CallExpr(
                callee=nc,
                args=tuple(new_args),
                span=expr.span,
                turbofish_args=expr.turbofish_args,
            ),
            rty,
        )

    def _infer_ctor_call_ret(
        self,
        callee: PathExpr,
        arg_tys: Sequence[Type],
        turbofish: Tuple[Union[TypeExpr, int], ...],
        expected: Optional[Type],
    ) -> Type:
        if callee.qualifier == "Option" and callee.member == "Some":
            if len(turbofish) == 1 and isinstance(turbofish[0], TypeExpr):
                return OptionTy(self._resolve_te(turbofish[0]))
            if isinstance(expected, OptionTy):
                return expected
            if arg_tys and arg_tys[0] != UNKNOWN_TY:
                return OptionTy(arg_tys[0])
            return UNKNOWN_TY
        if callee.qualifier == "Result" and callee.member in ("Ok", "Err"):
            if (
                len(turbofish) == 2
                and isinstance(turbofish[0], TypeExpr)
                and isinstance(turbofish[1], TypeExpr)
            ):
                return ResultTy(
                    self._resolve_te(turbofish[0]), self._resolve_te(turbofish[1])
                )
            if isinstance(expected, ResultTy):
                return expected
            return UNKNOWN_TY
        if callee.qualifier in self.enums:
            return EnumTy(callee.qualifier)
        return UNKNOWN_TY

    def _infer_ident_call_ret(
        self,
        name: str,
        arg_tys: Sequence[Type],
        turbofish: Tuple[Union[TypeExpr, int], ...],
        env: List[Dict[str, Type]],
        expected: Optional[Type],
    ) -> Type:
        lty = self._lookup_env(env, name)
        if isinstance(lty, FnTy):
            return lty.return_type
        if name in self.fn_ret_types:
            return self.fn_ret_types[name]
        if name in self.structs:
            return StructTy(name)
        if name == "Some":
            if len(turbofish) == 1 and isinstance(turbofish[0], TypeExpr):
                return OptionTy(self._resolve_te(turbofish[0]))
            if isinstance(expected, OptionTy):
                return expected
            if arg_tys and arg_tys[0] != UNKNOWN_TY:
                return OptionTy(arg_tys[0])
            return UNKNOWN_TY
        if name in ("Ok", "Err"):
            if (
                len(turbofish) == 2
                and isinstance(turbofish[0], TypeExpr)
                and isinstance(turbofish[1], TypeExpr)
            ):
                return ResultTy(
                    self._resolve_te(turbofish[0]), self._resolve_te(turbofish[1])
                )
            if isinstance(expected, ResultTy):
                return expected
            return UNKNOWN_TY
        if name == "slice" and arg_tys and isinstance(arg_tys[0], (FixedArrayTy, VarArrayTy, SliceTy)):
            return SliceTy(arg_tys[0].elem, is_mut=False)
        if name == "mut_slice" and arg_tys and isinstance(arg_tys[0], (FixedArrayTy, VarArrayTy, SliceTy)):
            return SliceTy(arg_tys[0].elem, is_mut=True)
        if name in ("recv", "try_recv") and arg_tys and isinstance(arg_tys[0], ChanTy):
            return OptionTy(arg_tys[0].elem)
        if name in ("len", "cap"):
            return I64_TY
        if name == "pop" and arg_tys and isinstance(arg_tys[0], VarArrayTy):
            return arg_tys[0].elem
        if name in ("read_u16_le", "read_u16_be"):
            return U16_TY
        if name in ("read_u32_le", "read_u32_be"):
            return U32_TY
        if name in ("read_u64_le", "read_u64_be"):
            return U64_TY
        for ename, vmap in self.enum_variants.items():
            if name in vmap:
                return EnumTy(ename)
        return UNKNOWN_TY

    def _turbofish_param_expectations(
        self,
        fdef: FnDef,
        gparams: Tuple[GenericParam, ...],
        self_target: Optional[str],
        turbofish_args: Tuple[Union[TypeExpr, int], ...],
    ) -> Tuple[Optional[Type], ...]:
        if len(turbofish_args) != len(gparams):
            return ()
        type_subst: Dict[str, TypeExpr] = {}
        const_subst: Dict[str, int] = {}
        for gp, targ in zip(gparams, turbofish_args):
            if gp.is_const:
                if isinstance(targ, NamedType) and targ.name in self.const_ints:
                    self._check_const_visibility(targ.name, targ.span)
                    targ = self.const_ints[targ.name]
                if not isinstance(targ, int) or targ <= 0:
                    return ()
                const_subst[gp.name] = targ
            else:
                if not isinstance(targ, TypeExpr):
                    return ()
                type_subst[gp.name] = targ
        out: List[Optional[Type]] = []
        for p in fdef.params:
            sub_te = _subst_type_expr(p.type_expr, type_subst, const_subst, self_target)
            ty = self._resolve_te(sub_te, allow_ref=True)
            out.append(None if ty == UNKNOWN_TY else ty)
        return tuple(out)

    def _unify_type_expr(
        self,
        param_te: TypeExpr,
        arg_ty: Type,
        type_param_names: Set[str],
        const_param_names: Set[str],
        type_map: Dict[str, Type],
        const_map: Dict[str, int],
        span: SourceSpan,
        *,
        only_unbound: bool = False,
        const_only: bool = False,
    ) -> None:
        if arg_ty == UNKNOWN_TY:
            return
        if isinstance(param_te, NamedType) and not param_te.type_args and param_te.name in type_param_names:
            if const_only:
                return
            pname = param_te.name
            if pname in type_map:
                if not only_unbound and type_map[pname] != arg_ty:
                    raise ZcError.single(
                        code="E2001",
                        message=f"conflicting inferred types for generic parameter `{pname}`: `{type_map[pname].pretty()}` vs `{arg_ty.pretty()}`",
                        span=span,
                    )
            else:
                type_map[pname] = arg_ty
            return
        # Unify generic struct pattern `Pipe[T]` / `Pipe<T>` against instantiated `Pipe__S_UdpSink`
        if isinstance(arg_ty, StructTy) and arg_ty.name in self._struct_spec_origins:
            orig_s, orig_args = self._struct_spec_origins[arg_ty.name]
            pat_args: Optional[Tuple[Union[TypeExpr, int], ...]] = None
            if isinstance(param_te, NamedType) and param_te.name == orig_s and param_te.type_args:
                pat_args = param_te.type_args
            elif (
                isinstance(param_te, FixedArrayType)
                and isinstance(param_te.elem, NamedType)
                and not param_te.elem.type_args
                and param_te.elem.name == orig_s
            ):
                if isinstance(param_te.size, str):
                    pat_args = (NamedType(name=param_te.size, span=param_te.span),)
                else:
                    pat_args = (param_te.size,)
            if pat_args is not None and len(pat_args) == len(orig_args):
                for pa, oa in zip(pat_args, orig_args):
                    if isinstance(pa, TypeExpr) and isinstance(oa, Type):
                        self._unify_type_expr(
                            pa,
                            oa,
                            type_param_names,
                            const_param_names,
                            type_map,
                            const_map,
                            span,
                            only_unbound=only_unbound,
                            const_only=const_only,
                        )
                    elif isinstance(pa, NamedType) and pa.name in const_param_names and isinstance(oa, int):
                        cname = pa.name
                        if cname in const_map:
                            if not only_unbound and const_map[cname] != oa:
                                raise ZcError.single(
                                    code="E2001",
                                    message=f"conflicting inferred const generic `{cname}`: `{const_map[cname]}` vs `{oa}`",
                                    span=span,
                                )
                        else:
                            const_map[cname] = oa
                return
        if isinstance(param_te, FixedArrayType) and isinstance(arg_ty, FixedArrayTy):
            if isinstance(param_te.size, str) and param_te.size in const_param_names:
                cname = param_te.size
                if cname in const_map:
                    if not only_unbound and const_map[cname] != arg_ty.size:
                        raise ZcError.single(
                            code="E2001",
                            message=f"conflicting inferred const generic `{cname}`: `{const_map[cname]}` vs `{arg_ty.size}`",
                            span=span,
                        )
                else:
                    const_map[cname] = arg_ty.size
            self._unify_type_expr(
                param_te.elem,
                arg_ty.elem,
                type_param_names,
                const_param_names,
                type_map,
                const_map,
                span,
                only_unbound=only_unbound,
                const_only=const_only,
            )
            return
        if isinstance(param_te, VarArrayType) and isinstance(arg_ty, VarArrayTy):
            self._unify_type_expr(
                param_te.elem,
                arg_ty.elem,
                type_param_names,
                const_param_names,
                type_map,
                const_map,
                span,
                only_unbound=only_unbound,
                const_only=const_only,
            )
            return
        if isinstance(param_te, SliceType) and isinstance(
            arg_ty, (SliceTy, FixedArrayTy, VarArrayTy)
        ):
            self._unify_type_expr(
                param_te.elem,
                arg_ty.elem,
                type_param_names,
                const_param_names,
                type_map,
                const_map,
                span,
                only_unbound=only_unbound,
                const_only=const_only,
            )
            return
        if isinstance(param_te, OptionType) and isinstance(arg_ty, OptionTy):
            self._unify_type_expr(
                param_te.elem,
                arg_ty.elem,
                type_param_names,
                const_param_names,
                type_map,
                const_map,
                span,
                only_unbound=only_unbound,
                const_only=const_only,
            )
            return
        if isinstance(param_te, ResultType) and isinstance(arg_ty, ResultTy):
            self._unify_type_expr(
                param_te.ok_type,
                arg_ty.ok,
                type_param_names,
                const_param_names,
                type_map,
                const_map,
                span,
                only_unbound=only_unbound,
                const_only=const_only,
            )
            self._unify_type_expr(
                param_te.err_type,
                arg_ty.err,
                type_param_names,
                const_param_names,
                type_map,
                const_map,
                span,
                only_unbound=only_unbound,
                const_only=const_only,
            )
            return
        if isinstance(param_te, ChanType) and isinstance(arg_ty, ChanTy):
            self._unify_type_expr(
                param_te.elem,
                arg_ty.elem,
                type_param_names,
                const_param_names,
                type_map,
                const_map,
                span,
                only_unbound=only_unbound,
                const_only=const_only,
            )
            return
        if isinstance(param_te, RefType):
            self._unify_type_expr(
                param_te.elem,
                arg_ty,
                type_param_names,
                const_param_names,
                type_map,
                const_map,
                span,
                only_unbound=only_unbound,
                const_only=const_only,
            )
            return
        if isinstance(param_te, PtrType) and isinstance(arg_ty, PtrTy):
            self._unify_type_expr(
                param_te.elem,
                arg_ty.elem,
                type_param_names,
                const_param_names,
                type_map,
                const_map,
                span,
                only_unbound=only_unbound,
                const_only=const_only,
            )
            return
        if isinstance(param_te, TupleType) and isinstance(arg_ty, TupleTy):
            if len(param_te.elems) == len(arg_ty.elems):
                for pe, ae in zip(param_te.elems, arg_ty.elems):
                    self._unify_type_expr(
                        pe,
                        ae,
                        type_param_names,
                        const_param_names,
                        type_map,
                        const_map,
                        span,
                        only_unbound=only_unbound,
                        const_only=const_only,
                    )
            return
        if isinstance(param_te, FnType) and isinstance(arg_ty, FnTy):
            if len(param_te.params) == len(arg_ty.params):
                for pp, ap in zip(param_te.params, arg_ty.params):
                    self._unify_type_expr(
                        pp,
                        ap,
                        type_param_names,
                        const_param_names,
                        type_map,
                        const_map,
                        span,
                        only_unbound=only_unbound,
                        const_only=const_only,
                    )
            if param_te.return_type is not None:
                self._unify_type_expr(
                    param_te.return_type,
                    arg_ty.return_type,
                    type_param_names,
                    const_param_names,
                    type_map,
                    const_map,
                    span,
                    only_unbound=only_unbound,
                    const_only=const_only,
                )

    def _bind_generic_impl_args(
        self,
        gentry: _GenericImplMethodEntry,
        orig_args: Tuple[Union[Type, int], ...],
        span: SourceSpan,
    ) -> Tuple[Dict[str, Type], Dict[str, int]]:
        impl_tp_names = {gp.name for gp in gentry.impl_gparams if not gp.is_const}
        impl_cp_names = {gp.name for gp in gentry.impl_gparams if gp.is_const}
        impl_tmap: Dict[str, Type] = {}
        impl_cmap: Dict[str, int] = {}
        for pa, oa in zip(gentry.target_type_args, orig_args):
            if isinstance(pa, TypeExpr) and isinstance(oa, Type):
                self._unify_type_expr(
                    pa, oa, impl_tp_names, impl_cp_names, impl_tmap, impl_cmap, span
                )
            elif (
                isinstance(pa, NamedType)
                and not pa.type_args
                and pa.name in impl_cp_names
                and isinstance(oa, int)
            ):
                if pa.name in impl_cmap and impl_cmap[pa.name] != oa:
                    raise ZcError.single(
                        code="E2001",
                        message=f"conflicting const generic `{pa.name}` for `impl {gentry.struct_name}`: `{impl_cmap[pa.name]}` vs `{oa}`",
                        span=span,
                    )
                impl_cmap[pa.name] = oa
            elif isinstance(pa, int) and isinstance(oa, int) and pa != oa:
                raise ZcError.single(
                    code="E2001",
                    message=f"const generic argument mismatch on `impl {gentry.struct_name}`: expected `{pa}`, found `{oa}`",
                    span=span,
                )
        return impl_tmap, impl_cmap

    def _rewrite_generic_impl_call(
        self,
        *,
        gentry: _GenericImplMethodEntry,
        spec_struct: Optional[str],
        orig_args: Optional[Tuple[Union[Type, int], ...]],
        recv_arg: Optional[Tuple[Expr, Type]],
        raw_args: Tuple[Expr, ...],
        method_turbofish: Tuple[Union[TypeExpr, int], ...],
        callee_span: SourceSpan,
        call_span: SourceSpan,
        env: List[Dict[str, Type]],
        fn_ret: Type,
        expected: Optional[Type] = None,
    ) -> Tuple[Expr, Type]:
        impl_tmap: Dict[str, Type] = {}
        impl_cmap: Dict[str, int] = {}
        if orig_args is not None:
            impl_tmap, impl_cmap = self._bind_generic_impl_args(gentry, orig_args, call_span)
        elif isinstance(expected, StructTy) and expected.name in self._struct_spec_origins:
            exp_orig_s, exp_orig_args = self._struct_spec_origins[expected.name]
            if exp_orig_s == gentry.struct_name:
                impl_tmap, impl_cmap = self._bind_generic_impl_args(gentry, exp_orig_args, call_span)
                spec_struct = expected.name

        # Compute parameter type expectations from already-bound impl args (+ method turbofish if provided)
        exp_params: List[Optional[Type]] = []
        if impl_tmap or impl_cmap:
            type_subst_e: Dict[str, TypeExpr] = {
                k: _type_to_ast(v, call_span) for k, v in impl_tmap.items()
            }
            const_subst_e: Dict[str, int] = dict(impl_cmap)
            if method_turbofish and len(method_turbofish) == len(gentry.method_gparams):
                for gp, targ in zip(gentry.method_gparams, method_turbofish):
                    if gp.is_const:
                        if isinstance(targ, NamedType) and targ.name in self.const_ints:
                            self._check_const_visibility(targ.name, targ.span)
                            targ = self.const_ints[targ.name]
                        if isinstance(targ, int) and targ > 0:
                            const_subst_e[gp.name] = targ
                    elif isinstance(targ, TypeExpr):
                        type_subst_e[gp.name] = targ
            param_slice = gentry.fdef.params[1:] if recv_arg is not None else gentry.fdef.params
            for p in param_slice:
                sub_te = _subst_type_expr(p.type_expr, type_subst_e, const_subst_e, spec_struct)
                try:
                    sub_te = self._normalize_struct_type_expr(self._subst_global_const_te(sub_te))
                except ZcError:
                    pass
                ty = self._resolve_te(sub_te, allow_ref=True)
                exp_params.append(None if ty == UNKNOWN_TY else ty)

        new_args: List[Expr] = []
        arg_tys: List[Type] = []
        for idx, a in enumerate(raw_args):
            exp_a = exp_params[idx] if idx < len(exp_params) else None
            na, at = self._rewrite_expr(a, env, fn_ret, expected=exp_a)
            new_args.append(na)
            arg_tys.append(at)

        full_args = ((recv_arg[0], *new_args) if recv_arg is not None else tuple(new_args))
        full_tys = ((recv_arg[1], *arg_tys) if recv_arg is not None else tuple(arg_tys))

        # If `spec_struct` wasn't known yet (e.g. `Box.new(10)`), infer `impl_gparams` and instantiate struct
        if spec_struct is None:
            impl_tp_names = {gp.name for gp in gentry.impl_gparams if not gp.is_const}
            impl_cp_names = {gp.name for gp in gentry.impl_gparams if gp.is_const}
            for p, a_expr, a_ty in zip(gentry.fdef.params, full_args, full_tys):
                if _is_unsuffixed_int_lit(a_expr) or _is_unsuffixed_float_lit(a_expr):
                    continue
                self._unify_type_expr(
                    p.type_expr, a_ty, impl_tp_names, impl_cp_names, impl_tmap, impl_cmap, a_expr.span
                )
            for p, a_expr, a_ty in zip(gentry.fdef.params, full_args, full_tys):
                if _is_unsuffixed_int_lit(a_expr) or _is_unsuffixed_float_lit(a_expr):
                    if isinstance(p.type_expr, NamedType) and p.type_expr.name in impl_tp_names:
                        if p.type_expr.name not in impl_tmap:
                            impl_tmap[p.type_expr.name] = (
                                I64_TY if _is_unsuffixed_int_lit(a_expr) else F64_TY
                            )
                elif _is_unsuffixed_literal_expr(a_expr):
                    self._unify_type_expr(
                        p.type_expr, a_ty, impl_tp_names, impl_cp_names, impl_tmap, impl_cmap, a_expr.span, only_unbound=True
                    )
            for gp in gentry.impl_gparams:
                if gp.is_const and gp.name not in impl_cmap:
                    raise ZcError.single(
                        code="E2001",
                        message=f"cannot infer const generic parameter `{gp.name}` for `{gentry.struct_name}.{gentry.method_name}`; specify `{gentry.struct_name}[...].{gentry.method_name}(...)`",
                        span=call_span,
                    )
                if not gp.is_const and gp.name not in impl_tmap:
                    raise ZcError.single(
                        code="E2001",
                        message=f"cannot infer type parameter `{gp.name}` for `{gentry.struct_name}.{gentry.method_name}`; specify `{gentry.struct_name}[...].{gentry.method_name}(...)`",
                        span=call_span,
                    )
            type_subst_s = {k: _type_to_ast(v, call_span) for k, v in impl_tmap.items()}
            struct_args: List[Union[TypeExpr, int]] = []
            for ta in gentry.target_type_args:
                if isinstance(ta, int):
                    struct_args.append(ta)
                elif isinstance(ta, NamedType) and not ta.type_args and ta.name in impl_cmap:
                    struct_args.append(impl_cmap[ta.name])
                else:
                    sub_ta = _subst_type_expr(ta, type_subst_s, impl_cmap, None)
                    struct_args.append(self._normalize_struct_type_expr(self._subst_global_const_te(sub_ta)))
            spec_struct = self._instantiate_generic_struct(gentry.struct_name, struct_args, call_span)

        all_gparams = gentry.impl_gparams + gentry.method_gparams
        spec_name = self._instantiate_generic(
            template_id=f"gimpl:{gentry.struct_name}::{gentry.method_name}",
            display_name=f"{gentry.struct_name}::{gentry.method_name}",
            fdef=gentry.fdef,
            gparams=all_gparams,
            self_target=spec_struct,
            turbofish_args=method_turbofish,
            turbofish_gparams=gentry.method_gparams,
            prebound_type_map=impl_tmap,
            prebound_const_map=impl_cmap,
            arg_exprs=full_args,
            arg_tys=full_tys,
            call_span=call_span,
            expected=expected,
        )
        return (
            CallExpr(
                callee=IdentExpr(name=spec_name, span=callee_span),
                args=full_args,
                span=call_span,
            ),
            self.fn_ret_types.get(spec_name, UNKNOWN_TY),
        )

    def _instantiate_generic(
        self,
        *,
        template_id: str,
        display_name: str,
        fdef: FnDef,
        gparams: Tuple[GenericParam, ...],
        self_target: Optional[str],
        turbofish_args: Tuple[Union[TypeExpr, int], ...],
        arg_exprs: Tuple[Expr, ...],
        arg_tys: Tuple[Type, ...],
        call_span: SourceSpan,
        expected: Optional[Type] = None,
        turbofish_gparams: Optional[Tuple[GenericParam, ...]] = None,
        prebound_type_map: Optional[Dict[str, Type]] = None,
        prebound_const_map: Optional[Dict[str, int]] = None,
    ) -> str:
        type_param_names = {gp.name for gp in gparams if not gp.is_const}
        const_param_names = {gp.name for gp in gparams if gp.is_const}
        type_map: Dict[str, Type] = dict(prebound_type_map) if prebound_type_map else {}
        const_map: Dict[str, int] = dict(prebound_const_map) if prebound_const_map else {}

        # 1. Bind explicit turbofish arguments if supplied
        tf_targets = gparams if turbofish_gparams is None else turbofish_gparams
        if turbofish_args:
            if len(turbofish_args) != len(tf_targets):
                raise ZcError.single(
                    code="E2001",
                    message=f"generic `{display_name}` expects {len(tf_targets)} generic argument(s), found {len(turbofish_args)}",
                    span=call_span,
                )
            for gp, targ in zip(tf_targets, turbofish_args):
                if gp.is_const:
                    if isinstance(targ, NamedType) and targ.name in self.const_ints:
                        self._check_const_visibility(targ.name, targ.span)
                        targ = self.const_ints[targ.name]
                    if not isinstance(targ, int) or targ <= 0:
                        raise ZcError.single(
                            code="E2001",
                            message=f"const generic parameter `{gp.name}` expects a positive integer literal",
                            span=call_span,
                        )
                    const_map[gp.name] = targ
                else:
                    if not isinstance(targ, TypeExpr):
                        raise ZcError.single(
                            code="E2001",
                            message=f"type generic parameter `{gp.name}` expects a type, not an integer",
                            span=call_span,
                        )
                    resolved = resolve_type_expr(
                        self._normalize_struct_type_expr(self._subst_global_const_te(targ)),
                        self.enums,
                        self.structs,
                        opaques=self.opaques,
                        flags=self.flags,
                        allow_void=False,
                    )
                    type_map[gp.name] = resolved

        # 2. Unify remaining generic params from argument types
        if len(arg_exprs) != len(fdef.params):
            raise ZcError.single(
                code="E2001",
                message=f"function `{display_name}` expects {len(fdef.params)} argument(s), found {len(arg_exprs)}",
                span=call_span,
            )
        # Pass 2a: unify concretely typed args first (for unsuffixed literal arrays, unify const size only)
        for p, a_expr, a_ty in zip(fdef.params, arg_exprs, arg_tys):
            if _is_unsuffixed_int_lit(a_expr) or _is_unsuffixed_float_lit(a_expr):
                continue
            if _is_unsuffixed_literal_expr(a_expr):
                self._unify_type_expr(
                    p.type_expr,
                    a_ty,
                    type_param_names,
                    const_param_names,
                    type_map,
                    const_map,
                    a_expr.span,
                    const_only=True,
                )
                continue
            self._unify_type_expr(
                p.type_expr,
                a_ty,
                type_param_names,
                const_param_names,
                type_map,
                const_map,
                a_expr.span,
            )
        # Pass 2a.5: fill any still-unbound generic params from expected return type
        if expected is not None and expected != UNKNOWN_TY and fdef.return_type is not None:
            self._unify_type_expr(
                fdef.return_type,
                expected,
                type_param_names,
                const_param_names,
                type_map,
                const_map,
                call_span,
                only_unbound=True,
            )
        # Pass 2b: fallback to unsuffixed literals & literal containers if still unbound
        for p, a_expr, a_ty in zip(fdef.params, arg_exprs, arg_tys):
            if not _is_unsuffixed_literal_expr(a_expr):
                continue
            if _is_unsuffixed_int_lit(a_expr) or _is_unsuffixed_float_lit(a_expr):
                if isinstance(p.type_expr, NamedType) and p.type_expr.name in type_param_names:
                    if p.type_expr.name not in type_map:
                        type_map[p.type_expr.name] = (
                            I64_TY if _is_unsuffixed_int_lit(a_expr) else F64_TY
                        )
            else:
                self._unify_type_expr(
                    p.type_expr,
                    a_ty,
                    type_param_names,
                    const_param_names,
                    type_map,
                    const_map,
                    a_expr.span,
                    only_unbound=True,
                )

        # 3. Verify all generic params resolved
        for gp in gparams:
            if gp.is_const and gp.name not in const_map:
                raise ZcError.single(
                    code="E2001",
                    message=f"cannot infer const generic parameter `{gp.name}` for `{display_name}`; specify it explicitly with `{display_name}::<...>(...)`",
                    span=call_span,
                )
            if not gp.is_const and gp.name not in type_map:
                raise ZcError.single(
                    code="E2001",
                    message=f"cannot infer type parameter `{gp.name}` for `{display_name}`; specify it explicitly with `{display_name}::<...>(...)`",
                    span=call_span,
                )

        # 3.5 Verify all `T: ContractName` bounds statically at monomorphization time (E2011)
        self._verify_contract_bounds(gparams, type_map, display_name, call_span)

        bindings_key = tuple(
            (gp.name, const_map[gp.name] if gp.is_const else type_map[gp.name])
            for gp in gparams
        )
        cache_key = (template_id, bindings_key)
        if cache_key in self._inst_cache:
            return self._inst_cache[cache_key]

        if self._inst_depth >= MAX_MONO_DEPTH:
            raise ZcError.single(
                code="E2008",
                message=f"monomorphization recursion limit ({MAX_MONO_DEPTH}) exceeded while instantiating `{display_name}` (possible infinite polymorphic recursion)",
                span=call_span,
                hint="ensure generic recursion terminates on a finite set of concrete type/const specializations",
            )
        for gp_name, bound_ty in type_map.items():
            if _type_node_count(bound_ty) > MAX_MONO_TYPE_NODES:
                raise ZcError.single(
                    code="E2008",
                    message=f"monomorphization type complexity limit ({MAX_MONO_TYPE_NODES} nodes) exceeded for `{gp_name}` while instantiating `{display_name}` (possible infinite polymorphic recursion)",
                    span=call_span,
                    hint="ensure generic recursion does not grow type structure unboundedly",
                )
        tpl_cnt = self._inst_counts.get(template_id, 0)
        if tpl_cnt >= MAX_MONO_INSTANCES_PER_TEMPLATE:
            raise ZcError.single(
                code="E2008",
                message=f"monomorphization specialization limit ({MAX_MONO_INSTANCES_PER_TEMPLATE}) exceeded for `{display_name}`",
                span=call_span,
            )
        self._inst_counts[template_id] = tpl_cnt + 1

        suf_parts = [
            str(const_map[gp.name]) if gp.is_const else _mangle_type_key(type_map[gp.name])
            for gp in gparams
        ]
        base_stem = (
            f"{self_target}__{fdef.name}" if self_target is not None else fdef.name
        )
        spec_name = self._alloc_unique_name(f"{base_stem}__{'_'.join(suf_parts)}")
        self._inst_cache[cache_key] = spec_name

        type_subst_ast: Dict[str, TypeExpr] = {
            k: _type_to_ast(v, fdef.span) for k, v in type_map.items()
        }
        inst_fdef = _subst_fndef(
            fdef,
            spec_name,
            type_subst_ast,
            const_map,
            self_target=self_target,
        )
        if self.generic_structs:
            inst_fdef = FnDef(
                attrs=inst_fdef.attrs,
                name=inst_fdef.name,
                params=tuple(
                    Param(
                        mult=p.mult,
                        is_mut=p.is_mut,
                        name=p.name,
                        type_expr=self._normalize_struct_type_expr(p.type_expr),
                        span=p.span,
                        is_self=p.is_self,
                        by_ref=p.by_ref,
                        is_const_type=p.is_const_type,
                    )
                    for p in inst_fdef.params
                ),
                return_type=(
                    self._normalize_struct_type_expr(inst_fdef.return_type)
                    if inst_fdef.return_type is not None
                    else None
                ),
                body=inst_fdef.body,
                span=inst_fdef.span,
                is_pub=inst_fdef.is_pub,
                extern_abi=inst_fdef.extern_abi,
                generic_params=(),
                impl_target=inst_fdef.impl_target,
                is_comptime=inst_fdef.is_comptime,
                requires=inst_fdef.requires,
                ensures=inst_fdef.ensures,
            )
        # Pre-register signature before rewriting body so self-recursion works
        self._register_concrete_sig(inst_fdef)

        self._inst_depth += 1
        try:
            rewritten = self._rewrite_fndef(inst_fdef)
        finally:
            self._inst_depth -= 1

        self.concrete_fns[spec_name] = rewritten
        self._emitted_specs.append(rewritten)
        return spec_name


def monomorphize_program(prog: Program) -> Program:
    """Lower all `impl` blocks and monomorphize all generic functions/methods."""
    return _Monomorphizer(prog).run()


__all__ = ["MAX_MONO_DEPTH", "monomorphize_program"]
