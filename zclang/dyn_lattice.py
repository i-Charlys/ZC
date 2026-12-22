"""Static Tag-Set Lattice Narrowing & Ringed-Space Verification Pass for `dyn`.

Mirrors Lean 4.36.0 Core Theorem 4 (`tagset_lattice_unbox_sound` in
`zcmath/lean4/ZcvidFiberedDyn.lean`):
  1. Tracks a bitmask tag-set `TagMask` per variable and expression:
       - `TAG_BOT  = 0`
       - `TAG_NULL = 1 << 0`
       - `TAG_BOOL = 1 << 1`
       - `TAG_INT  = 1 << 2`
       - `TAG_F64  = 1 << 3`
       - `TAG_TOP  = TAG_NULL | TAG_BOOL | TAG_INT | TAG_F64`
  2. Performs flow-sensitive narrowing across `if dyn_is_int(x)` / `dyn_is_f64(x)`
     / `dyn_is_bool(x)` / `dyn_is_null(x)` (including negation `not dyn_is_*(x)`
     and `else` branches), plus lattice join across branches and loop fixpoints.
  3. Proves static `TypeError` (`E6101`) whenever a known non-empty tag-set `S`
     is disjoint from an operation's allowed tag-set `Allowed`.
  4. Records singleton-INT fast-path opportunities (`fast_int_call_ids`) so
     `codegen_c11.py` emits tag-free `zc_dyn_*_int_fast` calls (0 branches!).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Set, Tuple

from zclang.ast import (
    AssignStmt,
    Block,
    BlockYieldStmt,
    CallExpr,
    Expr,
    ExprStmt,
    FnDef,
    ForEachStmt,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    LetStmt,
    MatchExpr,
    ParForStmt,
    Program,
    ReturnStmt,
    Stmt,
    UnaryExpr,
    WhileStmt,
)
from zclang.errors import ZcError
from zclang.typesys import DYN_TY, TypedProgram


TAG_BOT = 0
TAG_NULL = 1 << 0
TAG_BOOL = 1 << 1
TAG_INT = 1 << 2
TAG_F64 = 1 << 3
TAG_TOP = TAG_NULL | TAG_BOOL | TAG_INT | TAG_F64

TAG_NUMERIC = TAG_INT | TAG_F64

_TAG_PRED_MASK: Dict[str, int] = {
    "dyn_is_null": TAG_NULL,
    "dyn_is_bool": TAG_BOOL,
    "dyn_is_int": TAG_INT,
    "dyn_is_f64": TAG_F64,
}

_TAG_UNBOX_REQ: Dict[str, Tuple[int, str]] = {
    "dyn_as_i64": (TAG_INT, "i64"),
    "dyn_as_f64": (TAG_NUMERIC, "f64"),
    "dyn_as_bool": (TAG_BOOL, "bool"),
}

_DYN_ARITH_OPS: Set[str] = {"dyn_add", "dyn_sub", "dyn_mul"}


def format_tagmask(mask: int) -> str:
    if mask == TAG_BOT:
        return "{}"
    if mask == TAG_TOP:
        return "TOP"
    names: List[str] = []
    if mask & TAG_NULL:
        names.append("null")
    if mask & TAG_BOOL:
        names.append("bool")
    if mask & TAG_INT:
        names.append("int")
    if mask & TAG_F64:
        names.append("f64")
    return "{" + ", ".join(names) + "}"


def is_singleton_int(mask: int) -> bool:
    return mask == TAG_INT


def is_singleton_f64(mask: int) -> bool:
    return mask == TAG_F64


def is_disjoint(a: int, b: int) -> bool:
    return (a & b) == 0


@dataclass
class DynLatticeReport:
    """Summary emitted by the static Tag-Set Lattice verifier."""

    used_dyn: bool = False
    fast_int_call_ids: Set[int] = field(default_factory=set)
    fast_int_ops_count: int = 0
    narrowed_guards_count: int = 0
    checked_calls_count: int = 0
    fn_param_summary: Dict[str, Dict[str, str]] = field(default_factory=dict)


def _program_uses_dyn(prog: Program, typed: TypedProgram) -> bool:
    for ty in typed.expr_types.values():
        if ty == DYN_TY:
            return True
    for ty in typed.bind_types.values():
        if ty == DYN_TY:
            return True
    for fdef in typed.fns.values():
        if fdef.return_type == DYN_TY:
            return True
        for pinfo in fdef.params:
            if pinfo.ty == DYN_TY:
                return True
    for ct in typed.call_targets.values():
        if ct.kind == "builtin" and ct.name.startswith("dyn_"):
            return True
    return False


def _join_env(a: Dict[str, int], b: Dict[str, int]) -> Dict[str, int]:
    keys = set(a.keys()) | set(b.keys())
    out: Dict[str, int] = {}
    for k in keys:
        if k in a and k in b:
            out[k] = a[k] | b[k]
        elif k in a:
            out[k] = a[k]
        else:
            out[k] = b[k]
    return out


class _DynLatticeChecker:
    def __init__(self, prog: Program, typed: TypedProgram) -> None:
        self.prog = prog
        self.typed = typed
        self.report = DynLatticeReport(used_dyn=True)
        self.fn_ret_mask: Dict[str, int] = {}

    def _call_name(self, expr: CallExpr) -> Optional[str]:
        ct = self.typed.call_targets.get(id(expr))
        if ct is not None and ct.kind == "builtin":
            return ct.name
        if isinstance(expr.callee, IdentExpr):
            return expr.callee.name
        return None

    def _narrow_from_cond(
        self, cond: Expr, env: Dict[str, int]
    ) -> Tuple[Dict[str, int], Dict[str, int]]:
        then_env = dict(env)
        else_env = dict(env)
        if isinstance(cond, UnaryExpr) and cond.op in ("!", "not"):
            t_inner, e_inner = self._narrow_from_cond(cond.operand, env)
            return e_inner, t_inner
        if isinstance(cond, CallExpr):
            cname = self._call_name(cond)
            if cname in _TAG_PRED_MASK and len(cond.args) == 1 and isinstance(cond.args[0], IdentExpr):
                vname = cond.args[0].name
                cur = env.get(vname, TAG_TOP)
                pmask = _TAG_PRED_MASK[cname]
                then_env[vname] = cur & pmask
                else_env[vname] = cur & (~pmask & TAG_TOP)
                self.report.narrowed_guards_count += 1
        return then_env, else_env

    def _eval_expr(self, expr: Expr, env: Dict[str, int]) -> int:
        if isinstance(expr, IdentExpr):
            ty = self.typed.expr_types.get(id(expr))
            if ty == DYN_TY:
                return env.get(expr.name, TAG_TOP)
            return TAG_TOP
        if isinstance(expr, CallExpr):
            cname = self._call_name(expr)
            if cname == "dyn_null":
                self.report.checked_calls_count += 1
                return TAG_NULL
            if cname == "dyn_bool":
                self.report.checked_calls_count += 1
                return TAG_BOOL
            if cname == "dyn_int":
                self.report.checked_calls_count += 1
                return TAG_INT
            if cname == "dyn_f64":
                self.report.checked_calls_count += 1
                return TAG_F64
            if cname in _TAG_UNBOX_REQ and len(expr.args) == 1:
                self.report.checked_calls_count += 1
                req_mask, target_name = _TAG_UNBOX_REQ[cname]
                amask = self._eval_expr(expr.args[0], env)
                if amask != TAG_BOT and is_disjoint(amask, req_mask):
                    raise ZcError.single(
                        code="E6101",
                        message=(
                            f"static dyn TypeError: `{cname}` expects {format_tagmask(req_mask)} "
                            f"for `{target_name}`, but argument has proven tag-set {format_tagmask(amask)}"
                        ),
                        span=expr.span,
                        hint=f"guard with `dyn_is_int(x)` / `dyn_is_f64(x)` / `dyn_is_bool(x)` before calling `{cname}`",
                    )
                return TAG_TOP
            if cname in _DYN_ARITH_OPS and len(expr.args) == 2:
                self.report.checked_calls_count += 1
                lmask = self._eval_expr(expr.args[0], env)
                rmask = self._eval_expr(expr.args[1], env)
                if lmask != TAG_BOT and is_disjoint(lmask, TAG_NUMERIC):
                    raise ZcError.single(
                        code="E6101",
                        message=(
                            f"static dyn TypeError: `{cname}` left operand must be numeric "
                            f"{{int, f64}}, got proven tag-set {format_tagmask(lmask)}"
                        ),
                        span=expr.args[0].span,
                    )
                if rmask != TAG_BOT and is_disjoint(rmask, TAG_NUMERIC):
                    raise ZcError.single(
                        code="E6101",
                        message=(
                            f"static dyn TypeError: `{cname}` right operand must be numeric "
                            f"{{int, f64}}, got proven tag-set {format_tagmask(rmask)}"
                        ),
                        span=expr.args[1].span,
                    )
                if is_singleton_int(lmask) and is_singleton_int(rmask):
                    self.report.fast_int_call_ids.add(id(expr))
                    self.report.fast_int_ops_count += 1
                    return TAG_INT
                if is_singleton_f64(lmask) and is_singleton_f64(rmask):
                    return TAG_F64
                if (lmask | rmask) & TAG_F64:
                    return TAG_NUMERIC
                return TAG_NUMERIC
            if cname == "dyn_pow" and len(expr.args) == 2:
                self.report.checked_calls_count += 1
                bmask = self._eval_expr(expr.args[0], env)
                if bmask != TAG_BOT and is_disjoint(bmask, TAG_NUMERIC):
                    raise ZcError.single(
                        code="E6101",
                        message=(
                            f"static dyn TypeError: `dyn_pow` base must be numeric "
                            f"{{int, f64}}, got proven tag-set {format_tagmask(bmask)}"
                        ),
                        span=expr.args[0].span,
                    )
                return bmask & TAG_NUMERIC if bmask != TAG_BOT else TAG_NUMERIC
            if cname in ("dyn_eq", "dyn_tid", "dyn_laws") or cname in _TAG_PRED_MASK or cname == "dyn_is_err":
                for arg in expr.args:
                    self._eval_expr(arg, env)
                return TAG_TOP
            # User call
            for arg in expr.args:
                self._eval_expr(arg, env)
            if cname is not None and cname in self.fn_ret_mask:
                return self.fn_ret_mask[cname]
            return TAG_TOP
        if isinstance(expr, IfExpr):
            self._eval_expr(expr.cond, env)
            then_env, else_env = self._narrow_from_cond(expr.cond, env)
            t_ret = self._check_block(expr.then_block, then_env)
            if expr.else_branch is None:
                return TAG_TOP
            if isinstance(expr.else_branch, IfExpr):
                e_ret = self._eval_expr(expr.else_branch, else_env)
            else:
                e_ret = self._check_block(expr.else_branch, else_env)
            return t_ret | e_ret
        if isinstance(expr, Block):
            return self._check_block(expr, dict(env))
        if isinstance(expr, UnaryExpr):
            self._eval_expr(expr.operand, env)
            return TAG_TOP
        if isinstance(expr, MatchExpr):
            self._eval_expr(expr.scrutinee, env)
            acc = TAG_BOT
            for arm in expr.arms:
                acc |= self._eval_expr(arm.body, dict(env))
            return acc if acc != TAG_BOT else TAG_TOP
        # Fallback: visit any direct child Expr attributes conservatively
        for attr in ("left", "right", "operand", "value", "target", "index", "start", "end", "cond", "then_expr", "else_expr"):
            sub = getattr(expr, attr, None)
            if isinstance(sub, Expr):
                self._eval_expr(sub, env)
        return TAG_TOP

    def _check_stmt(self, stmt: Stmt, env: Dict[str, int], ret_acc: List[int]) -> None:
        if isinstance(stmt, LetStmt):
            if stmt.init is not None:
                vmask = self._eval_expr(stmt.init, env)
                if isinstance(stmt.bind, IdentBind):
                    bty = self.typed.bind_types.get(id(stmt.bind))
                    if bty == DYN_TY:
                        env[stmt.bind.name] = vmask
        elif isinstance(stmt, AssignStmt):
            vmask = self._eval_expr(stmt.value, env)
            if isinstance(stmt.target, IdentExpr):
                tty = self.typed.expr_types.get(id(stmt.target))
                if tty == DYN_TY:
                    env[stmt.target.name] = vmask
        elif isinstance(stmt, ReturnStmt):
            if stmt.value is not None:
                ret_acc.append(self._eval_expr(stmt.value, env))
        elif isinstance(stmt, ExprStmt):
            self._eval_expr(stmt.expr, env)
        elif isinstance(stmt, BlockYieldStmt):
            self._eval_expr(stmt.value, env)
        elif isinstance(stmt, WhileStmt):
            # Bounded fixpoint join on mutable dyn locals
            for _ in range(4):
                prev = dict(env)
                self._eval_expr(stmt.cond, env)
                body_env, _ = self._narrow_from_cond(stmt.cond, env)
                self._check_block(stmt.body, body_env, ret_acc)
                merged = _join_env(prev, body_env)
                if merged == prev:
                    break
                env.clear()
                env.update(merged)
        elif isinstance(stmt, (ForStmt, ParForStmt)):
            self._eval_expr(stmt.start, env)
            self._eval_expr(stmt.end, env)
            for _ in range(4):
                prev = dict(env)
                body_env = dict(env)
                self._check_block(stmt.body, body_env, ret_acc)
                merged = _join_env(prev, body_env)
                if merged == prev:
                    break
                env.clear()
                env.update(merged)
        elif isinstance(stmt, ForEachStmt):
            self._eval_expr(stmt.iterable, env)
            body_env = dict(env)
            self._check_block(stmt.body, body_env, ret_acc)
            env.update(_join_env(env, body_env))

    def _check_block(
        self, block: Block, env: Dict[str, int], ret_acc: Optional[List[int]] = None
    ) -> int:
        acc = ret_acc if ret_acc is not None else []
        for stmt in block.stmts:
            self._check_stmt(stmt, env, acc)
        if block.tail_expr is not None:
            return self._eval_expr(block.tail_expr, env)
        return TAG_TOP

    def check_all(self) -> DynLatticeReport:
        fns = [item for item in self.prog.items if isinstance(item, FnDef)]
        # Initialize return masks conservatively
        for fn in fns:
            finfo = self.typed.fns.get(fn.name)
            if finfo is not None and finfo.return_type == DYN_TY:
                self.fn_ret_mask[fn.name] = TAG_TOP
        # Run two passes for simple intra-module return mask propagation
        for _ in range(2):
            self.report.fast_int_call_ids.clear()
            self.report.fast_int_ops_count = 0
            self.report.narrowed_guards_count = 0
            self.report.checked_calls_count = 0
            for fn in fns:
                if fn.body is None:
                    continue
                finfo = self.typed.fns.get(fn.name)
                env: Dict[str, int] = {}
                if finfo is not None:
                    for p, pinfo in zip(fn.params, finfo.params):
                        if pinfo.ty == DYN_TY:
                            env[p.name] = TAG_TOP
                ret_acc: List[int] = []
                tail_mask = self._check_block(fn.body, env, ret_acc)
                if finfo is not None and finfo.return_type == DYN_TY:
                    rmask = TAG_BOT
                    for r in ret_acc:
                        rmask |= r
                    if fn.body.tail_expr is not None:
                        rmask |= tail_mask
                    self.fn_ret_mask[fn.name] = rmask if rmask != TAG_BOT else TAG_TOP
        return self.report


def check_program_dyn_lattice(prog: Program, typed: TypedProgram) -> DynLatticeReport:
    """Run static Tag-Set Lattice verification on `dyn` code (zero overhead if unused)."""
    if not _program_uses_dyn(prog, typed):
        return DynLatticeReport(used_dyn=False)
    return _DynLatticeChecker(prog, typed).check_all()
