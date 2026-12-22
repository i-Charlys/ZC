"""Futamura-style Dynamic Language Lifter: Untyped Python AST -> Canonical ZC (`dyn` / unboxed).

Demonstrates the Tag-Set Lattice + Ringed-Space Complexity Collapse pipeline:
  1. Declares `DynSemantics` protocols (`PYTHON_SEMANTICS`, `STRICT_ZC_DYN_SEMANTICS`,
     `JS_COERCE_SEMANTICS`) specifying coercion rules and certified algebraic laws.
  2. Infers Tag-Sets (`{INT}`, `{F64}`, `{BOOL}`, `{STR}`, `{INT, F64}`, `TOP`) over
     untyped Python `ast.FunctionDef` bodies.
  3. Rejects provably invalid dynamic operations (`"abc" + 1`, or `True + 1` under
     strict mode) statically with `ZcError(code="E6101")`.
  4. Auto-unboxes singleton `{INT}` / `{F64}` functions straight into pure native
     `i64` / `f64` canonical `--strict-syntax` ZC (zero tags, SIMD-eligible).
  5. Lowers genuinely dynamic repeat-multiply loops (`acc = 1; for _ in range(n): acc = acc * x`)
     into Ringed-Space `dyn_pow(x, n)` — collapsing O(N) loops to O(log N) whenever the
     runtime value carries `ZC_LAW_ASSOC`!
"""

from __future__ import annotations

import ast
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

from zclang.dyn_lattice import (
    TAG_BOOL,
    TAG_BOT,
    TAG_F64,
    TAG_INT,
    TAG_NULL,
    TAG_NUMERIC,
    TAG_TOP,
    format_tagmask,
    is_disjoint,
    is_singleton_f64,
    is_singleton_int,
)
from zclang.errors import SourceSpan, ZcError

TAG_STR = 1 << 4
TAG_ALL = TAG_TOP | TAG_STR


@dataclass(frozen=True)
class DynSemantics:
    """First-order Futamura semantics specification for a guest dynamic language."""

    name: str
    bool_is_int: bool
    allow_str_int_add: bool
    certified_laws: Dict[str, Tuple[str, ...]]


PYTHON_SEMANTICS = DynSemantics(
    name="python",
    bool_is_int=True,
    allow_str_int_add=False,
    certified_laws={
        "int": ("ASSOC", "COMM", "DISTRIB", "PURE", "POD", "ABELIAN"),
        "f64": ("PURE", "POD"),
        "str": ("ASSOC", "PURE"),
    },
)

STRICT_ZC_DYN_SEMANTICS = DynSemantics(
    name="strict_zc_dyn",
    bool_is_int=False,
    allow_str_int_add=False,
    certified_laws={
        "int": ("ASSOC", "COMM", "DISTRIB", "PURE", "POD", "ABELIAN"),
        "f64": ("PURE", "POD"),
        "str": ("ASSOC", "PURE"),
    },
)

JS_COERCE_SEMANTICS = DynSemantics(
    name="javascript",
    bool_is_int=True,
    allow_str_int_add=True,
    certified_laws={
        "f64": ("PURE", "POD"),
        "str": ("ASSOC", "PURE"),
    },
)


@dataclass
class LiftedFnReport:
    name: str
    mode: str  # "UNBOXED_I64" | "UNBOXED_F64" | "DYN_RINGED_POW" | "DYN_BOXED"
    param_masks: Dict[str, str] = field(default_factory=dict)
    ret_mask: str = "TOP"
    ringed_pow_collapses: int = 0
    zc_source: str = ""


def _const_mask(node: ast.Constant) -> int:
    if isinstance(node.value, bool):
        return TAG_BOOL
    if isinstance(node.value, int):
        return TAG_INT
    if isinstance(node.value, float):
        return TAG_F64
    if isinstance(node.value, str):
        return TAG_STR
    if node.value is None:
        return TAG_NULL
    return TAG_ALL


def _mask_str(mask: int) -> str:
    if mask == TAG_STR:
        return "{str}"
    if mask & TAG_STR:
        base = format_tagmask(mask & TAG_TOP)
        return f"{base}|{{str}}"
    return format_tagmask(mask)


def _py_span(node: ast.AST) -> SourceSpan:
    line = getattr(node, "lineno", 1)
    col = getattr(node, "col_offset", 0) + 1
    return SourceSpan(file="<py_dyn>", start_line=line, start_col=col, end_line=line, end_col=col)


def _infer_expr(
    node: ast.expr,
    env: Dict[str, int],
    sem: DynSemantics,
) -> int:
    if isinstance(node, ast.Constant):
        return _const_mask(node)
    if isinstance(node, ast.Name):
        return env.get(node.id, TAG_TOP)
    if isinstance(node, ast.UnaryOp):
        om = _infer_expr(node.operand, env, sem)
        if isinstance(node.op, ast.Not):
            return TAG_BOOL
        if isinstance(node.op, (ast.UAdd, ast.USub)):
            allowed = TAG_NUMERIC | (TAG_BOOL if sem.bool_is_int else 0)
            if om != TAG_BOT and is_disjoint(om, allowed):
                raise ZcError.single(
                    code="E6101",
                    message=f"[{sem.name}] static dyn TypeError: unary op on {_mask_str(om)}",
                    span=_py_span(node),
                )
            return TAG_INT if om == TAG_BOOL else (om & TAG_NUMERIC or TAG_NUMERIC)
        return TAG_TOP
    if isinstance(node, ast.BinOp):
        lm = _infer_expr(node.left, env, sem)
        rm = _infer_expr(node.right, env, sem)
        if isinstance(node.op, ast.Add) and ((lm & TAG_STR) or (rm & TAG_STR)):
            if not sem.allow_str_int_add and ((lm & TAG_STR) != (rm & TAG_STR)):
                raise ZcError.single(
                    code="E6101",
                    message=(
                        f"[{sem.name}] static dyn TypeError: cannot add "
                        f"{_mask_str(lm)} and {_mask_str(rm)}"
                    ),
                    span=_py_span(node),
                )
            return TAG_STR
        allowed = TAG_NUMERIC | (TAG_BOOL if sem.bool_is_int else 0)
        if lm != TAG_BOT and is_disjoint(lm, allowed):
            raise ZcError.single(
                code="E6101",
                message=f"[{sem.name}] static dyn TypeError: left operand has tag-set {_mask_str(lm)}",
                span=_py_span(node),
            )
        if rm != TAG_BOT and is_disjoint(rm, allowed):
            raise ZcError.single(
                code="E6101",
                message=f"[{sem.name}] static dyn TypeError: right operand has tag-set {_mask_str(rm)}",
                span=_py_span(node),
            )
        if isinstance(node.op, ast.Div):
            return TAG_F64
        if lm in (TAG_INT, TAG_BOOL) and rm in (TAG_INT, TAG_BOOL):
            return TAG_INT
        if is_singleton_f64(lm) or is_singleton_f64(rm):
            return TAG_F64
        return TAG_NUMERIC
    if isinstance(node, ast.Compare):
        _infer_expr(node.left, env, sem)
        for comp in node.comparators:
            _infer_expr(comp, env, sem)
        return TAG_BOOL
    return TAG_TOP


def _is_range_call(node: ast.expr) -> Optional[ast.expr]:
    if (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "range"
        and len(node.args) == 1
    ):
        return node.args[0]
    return None


def _match_repeat_mul_loop(
    stmts: List[ast.stmt],
) -> Optional[Tuple[str, str, ast.expr, int]]:
    """Detect `acc = 1; for _ in range(n): acc = acc * x; return acc`."""
    if len(stmts) != 3:
        return None
    s_init, s_loop, s_ret = stmts
    if (
        not isinstance(s_init, ast.Assign)
        or len(s_init.targets) != 1
        or not isinstance(s_init.targets[0], ast.Name)
        or not isinstance(s_init.value, ast.Constant)
        or s_init.value.value != 1
        or isinstance(s_init.value.value, bool)
    ):
        return None
    acc_name = s_init.targets[0].id
    if not isinstance(s_loop, ast.For) or len(s_loop.body) != 1:
        return None
    n_expr = _is_range_call(s_loop.iter)
    if n_expr is None:
        return None
    body_s = s_loop.body[0]
    if (
        not isinstance(body_s, ast.Assign)
        or len(body_s.targets) != 1
        or not isinstance(body_s.targets[0], ast.Name)
        or body_s.targets[0].id != acc_name
        or not isinstance(body_s.value, ast.BinOp)
        or not isinstance(body_s.value.op, ast.Mult)
    ):
        return None
    l_expr, r_expr = body_s.value.left, body_s.value.right
    if isinstance(l_expr, ast.Name) and l_expr.id == acc_name and isinstance(r_expr, ast.Name):
        base_name = r_expr.id
    elif isinstance(r_expr, ast.Name) and r_expr.id == acc_name and isinstance(l_expr, ast.Name):
        base_name = l_expr.id
    else:
        return None
    if (
        not isinstance(s_ret, ast.Return)
        or not isinstance(s_ret.value, ast.Name)
        or s_ret.value.id != acc_name
    ):
        return None
    return (acc_name, base_name, n_expr, 1)


def _emit_int_expr(node: ast.expr) -> str:
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        return f"{node.value}i64"
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return f"(0i64 -% {_emit_int_expr(node.operand)})"
    if isinstance(node, ast.BinOp):
        l = _emit_int_expr(node.left)
        r = _emit_int_expr(node.right)
        op_map = {ast.Add: "+%", ast.Sub: "-%", ast.Mult: "*%", ast.Mod: "%"}
        for cls, sym in op_map.items():
            if isinstance(node.op, cls):
                return f"({l} {sym} {r})"
    raise ValueError(f"unsupported unboxed int expr: {ast.dump(node)}")


def _emit_f64_expr(node: ast.expr) -> str:
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
        v = float(node.value)
        return repr(v)
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return f"(-{_emit_f64_expr(node.operand)})"
    if isinstance(node, ast.BinOp):
        l = _emit_f64_expr(node.left)
        r = _emit_f64_expr(node.right)
        op_map = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/"}
        for cls, sym in op_map.items():
            if isinstance(node.op, cls):
                return f"({l} {sym} {r})"
    raise ValueError(f"unsupported unboxed f64 expr: {ast.dump(node)}")


def _emit_dyn_expr(node: ast.expr) -> str:
    if isinstance(node, ast.Constant):
        if node.value is None:
            return "dyn_null()"
        if isinstance(node.value, bool):
            return f"dyn_bool({'true' if node.value else 'false'})"
        if isinstance(node.value, int):
            return f"dyn_int({node.value}i64)"
        if isinstance(node.value, float):
            return f"dyn_f64({repr(node.value)})"
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.BinOp):
        l = _emit_dyn_expr(node.left)
        r = _emit_dyn_expr(node.right)
        if isinstance(node.op, ast.Add):
            return f"dyn_add({l}, {r})"
        if isinstance(node.op, ast.Sub):
            return f"dyn_sub({l}, {r})"
        if isinstance(node.op, ast.Mult):
            return f"dyn_mul({l}, {r})"
    raise ValueError(f"unsupported dyn expr: {ast.dump(node)}")


def lift_python_fn(
    py_source: str,
    *,
    semantics: DynSemantics = STRICT_ZC_DYN_SEMANTICS,
    param_hints: Optional[Dict[str, int]] = None,
) -> LiftedFnReport:
    """Lift a single untyped Python function into canonical `--strict-syntax` ZC."""
    mod = ast.parse(py_source)
    fns = [n for n in mod.body if isinstance(n, ast.FunctionDef)]
    if len(fns) != 1:
        raise ValueError(f"expected exactly 1 function def, found {len(fns)}")
    fn = fns[0]
    params = [a.arg for a in fn.args.args]
    env: Dict[str, int] = {}
    for p in params:
        env[p] = param_hints.get(p, TAG_TOP) if param_hints else TAG_TOP

    # 1. Check Ringed-Space O(N) -> O(log N) repeat-multiply loop pattern FIRST
    pow_match = _match_repeat_mul_loop(fn.body)
    if pow_match is not None:
        _, base_name, n_expr, count = pow_match
        n_name = n_expr.id if isinstance(n_expr, ast.Name) else None
        if n_name is not None and base_name in params and n_name in params:
            # Verify base is not provably non-numeric
            bmask = env.get(base_name, TAG_TOP)
            if bmask != TAG_BOT and is_disjoint(bmask, TAG_NUMERIC):
                raise ZcError.single(
                    code="E6101",
                    message=f"[{semantics.name}] static dyn TypeError: repeat_mul base has tag-set {_mask_str(bmask)}",
                    span=_py_span(fn),
                )
            p_decls = ", ".join(
                f"{p}: u64" if p == n_name else f"{p}: dyn" for p in params
            )
            zc_src = (
                f"// Lifted from untyped Python ({semantics.name}) — "
                f"Ringed-Space O(N) -> O(log N) via ZC_LAW_ASSOC\n"
                f"fn {fn.name}({p_decls}) -> dyn {{\n"
                f"    return dyn_pow({base_name}, {n_name})\n"
                f"}}\n"
            )
            return LiftedFnReport(
                name=fn.name,
                mode="DYN_RINGED_POW",
                param_masks={p: ("u64" if p == n_name else _mask_str(env[p])) for p in params},
                ret_mask=_mask_str(bmask),
                ringed_pow_collapses=count,
                zc_source=zc_src,
            )

    # 2. Infer tag-sets & statically reject provably invalid dynamic ops (E6101)
    ret_mask = TAG_BOT
    local_masks: Dict[str, int] = dict(env)
    for _ in range(2):
        for stmt in fn.body:
            if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                local_masks[stmt.targets[0].id] = _infer_expr(stmt.value, local_masks, semantics)
            elif isinstance(stmt, ast.For) and isinstance(stmt.target, ast.Name):
                n_expr = _is_range_call(stmt.iter)
                if n_expr is not None:
                    local_masks[stmt.target.id] = TAG_INT
                for inner in stmt.body:
                    if isinstance(inner, ast.Assign) and len(inner.targets) == 1 and isinstance(inner.targets[0], ast.Name):
                        nm = _infer_expr(inner.value, local_masks, semantics)
                        prev = local_masks.get(inner.targets[0].id, TAG_BOT)
                        local_masks[inner.targets[0].id] = prev | nm
            elif isinstance(stmt, ast.Return) and stmt.value is not None:
                ret_mask |= _infer_expr(stmt.value, local_masks, semantics)

    if ret_mask == TAG_BOT:
        ret_mask = TAG_TOP

    # 3. Auto-unbox if all params & locals converge to singleton {INT}
    all_int = (
        all(is_singleton_int(env[p]) for p in params)
        and is_singleton_int(ret_mask)
        and all(is_singleton_int(m) for m in local_masks.values())
    )
    if all_int:
        p_decls = ", ".join(f"{p}: i64" for p in params)
        lines = [
            f"// Auto-unboxed from untyped Python ({semantics.name}) — proven singleton {{int}} -> native i64",
            f"fn {fn.name}({p_decls}) -> i64 {{",
        ]
        declared: set[str] = set(params)
        for stmt in fn.body:
            if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                nm = stmt.targets[0].id
                rhs = _emit_int_expr(stmt.value)
                if nm in declared:
                    lines.append(f"    {nm} = {rhs}")
                else:
                    declared.add(nm)
                    lines.append(f"    {nm}: i64 := {rhs}")
            elif isinstance(stmt, ast.For) and isinstance(stmt.target, ast.Name):
                n_expr = _is_range_call(stmt.iter)
                assert n_expr is not None
                lines.append(f"    for {stmt.target.id} in 0i64..{_emit_int_expr(n_expr)} {{")
                declared.add(stmt.target.id)
                for inner in stmt.body:
                    if isinstance(inner, ast.Assign) and len(inner.targets) == 1 and isinstance(inner.targets[0], ast.Name):
                        nm = inner.targets[0].id
                        lines.append(f"        {nm} = {_emit_int_expr(inner.value)}")
                lines.append("    }")
            elif isinstance(stmt, ast.Return) and stmt.value is not None:
                lines.append(f"    return {_emit_int_expr(stmt.value)}")
        lines.append("}")
        return LiftedFnReport(
            name=fn.name,
            mode="UNBOXED_I64",
            param_masks={p: "{int}" for p in params},
            ret_mask="{int}",
            zc_source="\n".join(lines) + "\n",
        )

    # 4. Auto-unbox if all params & return converge to singleton {F64}
    all_f64 = all(is_singleton_f64(env[p]) for p in params) and is_singleton_f64(ret_mask)
    if all_f64:
        p_decls = ", ".join(f"{p}: f64" for p in params)
        lines = [
            f"// Auto-unboxed from untyped Python ({semantics.name}) — proven singleton {{f64}} -> native f64",
            f"fn {fn.name}({p_decls}) -> f64 {{",
        ]
        declared_f: set[str] = set(params)
        for stmt in fn.body:
            if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                nm = stmt.targets[0].id
                rhs = _emit_f64_expr(stmt.value)
                if nm in declared_f:
                    lines.append(f"    {nm} = {rhs}")
                else:
                    declared_f.add(nm)
                    lines.append(f"    {nm}: f64 := {rhs}")
            elif isinstance(stmt, ast.Return) and stmt.value is not None:
                lines.append(f"    return {_emit_f64_expr(stmt.value)}")
        lines.append("}")
        return LiftedFnReport(
            name=fn.name,
            mode="UNBOXED_F64",
            param_masks={p: "{f64}" for p in params},
            ret_mask="{f64}",
            zc_source="\n".join(lines) + "\n",
        )

    # 5. Fallback: emit safe canonical `dyn` (`ZcDynVal`) checked by Tag-Set Lattice
    p_decls = ", ".join(f"{p}: dyn" for p in params)
    lines = [
        f"// Lifted from untyped Python ({semantics.name}) — polymorphic `dyn` (ZcDynVal)",
        f"fn {fn.name}({p_decls}) -> dyn {{",
    ]
    declared_d: set[str] = set(params)
    for stmt in fn.body:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            nm = stmt.targets[0].id
            rhs = _emit_dyn_expr(stmt.value)
            if nm in declared_d:
                lines.append(f"    {nm} = {rhs}")
            else:
                declared_d.add(nm)
                lines.append(f"    {nm}: dyn := {rhs}")
        elif isinstance(stmt, ast.Return) and stmt.value is not None:
            lines.append(f"    return {_emit_dyn_expr(stmt.value)}")
    lines.append("}")
    return LiftedFnReport(
        name=fn.name,
        mode="DYN_BOXED",
        param_masks={p: _mask_str(env[p]) for p in params},
        ret_mask=_mask_str(ret_mask),
        zc_source="\n".join(lines) + "\n",
    )
