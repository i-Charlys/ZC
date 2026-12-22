"""Domain-Agnostic Automatic Complexity Reduction Engine for ZC.

Strictly zero-float AST invariant:
  - 0 float literals
  - 0 `float(...)` calls
  - 0 `/` (`ast.Div`) operators (integer `//` only)

Provides two universal symbolic-execution complexity lifters:
  1. `analyze_agnostic_loop_fn`:
     Symbolically executes 1 iteration of any pure scalar `for _ in 0..n` loop
     (arbitrary variable names, 1 <= d <= 12 mutated state variables, local `let`
     temporaries, `if`/`else` or ternary `max`/`min` branches):
       - **Affine monoid lift** (`agnostic_affine_matrix_log`):
         If every mutated state variable obeys `v_i' = sum_j A[i][j]*v_j + b[i]`
         with wrapping arithmetic (`u64` or `+%`/`-%`/`*%`), emits exact
         `uint64_t` binary matrix exponentiation `M^n` in O(log n).
       - **Tropical max-plus / min-plus lift** (`agnostic_tropical_matrix_log`):
         If every mutated state variable obeys `v_i' = max_j (v_j + W[i][j])`
         (or `min_j`), emits exact saturating tropical matrix exponentiation
         `W^(x n)` in O(log n) with zero signed-overflow UB.
  2. `detect_auto_memo_spec`:
     Detects any pure 1-arg or 2-arg scalar function (`i64`/`u64`, no explicit
     `#[memo]`, no contracts, no mutation/arrays/regions/external calls) with
     >= 2 self-recursive calls (`O(2^N) -> O(N)` or `O(N*K)`), returning
     `("auto_memo_1d", 256)` or `("auto_memo_2d", 64)`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    CallExpr,
    CastExpr,
    Expr,
    ExprStmt,
    FnDef,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    RawBlockExpr,
    RegionExpr,
    ReturnStmt,
    Stmt,
    TernaryExpr,
    UnaryExpr,
    VarArrayLitExpr,
    VarArrayNewExpr,
    WhileStmt,
)
from zclang.typesys import I64_TY, U64_TY, FnTypeInfo, PrimTy, Type

_CONST_KEY = "__const__"
_MASK64 = (1 << 64) - 1
_MAX_STATE_DIM = 12

# Affine form: maps state variable name (or _CONST_KEY) -> exact integer coeff mod 2^64
AffineForm = Dict[str, int]
# Tropical form: maps state variable name (or _CONST_KEY) -> exact integer shift weight
# Represents `max_{k} (state[k] + w[k])` (or `min_{k}` in min-plus mode), with `_CONST_KEY`
# representing a pure additive constant term `w[_CONST_KEY]` (i.e. `0 + w`).
TropForm = Dict[str, int]


@dataclass(frozen=True)
class AgnosticApaPlan:
    """Compatible with `zclang.apa_recursion.ApaPlan`."""

    kind: str
    complexity: str
    cert: Dict[str, Any]
    c_body_lines: Tuple[str, ...]
    required_helpers: FrozenSet[str]


def _unwrap_cast(e: Expr) -> Expr:
    while isinstance(e, CastExpr):
        e = e.expr
    return e


def _fmt_u64(v: int) -> str:
    return f"UINT64_C({v & _MASK64})"


def _fmt_i64(v: int) -> str:
    if v == -(1 << 63):
        return "INT64_MIN"
    if v < 0:
        return f"INT64_C({v})"
    return f"INT64_C({v})"


# ============================================================================
# 1. Universal Symbolic Loop Extractor (Shared Skeleton)
# ============================================================================


def _extract_single_for_loop_fn(
    fdef: FnDef,
    param_c_names: Sequence[str],
    param_types: Sequence[Type],
    ret_ty: Type,
) -> Optional[Tuple[str, str, str, int, Dict[str, Expr], ForStmt, Expr]]:
    """Match a pure scalar function of the shape:

        <init lets: v_i := init_expr_i>
        for _ in <lo>..<n> { <body> }
        return <ret_expr>  (or tail expr)

    Returns `(n_param_name, n_c_name, loop_var, lo_val, init_map, for_stmt, ret_expr)`.
    """
    if ret_ty not in (I64_TY, U64_TY):
        return None
    if not fdef.params or len(param_c_names) != len(fdef.params):
        return None
    if any(pt not in (I64_TY, U64_TY) for pt in param_types):
        return None

    param_map: Dict[str, str] = {p.name: pc for p, pc in zip(fdef.params, param_c_names)}
    body = fdef.body
    stmts = list(body.stmts)

    ret_expr: Optional[Expr] = None
    if body.tail_expr is not None:
        ret_expr = body.tail_expr
    elif stmts and isinstance(stmts[-1], ReturnStmt) and stmts[-1].value is not None:
        ret_expr = stmts.pop().value
    else:
        return None

    if not stmts:
        return None

    loop_stmt = stmts[-1]
    if not isinstance(loop_stmt, ForStmt) or loop_stmt.inclusive:
        return None
    if loop_stmt.body.tail_expr is not None:
        return None

    lo_u = _unwrap_cast(loop_stmt.start)
    if not (isinstance(lo_u, LitExpr) and lo_u.kind == "int" and isinstance(lo_u.value, int)):
        return None
    lo_val = int(lo_u.value)
    if lo_val < 0:
        return None

    n_u = _unwrap_cast(loop_stmt.end)
    if not (isinstance(n_u, IdentExpr) and n_u.name in param_map):
        return None
    n_name = n_u.name
    n_c = param_map[n_name]

    init_map: Dict[str, Expr] = {}
    for st in stmts[:-1]:
        if not isinstance(st, LetStmt) or not isinstance(st.bind, IdentBind):
            return None
        init_map[st.bind.name] = st.init

    # Also allow parameters (other than n) to participate as initial state vars.
    for p in fdef.params:
        if p.name != n_name and p.name not in init_map:
            init_map[p.name] = IdentExpr(name=p.name, span=p.span)

    return (n_name, n_c, loop_stmt.var, lo_val, init_map, loop_stmt, ret_expr)


def _collect_mutated_vars(block: Block) -> Optional[Set[str]]:
    """Collect assigned variable names; return None if nested loops/unsupported stmts exist."""
    muts: Set[str] = set()
    for st in block.stmts:
        if isinstance(st, AssignStmt):
            if not isinstance(st.target, IdentExpr):
                return None
            muts.add(st.target.name)
        elif isinstance(st, LetStmt):
            if not isinstance(st.bind, IdentBind):
                return None
        elif isinstance(st, (ForStmt, WhileStmt, RawBlockExpr, RegionExpr)):
            return None
        else:
            return None
    return muts


# ============================================================================
# 2. Symbolic Affine Evaluator -> Exact O(log n) Matrix Exponentiation
# ============================================================================


def _aff_add(a: AffineForm, b: AffineForm, sign: int = 1) -> AffineForm:
    out = dict(a)
    for k, v in b.items():
        nv = (out.get(k, 0) + sign * v) & _MASK64
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def _aff_scale(a: AffineForm, k: int) -> AffineForm:
    km = k & _MASK64
    if km == 0:
        return {}
    out: AffineForm = {}
    for name, v in a.items():
        nv = (v * km) & _MASK64
        if nv != 0:
            out[name] = nv
    return out


def _sym_eval_affine(
    e: Expr,
    env: Dict[str, AffineForm],
    *,
    allow_checked_ops: bool,
) -> Optional[AffineForm]:
    u = _unwrap_cast(e)
    if isinstance(u, LitExpr) and u.kind == "int" and isinstance(u.value, int):
        v = u.value & _MASK64
        return {_CONST_KEY: v} if v != 0 else {}
    if isinstance(u, IdentExpr):
        return dict(env[u.name]) if u.name in env else None
    if isinstance(u, UnaryExpr) and u.op == "-":
        sub = _sym_eval_affine(u.operand, env, allow_checked_ops=allow_checked_ops)
        return _aff_scale(sub, -1) if sub is not None else None
    if isinstance(u, BinExpr):
        if u.op in ("+%", "-%", "+") or (u.op == "-" and allow_checked_ops):
            if u.op in ("+", "-") and not allow_checked_ops:
                return None
            la = _sym_eval_affine(u.left, env, allow_checked_ops=allow_checked_ops)
            ra = _sym_eval_affine(u.right, env, allow_checked_ops=allow_checked_ops)
            if la is None or ra is None:
                return None
            return _aff_add(la, ra, sign=1 if u.op in ("+", "+%") else -1)
        if u.op in ("-%",):
            la = _sym_eval_affine(u.left, env, allow_checked_ops=allow_checked_ops)
            ra = _sym_eval_affine(u.right, env, allow_checked_ops=allow_checked_ops)
            if la is None or ra is None:
                return None
            return _aff_add(la, ra, sign=-1)
        if u.op == "*%" or (u.op == "*" and allow_checked_ops):
            la = _sym_eval_affine(u.left, env, allow_checked_ops=allow_checked_ops)
            ra = _sym_eval_affine(u.right, env, allow_checked_ops=allow_checked_ops)
            if la is None or ra is None:
                return None
            l_const = all(k == _CONST_KEY for k in la)
            r_const = all(k == _CONST_KEY for k in ra)
            if l_const:
                return _aff_scale(ra, la.get(_CONST_KEY, 0))
            if r_const:
                return _aff_scale(la, ra.get(_CONST_KEY, 0))
            return None
    return None


def _try_agnostic_affine_loop(
    fdef: FnDef,
    param_c_names: Sequence[str],
    param_types: Sequence[Type],
    ret_ty: Type,
    n_name: str,
    n_c: str,
    loop_var: str,
    lo_val: int,
    init_map: Dict[str, Expr],
    loop_stmt: ForStmt,
    ret_expr: Expr,
) -> Optional[AgnosticApaPlan]:
    muts = _collect_mutated_vars(loop_stmt.body)
    if muts is None or not muts or len(muts) > _MAX_STATE_DIM:
        return None
    if loop_var in muts:
        return None

    # Soundness: allow checked ops ONLY when all arithmetic is u64 (wrapping by spec)
    # so signed overflow trap semantics on checked i64 `+`/`-`/`*` are NEVER bypassed.
    is_u64_fn = ret_ty == U64_TY and all(pt == U64_TY for pt in param_types)
    allow_checked = is_u64_fn

    state_vars = sorted(muts)
    env: Dict[str, AffineForm] = {v: {v: 1} for v in state_vars}

    # Allow read-only constants/params referenced by loop body as constant offsets if initialized to int literals
    for vname, iexpr in init_map.items():
        if vname in state_vars:
            continue
        iu = _unwrap_cast(iexpr)
        if isinstance(iu, LitExpr) and iu.kind == "int" and isinstance(iu.value, int):
            cv = iu.value & _MASK64
            env[vname] = {_CONST_KEY: cv} if cv != 0 else {}

    for st in loop_stmt.body.stmts:
        if isinstance(st, LetStmt) and isinstance(st.bind, IdentBind):
            if st.bind.name in state_vars:
                return None  # disallow shadowing state var inside loop body
            val = _sym_eval_affine(st.init, env, allow_checked_ops=allow_checked)
            if val is None:
                return None
            env[st.bind.name] = val
        elif isinstance(st, AssignStmt) and isinstance(st.target, IdentExpr):
            tname = st.target.name
            if st.op in (None, "="):
                val = _sym_eval_affine(st.value, env, allow_checked_ops=allow_checked)
            elif st.op in ("+%", "+"):
                if st.op == "+" and not allow_checked:
                    return None
                rhs = _sym_eval_affine(st.value, env, allow_checked_ops=allow_checked)
                val = _aff_add(env[tname], rhs, 1) if (rhs is not None and tname in env) else None
            elif st.op in ("-%", "-"):
                if st.op == "-" and not allow_checked:
                    return None
                rhs = _sym_eval_affine(st.value, env, allow_checked_ops=allow_checked)
                val = _aff_add(env[tname], rhs, -1) if (rhs is not None and tname in env) else None
            else:
                return None
            if val is None:
                return None
            env[tname] = val
        else:
            return None

    # Require return expression to be a single state var (or constant affine combo of state vars)
    ret_u = _unwrap_cast(ret_expr)
    if not (isinstance(ret_u, IdentExpr) and ret_u.name in state_vars):
        return None
    out_idx = state_vars.index(ret_u.name)

    # Require every state variable to have a literal integer initial value (or parameter value)
    param_c_map = {p.name: pc for p, pc in zip(fdef.params, param_c_names)}
    v0_c: List[str] = []
    for sv in state_vars:
        if sv not in init_map:
            return None
        ie = _unwrap_cast(init_map[sv])
        if isinstance(ie, LitExpr) and ie.kind == "int" and isinstance(ie.value, int):
            v0_c.append(_fmt_u64(ie.value))
        elif isinstance(ie, IdentExpr) and ie.name in param_c_map:
            v0_c.append(f"(uint64_t){param_c_map[ie.name]}")
        else:
            return None

    # Build augmented (d + 1) x (d + 1) matrix mod 2^64
    d = len(state_vars)
    has_const = any(_CONST_KEY in env[sv] for sv in state_vars)
    dim = d + 1 if has_const else d
    mat: List[List[int]] = [[0] * dim for _ in range(dim)]
    for i, sv in enumerate(state_vars):
        form = env[sv]
        for j, svj in enumerate(state_vars):
            mat[i][j] = form.get(svj, 0) & _MASK64
        if has_const:
            mat[i][d] = form.get(_CONST_KEY, 0) & _MASK64
    if has_const:
        mat[d][d] = 1
        v0_c.append("UINT64_C(1)")

    ret_c = "uint64_t" if ret_ty == U64_TY else "int64_t"
    init_ret = v0_c[out_idx]
    if ret_ty == U64_TY:
        guard = f"if ({n_c} <= UINT64_C({lo_val})) {{ return {init_ret}; }}"
        steps = f"{n_c} - UINT64_C({lo_val})" if lo_val > 0 else n_c
    else:
        guard = f"if ({n_c} <= {_fmt_i64(lo_val)}) {{ return ({ret_c})({init_ret}); }}"
        steps = f"(uint64_t){n_c} - (uint64_t){_fmt_i64(lo_val)}" if lo_val > 0 else f"(uint64_t){n_c}"

    lines: List[str] = [
        f"/* [ZC Wave 6 APA Agnostic] agnostic_affine_matrix_log (dim={dim}) -> O(log n) */",
        guard,
        f"uint64_t zc_ag_steps = {steps};",
        f"uint64_t zc_ag_m[{dim}][{dim}] = {{",
    ]
    for r in range(dim):
        row_s = ", ".join(_fmt_u64(mat[r][c]) for c in range(dim))
        lines.append(f"    {{ {row_s} }},")
    lines.append("};")
    lines.append(f"uint64_t zc_ag_v[{dim}] = {{ " + ", ".join(v0_c) + " };")
    lines.extend(
        [
            "while (zc_ag_steps > UINT64_C(0)) {",
            "    if (zc_ag_steps & UINT64_C(1)) {",
            f"        uint64_t zc_ag_nv[{dim}];",
            f"        for (unsigned zc_i = 0u; zc_i < {dim}u; ++zc_i) {{",
            "            uint64_t zc_s = UINT64_C(0);",
            f"            for (unsigned zc_j = 0u; zc_j < {dim}u; ++zc_j) {{",
            "                zc_s += zc_ag_m[zc_i][zc_j] * zc_ag_v[zc_j];",
            "            }",
            "            zc_ag_nv[zc_i] = zc_s;",
            "        }",
            f"        for (unsigned zc_i = 0u; zc_i < {dim}u; ++zc_i) zc_ag_v[zc_i] = zc_ag_nv[zc_i];",
            "    }",
            "    zc_ag_steps >>= 1u;",
            "    if (zc_ag_steps > UINT64_C(0)) {",
            f"        uint64_t zc_ag_nm[{dim}][{dim}];",
            f"        for (unsigned zc_i = 0u; zc_i < {dim}u; ++zc_i) {{",
            f"            for (unsigned zc_j = 0u; zc_j < {dim}u; ++zc_j) {{",
            "                uint64_t zc_s = UINT64_C(0);",
            f"                for (unsigned zc_k = 0u; zc_k < {dim}u; ++zc_k) {{",
            "                    zc_s += zc_ag_m[zc_i][zc_k] * zc_ag_m[zc_k][zc_j];",
            "                }",
            "                zc_ag_nm[zc_i][zc_j] = zc_s;",
            "            }",
            "        }",
            f"        for (unsigned zc_i = 0u; zc_i < {dim}u; ++zc_i)",
            f"            for (unsigned zc_j = 0u; zc_j < {dim}u; ++zc_j)",
            "                zc_ag_m[zc_i][zc_j] = zc_ag_nm[zc_i][zc_j];",
            "    }",
            "}",
            f"return ({ret_c})zc_ag_v[{out_idx}];",
        ]
    )

    cert = {
        "kind": "agnostic_affine_matrix_log",
        "complexity": "O(log n)",
        "dim": dim,
        "state_vars": state_vars,
        "witness_matrix": mat,
        "fn_name": fdef.name,
    }
    return AgnosticApaPlan(
        kind="agnostic_affine_matrix_log",
        complexity="O(log n)",
        cert=cert,
        c_body_lines=tuple(lines),
        required_helpers=frozenset(),
    )


# ============================================================================
# 3. Symbolic Tropical Max-Plus / Min-Plus Evaluator -> Exact O(log n)
# ============================================================================


def _trop_merge(a: TropForm, b: TropForm, mode: str) -> TropForm:
    out = dict(a)
    for k, w in b.items():
        if k not in out:
            out[k] = w
        else:
            out[k] = max(out[k], w) if mode == "max" else min(out[k], w)
    return out


def _trop_shift(a: TropForm, delta: int) -> TropForm:
    return {k: w + delta for k, w in a.items()}


def _is_same_expr(a: Expr, b: Expr) -> bool:
    ua = _unwrap_cast(a)
    ub = _unwrap_cast(b)
    if type(ua) is not type(ub):
        return False
    if isinstance(ua, IdentExpr) and isinstance(ub, IdentExpr):
        return ua.name == ub.name
    if isinstance(ua, LitExpr) and isinstance(ub, LitExpr):
        return ua.kind == ub.kind and ua.value == ub.value
    if isinstance(ua, UnaryExpr) and isinstance(ub, UnaryExpr):
        return ua.op == ub.op and _is_same_expr(ua.operand, ub.operand)
    if isinstance(ua, BinExpr) and isinstance(ub, BinExpr):
        return ua.op == ub.op and _is_same_expr(ua.left, ub.left) and _is_same_expr(ua.right, ub.right)
    return False


def _extract_single_expr_from_block(blk: Block) -> Optional[Expr]:
    if blk.tail_expr is not None and not blk.stmts:
        return blk.tail_expr
    if len(blk.stmts) == 1 and isinstance(blk.stmts[0], ReturnStmt) and blk.stmts[0].value is not None:
        return blk.stmts[0].value
    return None


def _sym_eval_tropical(e: Expr, env: Dict[str, TropForm], mode: str) -> Optional[TropForm]:
    u = _unwrap_cast(e)
    if isinstance(u, LitExpr) and u.kind == "int" and isinstance(u.value, int):
        return {_CONST_KEY: int(u.value)}
    if isinstance(u, IdentExpr):
        return dict(env[u.name]) if u.name in env else None
    if isinstance(u, UnaryExpr) and u.op == "-":
        sub = _unwrap_cast(u.operand)
        if isinstance(sub, LitExpr) and sub.kind == "int" and isinstance(sub.value, int):
            return {_CONST_KEY: -int(sub.value)}
        return None
    if isinstance(u, BinExpr) and u.op in ("+", "+%", "-", "-%"):
        lt = _sym_eval_tropical(u.left, env, mode)
        rt = _sym_eval_tropical(u.right, env, mode)
        if lt is None or rt is None:
            return None
        l_is_c = list(lt.keys()) == [_CONST_KEY]
        r_is_c = list(rt.keys()) == [_CONST_KEY]
        if r_is_c:
            d = rt[_CONST_KEY] if u.op in ("+", "+%") else -rt[_CONST_KEY]
            return _trop_shift(lt, d)
        if l_is_c and u.op in ("+", "+%"):
            return _trop_shift(rt, lt[_CONST_KEY])
        return None
    if isinstance(u, CallExpr) and isinstance(u.callee, IdentExpr) and len(u.args) == 2:
        if u.callee.name == mode:
            lt = _sym_eval_tropical(u.args[0], env, mode)
            rt = _sym_eval_tropical(u.args[1], env, mode)
            if lt is None or rt is None:
                return None
            return _trop_merge(lt, rt, mode)
        return None
    # Match `if a > b { a } else { b }` or `a > b ? a : b`
    cond: Optional[Expr] = None
    then_e: Optional[Expr] = None
    else_e: Optional[Expr] = None
    if isinstance(u, TernaryExpr):
        cond, then_e, else_e = u.cond, u.then_expr, u.else_expr
    elif isinstance(u, IfExpr) and isinstance(u.else_branch, Block):
        cond = u.cond
        then_e = _extract_single_expr_from_block(u.then_block)
        else_e = _extract_single_expr_from_block(u.else_branch)
    if isinstance(cond, BinExpr) and then_e is not None and else_e is not None:
        is_gt = cond.op in (">", ">=")
        is_lt = cond.op in ("<", "<=")
        matched_max = (is_gt and _is_same_expr(cond.left, then_e) and _is_same_expr(cond.right, else_e)) or (
            is_lt and _is_same_expr(cond.left, else_e) and _is_same_expr(cond.right, then_e)
        )
        matched_min = (is_lt and _is_same_expr(cond.left, then_e) and _is_same_expr(cond.right, else_e)) or (
            is_gt and _is_same_expr(cond.left, else_e) and _is_same_expr(cond.right, then_e)
        )
        if (mode == "max" and matched_max) or (mode == "min" and matched_min):
            lt = _sym_eval_tropical(then_e, env, mode)
            rt = _sym_eval_tropical(else_e, env, mode)
            if lt is None or rt is None:
                return None
            return _trop_merge(lt, rt, mode)
    return None


def _try_agnostic_tropical_loop(
    fdef: FnDef,
    param_c_names: Sequence[str],
    param_types: Sequence[Type],
    ret_ty: Type,
    n_name: str,
    n_c: str,
    loop_var: str,
    lo_val: int,
    init_map: Dict[str, Expr],
    loop_stmt: ForStmt,
    ret_expr: Expr,
    mode: str,
) -> Optional[AgnosticApaPlan]:
    if ret_ty != I64_TY:
        return None
    muts = _collect_mutated_vars(loop_stmt.body)
    if muts is None or not muts or len(muts) > _MAX_STATE_DIM:
        return None
    if loop_var in muts:
        return None

    state_vars = sorted(muts)
    env: Dict[str, TropForm] = {v: {v: 0} for v in state_vars}

    for st in loop_stmt.body.stmts:
        if isinstance(st, LetStmt) and isinstance(st.bind, IdentBind):
            if st.bind.name in state_vars:
                return None
            val = _sym_eval_tropical(st.init, env, mode)
            if val is None:
                return None
            env[st.bind.name] = val
        elif isinstance(st, AssignStmt) and isinstance(st.target, IdentExpr) and st.op in (None, "="):
            val = _sym_eval_tropical(st.value, env, mode)
            if val is None:
                return None
            env[st.target.name] = val
        else:
            return None

    ret_u = _unwrap_cast(ret_expr)
    if not (isinstance(ret_u, IdentExpr) and ret_u.name in state_vars):
        return None
    out_idx = state_vars.index(ret_u.name)

    param_c_map = {p.name: pc for p, pc in zip(fdef.params, param_c_names)}
    v0_c: List[str] = []
    for sv in state_vars:
        if sv not in init_map:
            return None
        ie = _unwrap_cast(init_map[sv])
        if isinstance(ie, LitExpr) and ie.kind == "int" and isinstance(ie.value, int):
            v0_c.append(_fmt_i64(ie.value))
        elif isinstance(ie, UnaryExpr) and ie.op == "-":
            op_u = _unwrap_cast(ie.operand)
            if isinstance(op_u, LitExpr) and op_u.kind == "int" and isinstance(op_u.value, int):
                v0_c.append(_fmt_i64(-op_u.value))
            else:
                return None
        elif isinstance(ie, IdentExpr) and ie.name in param_c_map:
            v0_c.append(f"(int64_t){param_c_map[ie.name]}")
        else:
            return None

    d = len(state_vars)
    has_const = any(_CONST_KEY in env[sv] for sv in state_vars)
    dim = d + 1 if has_const else d
    # Check that at least one transition actually uses max/min (not pure constant shift)
    if not any(len(env[sv]) >= 2 for sv in state_vars):
        return None

    mat: List[List[Optional[int]]] = [[None] * dim for _ in range(dim)]
    for i, sv in enumerate(state_vars):
        form = env[sv]
        for j, svj in enumerate(state_vars):
            if svj in form:
                mat[i][j] = form[svj]
        if has_const and _CONST_KEY in form:
            mat[i][d] = form[_CONST_KEY]
    if has_const:
        mat[d][d] = 0
        v0_c.append("INT64_C(0)")

    inf_val = "INT64_MIN" if mode == "max" else "INT64_MAX"
    cmp_op = ">" if mode == "max" else "<"
    has_m: List[List[int]] = [[0 if mat[r][c] is None else 1 for c in range(dim)] for r in range(dim)]
    val_m: List[List[int]] = [[0 if mat[r][c] is None else int(mat[r][c]) for c in range(dim)] for r in range(dim)]  # type: ignore[arg-type]

    steps = f"(uint64_t){n_c} - (uint64_t){_fmt_i64(lo_val)}" if lo_val > 0 else f"(uint64_t){n_c}"
    lines: List[str] = [
        f"/* [ZC Wave 6 APA Agnostic] agnostic_tropical_matrix_log ({mode}-plus, dim={dim}) -> O(log n) */",
        f"if ({n_c} <= {_fmt_i64(lo_val)}) {{ return {v0_c[out_idx]}; }}",
        f"uint64_t zc_tr_steps = {steps};",
        f"uint8_t zc_tr_hm[{dim}][{dim}] = {{",
    ]
    for r in range(dim):
        lines.append("    { " + ", ".join(str(x) for x in has_m[r]) + " },")
    lines.append("};")
    lines.append(f"int64_t zc_tr_vm[{dim}][{dim}] = {{")
    for r in range(dim):
        lines.append("    { " + ", ".join(_fmt_i64(x) for x in val_m[r]) + " },")
    lines.append("};")
    lines.append(f"int64_t zc_tr_v[{dim}] = {{ " + ", ".join(v0_c) + " };")
    lines.extend(
        [
            "while (zc_tr_steps > UINT64_C(0)) {",
            "    if (zc_tr_steps & UINT64_C(1)) {",
            f"        int64_t zc_tr_nv[{dim}];",
            f"        for (unsigned zc_i = 0u; zc_i < {dim}u; ++zc_i) {{",
            f"            int64_t zc_best = {inf_val};",
            "            uint8_t zc_has_b = 0u;",
            f"            for (unsigned zc_j = 0u; zc_j < {dim}u; ++zc_j) {{",
            "                if (zc_tr_hm[zc_i][zc_j]) {",
            "                    int64_t zc_cand = 0;",
            "                    if (__builtin_add_overflow(zc_tr_v[zc_j], zc_tr_vm[zc_i][zc_j], &zc_cand)) {",
            f'                        zc_rt_trap("tropical overflow in +", (uint64_t)zc_tr_v[zc_j], (uint64_t)zc_tr_vm[zc_i][zc_j]);',
            "                    }",
            f"                    if (!zc_has_b || zc_cand {cmp_op} zc_best) {{ zc_best = zc_cand; zc_has_b = 1u; }}",
            "                }",
            "            }",
            "            zc_tr_nv[zc_i] = zc_best;",
            "        }",
            f"        for (unsigned zc_i = 0u; zc_i < {dim}u; ++zc_i) zc_tr_v[zc_i] = zc_tr_nv[zc_i];",
            "    }",
            "    zc_tr_steps >>= 1u;",
            "    if (zc_tr_steps > UINT64_C(0)) {",
            f"        uint8_t zc_tr_nh[{dim}][{dim}];",
            f"        int64_t zc_tr_nm[{dim}][{dim}];",
            f"        for (unsigned zc_i = 0u; zc_i < {dim}u; ++zc_i) {{",
            f"            for (unsigned zc_j = 0u; zc_j < {dim}u; ++zc_j) {{",
            f"                int64_t zc_best = {inf_val};",
            "                uint8_t zc_has_b = 0u;",
            f"                for (unsigned zc_k = 0u; zc_k < {dim}u; ++zc_k) {{",
            "                    if (zc_tr_hm[zc_i][zc_k] && zc_tr_hm[zc_k][zc_j]) {",
            "                        int64_t zc_cand = 0;",
            "                        if (__builtin_add_overflow(zc_tr_vm[zc_i][zc_k], zc_tr_vm[zc_k][zc_j], &zc_cand)) {",
            f'                            zc_rt_trap("tropical matmul overflow in +", (uint64_t)zc_tr_vm[zc_i][zc_k], (uint64_t)zc_tr_vm[zc_k][zc_j]);',
            "                        }",
            f"                        if (!zc_has_b || zc_cand {cmp_op} zc_best) {{ zc_best = zc_cand; zc_has_b = 1u; }}",
            "                    }",
            "                }",
            "                zc_tr_nh[zc_i][zc_j] = zc_has_b;",
            "                zc_tr_nm[zc_i][zc_j] = zc_best;",
            "            }",
            "        }",
            f"        for (unsigned zc_i = 0u; zc_i < {dim}u; ++zc_i)",
            f"            for (unsigned zc_j = 0u; zc_j < {dim}u; ++zc_j) {{",
            "                zc_tr_hm[zc_i][zc_j] = zc_tr_nh[zc_i][zc_j];",
            "                zc_tr_vm[zc_i][zc_j] = zc_tr_nm[zc_i][zc_j];",
            "            }",
            "    }",
            "}",
            f"return zc_tr_v[{out_idx}];",
        ]
    )

    cert = {
        "kind": "agnostic_tropical_matrix_log",
        "mode": mode,
        "complexity": "O(log n)",
        "dim": dim,
        "state_vars": state_vars,
        "fn_name": fdef.name,
    }
    return AgnosticApaPlan(
        kind="agnostic_tropical_matrix_log",
        complexity="O(log n)",
        cert=cert,
        c_body_lines=tuple(lines),
        required_helpers=frozenset(),
    )


def analyze_agnostic_loop_fn(
    fdef: FnDef,
    param_c_names: Sequence[str],
    param_types: Sequence[Type],
    ret_ty: Type,
) -> Optional[AgnosticApaPlan]:
    """Universal symbolic loop-operator classifier: lifts affine or tropical loops to O(log n)."""
    parsed = _extract_single_for_loop_fn(fdef, param_c_names, param_types, ret_ty)
    if parsed is None:
        return None
    n_name, n_c, loop_var, lo_val, init_map, loop_stmt, ret_expr = parsed

    plan = _try_agnostic_affine_loop(
        fdef, param_c_names, param_types, ret_ty, n_name, n_c, loop_var, lo_val, init_map, loop_stmt, ret_expr
    )
    if plan is not None:
        return plan

    for mode in ("max", "min"):
        plan = _try_agnostic_tropical_loop(
            fdef, param_c_names, param_types, ret_ty, n_name, n_c, loop_var, lo_val, init_map, loop_stmt, ret_expr, mode
        )
        if plan is not None:
            return plan
    return None


# ============================================================================
# 4. Universal Pure Multi-Branch Recursion Auto-Memoization Detector
# ============================================================================

_PURE_BUILTINS = frozenset({"min", "max", "abs"})


def _scan_pure_recursion_expr(
    e: Expr, fn_name: str, state: List[int], ok_flag: List[bool]
) -> None:
    if not ok_flag[0]:
        return
    if isinstance(e, (LitExpr, IdentExpr)):
        return
    if isinstance(e, CastExpr):
        _scan_pure_recursion_expr(e.expr, fn_name, state, ok_flag)
        return
    if isinstance(e, UnaryExpr):
        if e.op in ("&", "*"):
            ok_flag[0] = False
            return
        _scan_pure_recursion_expr(e.operand, fn_name, state, ok_flag)
        return
    if isinstance(e, BinExpr):
        _scan_pure_recursion_expr(e.left, fn_name, state, ok_flag)
        _scan_pure_recursion_expr(e.right, fn_name, state, ok_flag)
        return
    if isinstance(e, TernaryExpr):
        _scan_pure_recursion_expr(e.cond, fn_name, state, ok_flag)
        _scan_pure_recursion_expr(e.then_expr, fn_name, state, ok_flag)
        _scan_pure_recursion_expr(e.else_expr, fn_name, state, ok_flag)
        return
    if isinstance(e, IfExpr):
        _scan_pure_recursion_expr(e.cond, fn_name, state, ok_flag)
        _scan_pure_recursion_block(e.then_block, fn_name, state, ok_flag)
        if isinstance(e.else_branch, Block):
            _scan_pure_recursion_block(e.else_branch, fn_name, state, ok_flag)
        elif isinstance(e.else_branch, IfExpr):
            _scan_pure_recursion_expr(e.else_branch, fn_name, state, ok_flag)
        return
    if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr):
        cname = e.callee.name
        if cname == fn_name:
            state[0] += 1
        elif cname not in _PURE_BUILTINS:
            ok_flag[0] = False
            return
        for arg in e.args:
            _scan_pure_recursion_expr(arg, fn_name, state, ok_flag)
        return
    if isinstance(e, (IndexExpr, RegionExpr, RawBlockExpr, VarArrayLitExpr, VarArrayNewExpr)):
        ok_flag[0] = False
        return
    ok_flag[0] = False


def _scan_pure_recursion_block(
    blk: Block, fn_name: str, state: List[int], ok_flag: List[bool]
) -> None:
    if not ok_flag[0]:
        return
    for st in blk.stmts:
        if isinstance(st, ReturnStmt):
            if st.value is not None:
                _scan_pure_recursion_expr(st.value, fn_name, state, ok_flag)
        elif isinstance(st, LetStmt):
            _scan_pure_recursion_expr(st.init, fn_name, state, ok_flag)
        elif isinstance(st, ExprStmt):
            _scan_pure_recursion_expr(st.expr, fn_name, state, ok_flag)
        elif isinstance(st, AssignStmt):
            ok_flag[0] = False
            return
        elif isinstance(st, (ForStmt, WhileStmt)):
            ok_flag[0] = False
            return
        else:
            ok_flag[0] = False
            return
    if blk.tail_expr is not None:
        _scan_pure_recursion_expr(blk.tail_expr, fn_name, state, ok_flag)


def detect_auto_memo_spec(
    fdef: FnDef,
    finfo: FnTypeInfo,
    param_types: Sequence[Type],
    ret_ty: Type,
) -> Optional[Tuple[str, int]]:
    """Detect pure 1-arg or 2-arg multi-branch self-recursive functions for zero-malloc auto-memoization."""
    _ = finfo
    if fdef.name == "main" or fdef.extern_abi is not None:
        return None
    if fdef.requires or fdef.ensures:
        return None
    if len(param_types) not in (1, 2):
        return None
    if not isinstance(ret_ty, PrimTy) or ret_ty not in (I64_TY, U64_TY):
        return None
    if any(not isinstance(pt, PrimTy) or pt not in (I64_TY, U64_TY) for pt in param_types):
        return None

    self_calls = [0]
    ok_flag = [True]
    _scan_pure_recursion_block(fdef.body, fdef.name, self_calls, ok_flag)
    if not ok_flag[0] or self_calls[0] < 2:
        return None

    if len(param_types) == 1:
        return ("auto_memo_1d", 256)
    return ("auto_memo_2d", 64)
