"""Semantic Tap #1: Clang AST JSON -> Sealed Binary `ZcCapsule v3` (RVSDG).

Uses the real host `clang -x c -Xclang -ast-dump=json -fsyntax-only` frontend at the
last stage where 100% of GNU C semantics still exist (before LLVM lowers types/restrict/
sections/asm into `inttoptr`).

Pure Python 3 stdlib only. ZERO floats, ZERO `/`.
"""

from __future__ import annotations

import json
import re
import subprocess
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

from zclang.capsule_v3 import (
    FLAG_CLANG_AST_RESTRICT,
    LAW_ASSOC,
    LAW_COMM,
    LAW_DISTRIB,
    LAW_EXCLUSIVE,
    LAW_MONOID,
    LAW_PURE,
    NodeRef,
    OP_ADD,
    OP_AND,
    OP_CMP_EQ,
    OP_CMP_GT,
    OP_CMP_LE,
    OP_CMP_LT,
    OP_CONST_I64,
    OP_GAMMA,
    OP_LAMBDA_CALL,
    OP_LOOP_AFFINE_CLOSED,
    OP_LOOP_ACC,
    OP_LOOP_IDX,
    OP_MEM_LOAD,
    OP_MEM_STORE,
    OP_MUL,
    OP_OR,
    OP_PARAM,
    OP_SHL,
    OP_SHR,
    OP_SILICON_OP,
    OP_SUB,
    OP_THETA,
    OP_XOR,
    PERM_ARITH,
    PERM_BRANCH_GAMMA,
    PERM_FIBER,
    PERM_LOOP_THETA,
    PERM_MEM_REGION,
    PERM_POW_ASSOC,
    REG_GAMMA_ELSE,
    REG_GAMMA_THEN,
    REG_LAMBDA,
    REG_THETA_BODY,
    TAP_CLANG_AST,
    CapsuleV3Builder,
    emit_ir_term_into_builder,
    optimize_ir_with_egraph,
    pack_affine_ab,
)
from zclang.egraph_opt import (
    IRTerm,
    ir_add,
    ir_and,
    ir_const,
    ir_mul,
    ir_or,
    ir_shl,
    ir_sub,
    ir_var,
    ir_xor,
)
from zclang.silicon_dialect import AsmMatch, DialectRegistry, load_default_dialects


@dataclass(frozen=True)
class ClangTapResult:
    capsule_bytes: bytes
    fn_name: str
    link_section: str
    restrict_params: Tuple[str, ...]
    rw_regions: Tuple[str, ...]
    ro_regions: Tuple[str, ...]
    silicon_ops: Tuple[AsmMatch, ...]
    silicon_effect_mask: int
    egraph_steps: int
    egraph_cert_hash: int
    affine_collapsed: bool


def _unwrap(node: Dict[str, Any]) -> Dict[str, Any]:
    cur = node
    while cur.get("kind") in (
        "ImplicitCastExpr",
        "ParenExpr",
        "CStyleCastExpr",
        "ConstantExpr",
        "ExprWithCleanups",
    ):
        inner = cur.get("inner") or []
        if not inner:
            break
        cur = inner[-1]
    return cur


def _extract_asm_template_from_source(src_bytes: bytes, asm_node: Dict[str, Any]) -> Tuple[str, bool]:
    rng = asm_node.get("range") or {}
    beg = (rng.get("begin") or {}).get("offset")
    end = (rng.get("end") or {}).get("offset")
    if beg is None or end is None:
        return "", False
    snippet = src_bytes[int(beg) : int(end) + 1].decode("utf-8", errors="replace")
    is_volatile = ("volatile" in snippet) or ("__volatile__" in snippet)
    m = re.search(r"\((.*)\)", snippet, flags=re.DOTALL)
    inner = m.group(1) if m else snippet
    head = inner.split(":", 1)[0]
    parts = re.findall(r'"((?:\\.|[^"\\])*)"', head)
    return "".join(parts), is_volatile


def _is_pointer_qual_type(qtype: str) -> bool:
    return "*" in qtype or "[" in qtype


def _is_const_ptr_qual_type(qtype: str) -> bool:
    return qtype.lstrip().startswith("const ")


def _is_restrict_qual_type(qtype: str) -> bool:
    return bool(re.search(r"\b(?:restrict|__restrict|__restrict__)\b", qtype))


def _declref_name(node: Dict[str, Any]) -> Optional[str]:
    u = _unwrap(node)
    if u.get("kind") == "DeclRefExpr":
        rd = u.get("referencedDecl") or {}
        nm = rd.get("name")
        if isinstance(nm, str):
            return nm
    return None


def _int_literal(node: Dict[str, Any]) -> Optional[int]:
    u = _unwrap(node)
    if u.get("kind") == "IntegerLiteral":
        return int(u["value"], 0)
    if u.get("kind") == "UnaryOperator" and u.get("opcode") == "-":
        sub = _int_literal((u.get("inner") or [{}])[0])
        if sub is not None:
            return -sub
    return None


def _clang_expr_to_ir(node: Dict[str, Any], allowed_vars: set[str]) -> Optional[IRTerm]:
    u = _unwrap(node)
    k = u.get("kind")
    if k == "IntegerLiteral":
        return ir_const(int(u["value"], 0))
    if k == "DeclRefExpr":
        nm = (u.get("referencedDecl") or {}).get("name")
        if isinstance(nm, str) and nm in allowed_vars:
            return ir_var(nm)
        return None
    if k == "BinaryOperator":
        inner = u.get("inner") or []
        if len(inner) != 2:
            return None
        l = _clang_expr_to_ir(inner[0], allowed_vars)
        r = _clang_expr_to_ir(inner[1], allowed_vars)
        if l is None or r is None:
            return None
        op = u.get("opcode")
        if op == "+":
            return ir_add(l, r)
        if op == "-":
            return ir_sub(l, r)
        if op == "*":
            return ir_mul(l, r)
        if op == "^":
            return ir_xor(l, r)
        if op == "<<":
            return ir_shl(l, r)
        if op == "&":
            return ir_and(l, r)
        if op == "|":
            return ir_or(l, r)
    return None


def _match_clang_affine_for(stmt: Dict[str, Any], known_vars: set[str]) -> Optional[Tuple[str, Dict[str, Any], str, int, int]]:
    """Match `for (i = 0; i < N; ++i) { acc = a * acc + b; }`."""
    if stmt.get("kind") != "ForStmt":
        return None
    inner = stmt.get("inner") or []
    if len(inner) < 5:
        return None
    init_node, _cond_node, inc_node, body_node = inner[0], inner[2], inner[3], inner[4]
    # Extract loop var and count expression from `i < N`
    idx_name: Optional[str] = None
    if init_node.get("kind") == "DeclStmt":
        decls = init_node.get("inner") or []
        if decls and decls[0].get("kind") == "VarDecl":
            idx_name = decls[0].get("name")
            vinit = (decls[0].get("inner") or [None])[0]
            if vinit is None or _int_literal(vinit) != 0:
                return None
    if idx_name is None:
        return None
    cu = _unwrap(_cond_node)
    if cu.get("kind") != "BinaryOperator" or cu.get("opcode") != "<":
        return None
    c_inner = cu.get("inner") or []
    if len(c_inner) != 2 or _declref_name(c_inner[0]) != idx_name:
        return None
    cnt_expr = c_inner[1]
    if inc_node.get("kind") != "UnaryOperator" or inc_node.get("opcode") != "++":
        return None

    # Extract single body statement `acc = a * acc + b`
    stmts = body_node.get("inner") or [] if body_node.get("kind") == "CompoundStmt" else [body_node]
    if len(stmts) != 1:
        return None
    bs = stmts[0]
    if bs.get("kind") != "BinaryOperator" or bs.get("opcode") != "=":
        return None
    b_in = bs.get("inner") or []
    if len(b_in) != 2:
        return None
    acc_name = _declref_name(b_in[0])
    if acc_name is None or acc_name not in known_vars:
        return None
    rhs = _unwrap(b_in[1])
    if rhs.get("kind") != "BinaryOperator" or rhs.get("opcode") != "+":
        return None
    r_in = rhs.get("inner") or []
    if len(r_in) != 2:
        return None
    b_val = _int_literal(r_in[1])
    if b_val is None:
        return None
    mul = _unwrap(r_in[0])
    if mul.get("kind") != "BinaryOperator" or mul.get("opcode") != "*":
        return None
    m_in = mul.get("inner") or []
    if len(m_in) != 2:
        return None
    if _declref_name(m_in[0]) == acc_name:
        a_val = _int_literal(m_in[1])
    elif _declref_name(m_in[1]) == acc_name:
        a_val = _int_literal(m_in[0])
    else:
        return None
    if a_val is None:
        return None
    return idx_name, cnt_expr, acc_name, a_val, b_val


def tap_clang_ast_to_capsule_v3(
    c_src: str,
    fn_name: str,
    *,
    extra_flags: Optional[Sequence[str]] = None,
    dialect: Optional[DialectRegistry] = None,
    mod_prime: int = 0,
    step_budget: int = 1000000000,
) -> ClangTapResult:
    """Parse GNU C source via real `clang -Xclang -ast-dump=json` and emit a sealed `ZcCapsule v3`."""
    reg_dialect = dialect if dialect is not None else load_default_dialects()
    cmd = ["clang", "-x", "c", "-std=gnu11", "-Xclang", "-ast-dump=json", "-fsyntax-only"]
    if extra_flags:
        cmd.extend(extra_flags)
    cmd.append("-")
    src_bytes = c_src.encode("utf-8")
    proc = subprocess.run(cmd, input=src_bytes, capture_output=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"clang AST dump failed ({proc.returncode}):\n{proc.stderr.decode('utf-8', errors='replace')}"
        )
    tu = json.loads(proc.stdout.decode("utf-8"))
    fn_defs: Dict[str, Dict[str, Any]] = {}
    for decl in tu.get("inner", []):
        if decl.get("kind") == "FunctionDecl" and decl.get("name"):
            if any(c.get("kind") == "CompoundStmt" for c in decl.get("inner", [])):
                fn_defs[str(decl["name"])] = decl
    target_fn = fn_defs.get(fn_name)
    if target_fn is None:
        raise ValueError(f"function definition `{fn_name}` not found in Clang AST")

    def _call_name(call_node: Dict[str, Any]) -> Optional[str]:
        c_in = call_node.get("inner") or []
        if not c_in:
            return None
        return _declref_name(c_in[0])

    def _collect_callees(decl: Dict[str, Any], out_order: List[str], seen: set[str]) -> None:
        def walk(n: Any) -> None:
            if isinstance(n, dict):
                if n.get("kind") == "CallExpr":
                    cn = _call_name(n)
                    if cn and cn != "__builtin_expect" and cn in fn_defs and cn != fn_name and cn not in seen:
                        seen.add(cn)
                        _collect_callees(fn_defs[cn], out_order, seen)
                        out_order.append(cn)
                for c in n.get("inner") or []:
                    walk(c)
        walk(decl)

    helper_order: List[str] = []
    _collect_callees(target_fn, helper_order, set())

    link_section = ""
    params: List[Dict[str, Any]] = []
    body_stmt: Optional[Dict[str, Any]] = None
    for child in target_fn.get("inner", []):
        ck = child.get("kind")
        if ck == "SectionAttr":
            link_section = str(child.get("section_name", ""))
        elif ck == "ParmVarDecl":
            params.append(child)
        elif ck == "CompoundStmt":
            body_stmt = child
    if body_stmt is None:
        raise ValueError(f"function `{fn_name}` has no CompoundStmt")

    scalar_params: Dict[str, int] = {}
    mem_map: Dict[str, Tuple[int, bool]] = {}
    restrict_params: List[str] = []
    rw_names: List[str] = []
    ro_names: List[str] = []
    rw_mask = 0
    ro_mask = 0
    ptr_count = 0
    for p in params:
        pname = str(p["name"])
        qt = str((p.get("type") or {}).get("qualType", ""))
        if _is_pointer_qual_type(qt):
            rid = ptr_count
            ptr_count += 1
            is_const = _is_const_ptr_qual_type(qt)
            writable = not is_const
            mem_map[pname] = (rid, writable)
            if writable:
                rw_mask |= 1 << rid
                rw_names.append(pname)
            else:
                ro_mask |= 1 << rid
                ro_names.append(pname)
            if _is_restrict_qual_type(qt):
                restrict_params.append(pname)
        else:
            scalar_params[pname] = len(scalar_params)

    all_ptr_restrict = (ptr_count > 0) and (len(restrict_params) == ptr_count)
    law_mask = LAW_PURE | LAW_ASSOC | LAW_COMM | LAW_DISTRIB | LAW_MONOID
    if all_ptr_restrict:
        law_mask |= LAW_EXCLUSIVE
    req_caps = PERM_ARITH | PERM_FIBER | (PERM_MEM_REGION if ptr_count > 0 else 0)

    b = CapsuleV3Builder(
        param_count=len(scalar_params),
        mem_region_count=ptr_count,
        law_mask=law_mask,
        req_caps=req_caps,
        mod_prime=mod_prime,
        step_budget=step_budget,
        tap_id=TAP_CLANG_AST,
    )
    if all_ptr_restrict:
        b.flags |= FLAG_CLANG_AST_RESTRICT
    if link_section:
        b.set_link_section(link_section)

    silicon_ops: List[AsmMatch] = []
    affine_collapsed = False
    compiled_helpers: Dict[str, Tuple[int, int]] = {}

    def emit_expr(reg: int, node: Dict[str, Any], cur_env: Dict[str, NodeRef]) -> NodeRef:
        u = _unwrap(node)
        k = u.get("kind")
        if k == "CallExpr":
            cn = _call_name(u)
            args = (u.get("inner") or [])[1:]
            if cn == "__builtin_expect" and len(args) >= 1:
                return emit_expr(reg, args[0], cur_env)
            if cn and cn in compiled_helpers:
                hreg, harity = compiled_helpers[cn]
                if harity == 1 and len(args) == 1:
                    arg_ref = emit_expr(reg, args[0], cur_env)
                    return b.add_node(reg, OP_LAMBDA_CALL, lhs=arg_ref, aux=hreg)
                if harity == 2 and len(args) == 2:
                    a0_ref = emit_expr(reg, args[0], cur_env)
                    a1_ref = emit_expr(reg, args[1], cur_env)
                    return b.add_node(reg, OP_LAMBDA_CALL, lhs=a0_ref, rhs=a1_ref, aux=hreg, node_flags=1)
            raise ValueError(f"unsupported Clang CallExpr `{cn}`")
        if mod_prime == 0 and k in ("BinaryOperator",):
            ir = _clang_expr_to_ir(u, set(cur_env.keys()))
            if ir is not None:
                opt, chash, steps = optimize_ir_with_egraph(ir, bitwidth=64, prev_hash=b.egraph_cert_hash)
                if steps > 0:
                    b.record_egraph_cert(chash, steps)
                return emit_ir_term_into_builder(b, reg, opt, cur_env)
        if k == "IntegerLiteral":
            return b.add_node(reg, OP_CONST_I64, imm=int(u["value"], 0))
        if k == "DeclRefExpr":
            nm = (u.get("referencedDecl") or {}).get("name")
            if isinstance(nm, str) and nm in cur_env:
                return cur_env[nm]
            raise ValueError(f"unknown Clang identifier `{nm}`")
        if k == "UnaryOperator":
            op = u.get("opcode")
            sub = (u.get("inner") or [])[0]
            if op == "-":
                z = b.add_node(reg, OP_CONST_I64, imm=0)
                a = emit_expr(reg, sub, cur_env)
                return b.add_node(reg, OP_SUB, lhs=z, rhs=a)
            if op == "~":
                m1 = b.add_node(reg, OP_CONST_I64, imm=-1)
                a = emit_expr(reg, sub, cur_env)
                return b.add_node(reg, OP_XOR, lhs=a, rhs=m1)
            if op == "+":
                return emit_expr(reg, sub, cur_env)
        if k == "ArraySubscriptExpr":
            a_in = u.get("inner") or []
            base_nm = _declref_name(a_in[0])
            if base_nm is None or base_nm not in mem_map:
                raise ValueError(f"unsupported array base `{base_nm}`")
            rid, _w = mem_map[base_nm]
            idx_ref = emit_expr(reg, a_in[1], cur_env)
            return b.add_node(reg, OP_MEM_LOAD, region_id=rid, lhs=idx_ref)
        if k == "StmtExpr":
            cs = (u.get("inner") or [])[0]
            res = emit_stmts(reg, cs.get("inner") or [], cur_env)
            if res is None:
                return b.add_node(reg, OP_CONST_I64, imm=0)
            return res
        if k == "BinaryOperator":
            b_in = u.get("inner") or []
            l = emit_expr(reg, b_in[0], cur_env)
            r = emit_expr(reg, b_in[1], cur_env)
            op = u.get("opcode")
            op_map = {
                "+": OP_ADD,
                "-": OP_SUB,
                "*": OP_MUL,
                "^": OP_XOR,
                "<<": OP_SHL,
                "&": OP_AND,
                "|": OP_OR,
                ">>": OP_SHR,
                "<": OP_CMP_LT,
                "<=": OP_CMP_LE,
                "==": OP_CMP_EQ,
                ">": OP_CMP_GT,
            }
            if op not in op_map:
                raise ValueError(f"unsupported Clang binary operator `{op}`")
            return b.add_node(reg, op_map[op], lhs=l, rhs=r)
        raise ValueError(f"unsupported Clang AST expr kind `{k}`")

    def emit_stmts(reg: int, stmts: Sequence[Dict[str, Any]], cur_env: Dict[str, NodeRef]) -> Optional[NodeRef]:
        nonlocal affine_collapsed
        ret_ref: Optional[NodeRef] = None
        for st in stmts:
            sk = st.get("kind")
            if sk == "CompoundStmt":
                sub_r = emit_stmts(reg, st.get("inner") or [], cur_env)
                if sub_r is not None:
                    ret_ref = sub_r
            elif sk == "DeclStmt":
                for dv in st.get("inner") or []:
                    if dv.get("kind") == "VarDecl":
                        vname = str(dv["name"])
                        inits = dv.get("inner") or []
                        if inits:
                            cur_env[vname] = emit_expr(reg, inits[-1], cur_env)
                        else:
                            cur_env[vname] = b.add_node(reg, OP_CONST_I64, imm=0)
            elif sk == "BinaryOperator" and st.get("opcode") in ("=", "+=", "-=", "*=", "^="):
                b_in = st.get("inner") or []
                lhs_n = _unwrap(b_in[0])
                op_eq = str(st.get("opcode"))
                if lhs_n.get("kind") == "ArraySubscriptExpr":
                    a_in = lhs_n.get("inner") or []
                    base_nm = _declref_name(a_in[0])
                    if base_nm is None or base_nm not in mem_map:
                        raise ValueError(f"unsupported store base `{base_nm}`")
                    rid, writable = mem_map[base_nm]
                    if not writable:
                        raise ValueError(f"write to const region `{base_nm}`")
                    idx_ref = emit_expr(reg, a_in[1], cur_env)
                    val_ref = emit_expr(reg, b_in[1], cur_env)
                    ret_ref = b.add_node(reg, OP_MEM_STORE, region_id=rid, lhs=idx_ref, rhs=val_ref)
                else:
                    vname = _declref_name(lhs_n)
                    if vname is None:
                        raise ValueError("unsupported assignment target in Clang AST")
                    rhs_ref = emit_expr(reg, b_in[1], cur_env)
                    if op_eq == "=":
                        cur_env[vname] = rhs_ref
                    else:
                        bin_op = {"+=": OP_ADD, "-=": OP_SUB, "*=": OP_MUL, "^=": OP_XOR}[op_eq]
                        cur_env[vname] = b.add_node(reg, bin_op, lhs=cur_env[vname], rhs=rhs_ref)
            elif sk == "GCCAsmStmt":
                tmpl, is_vol = _extract_asm_template_from_source(src_bytes, st)
                match = reg_dialect.match_asm_template(tmpl, is_volatile=is_vol, is_goto=False)
                silicon_ops.append(match)
                b.record_silicon_effect(match.effect_mask)
                b.add_node(reg, OP_SILICON_OP, aux=match.effect_mask, imm=match.seal)
            elif sk == "IfStmt":
                i_in = st.get("inner") or []
                cond_node = i_in[0]
                then_node = i_in[1]
                else_node = i_in[2] if len(i_in) > 2 else None
                pred = emit_expr(reg, cond_node, cur_env)
                b.req_caps |= PERM_BRANCH_GAMMA

                then_reg = b.begin_region(REG_GAMMA_THEN, reg, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
                then_env = dict(cur_env)
                t_ret = emit_stmts(then_reg, [then_node], then_env)
                if t_ret is None:
                    changed = [k for k in cur_env if then_env.get(k) != cur_env[k]]
                    t_ret = then_env[changed[0]] if changed else b.add_node(then_reg, OP_CONST_I64, imm=0)
                b.end_region(then_reg, t_ret)

                else_reg = b.begin_region(REG_GAMMA_ELSE, reg, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
                else_env = dict(cur_env)
                e_ret = emit_stmts(else_reg, [else_node], else_env) if else_node is not None else None
                if e_ret is None:
                    changed_e = [k for k in cur_env if else_env.get(k) != cur_env[k]]
                    if changed_e:
                        e_ret = else_env[changed_e[0]]
                    elif any(then_env.get(k) != cur_env[k] for k in cur_env):
                        ck = next(k for k in cur_env if then_env.get(k) != cur_env[k])
                        e_ret = cur_env[ck]
                    else:
                        e_ret = b.add_node(else_reg, OP_CONST_I64, imm=0)
                b.end_region(else_reg, e_ret)

                gamma_ref = b.add_node(reg, OP_GAMMA, lhs=pred, rhs=then_reg, aux=else_reg)
                ret_ref = gamma_ref
                for k in list(cur_env.keys()):
                    if then_env.get(k) != cur_env[k] or else_env.get(k) != cur_env[k]:
                        cur_env[k] = gamma_ref
            elif sk == "ForStmt":
                aff = _match_clang_affine_for(st, set(cur_env.keys()))
                if aff is not None:
                    _idx_nm, cnt_expr, acc_nm, a_val, b_val = aff
                    cnt_ref = emit_expr(reg, cnt_expr, cur_env)
                    b.req_caps |= PERM_LOOP_THETA | PERM_POW_ASSOC
                    b.law_mask |= LAW_ASSOC
                    cur_env[acc_nm] = b.add_node(
                        reg,
                        OP_LOOP_AFFINE_CLOSED,
                        lhs=cnt_ref,
                        rhs=cur_env[acc_nm],
                        imm=pack_affine_ab(a_val, b_val),
                    )
                    affine_collapsed = True
                    continue
                # General bounded for loop -> theta (supports MEM_LOAD & MEM_STORE!)
                f_in = st.get("inner") or []
                init_n, cond_n, body_n = f_in[0], f_in[2], f_in[4]
                idx_nm = str((init_n.get("inner") or [{}])[0]["name"])
                cu = _unwrap(cond_n)
                cnt_ref = emit_expr(reg, (cu.get("inner") or [])[1], cur_env)
                b.req_caps |= PERM_LOOP_THETA
                b_stmts = body_n.get("inner") or [] if body_n.get("kind") == "CompoundStmt" else [body_n]
                # Identify accumulator variable mutated inside the body
                acc_var: Optional[str] = None
                for bs in b_stmts:
                    if bs.get("kind") == "BinaryOperator" and bs.get("opcode") in ("=", "+=", "-=", "*=", "^="):
                        cand = _declref_name((bs.get("inner") or [])[0])
                        if cand and cand in cur_env and cand != idx_nm:
                            acc_var = cand
                if acc_var is not None:
                    body_reg = b.begin_region(
                        REG_THETA_BODY, reg, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask, rank_witness=1
                    )
                    body_env = dict(cur_env)
                    body_env[acc_var] = b.add_node(body_reg, OP_LOOP_ACC)
                    body_env[idx_nm] = b.add_node(body_reg, OP_LOOP_IDX)
                    emit_stmts(body_reg, b_stmts, body_env)
                    b.end_region(body_reg, body_env[acc_var])
                    cur_env[acc_var] = b.add_node(reg, OP_THETA, lhs=cur_env[acc_var], rhs=cnt_ref, aux=body_reg)
                    continue
                raise ValueError("unsupported general ForStmt body in Clang AST tap")
            elif sk == "ReturnStmt":
                r_in = st.get("inner") or []
                ret_ref = emit_expr(reg, r_in[0], cur_env) if r_in else b.add_node(reg, OP_CONST_I64, imm=0)
            elif sk in ("NullStmt", "EmptyDecl"):
                continue
            else:
                raise ValueError(f"unsupported Clang AST stmt kind `{sk}`")
        return ret_ref

    # Pre-compile 1- or 2-arg scalar helpers BEFORE entry lambda so `helper_reg < entry_reg`
    for hname in helper_order:
        hdecl = fn_defs[hname]
        hparams = [c for c in hdecl.get("inner", []) if c.get("kind") == "ParmVarDecl"]
        hbody = next((c for c in hdecl.get("inner", []) if c.get("kind") == "CompoundStmt"), None)
        if len(hparams) not in (1, 2) or hbody is None:
            raise ValueError(f"helper `{hname}` must take 1 or 2 scalar parameters")
        hreg = b.begin_region(REG_LAMBDA, mem_rw_mask=0, mem_ro_mask=0)
        henv: Dict[str, NodeRef] = {
            str(hp["name"]): b.add_node(hreg, OP_PARAM, lhs=hp_idx)
            for hp_idx, hp in enumerate(hparams)
        }
        hret = emit_stmts(hreg, hbody.get("inner") or [], henv)
        if hret is None:
            hret = b.add_node(hreg, OP_CONST_I64, imm=0)
        b.end_region(hreg, hret)
        compiled_helpers[hname] = (hreg, len(hparams))

    root = b.begin_region(REG_LAMBDA, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
    env: Dict[str, NodeRef] = {}
    for pname, pidx in scalar_params.items():
        env[pname] = b.add_node(root, OP_PARAM, lhs=pidx)

    final_ref = emit_stmts(root, body_stmt.get("inner") or [], env)
    if final_ref is None:
        final_ref = b.add_node(root, OP_CONST_I64, imm=0)
    b.end_region(root, final_ref)
    blob = b.finalize(entry_region=root)
    return ClangTapResult(
        capsule_bytes=blob,
        fn_name=fn_name,
        link_section=link_section,
        restrict_params=tuple(restrict_params),
        rw_regions=tuple(rw_names),
        ro_regions=tuple(ro_names),
        silicon_ops=tuple(silicon_ops),
        silicon_effect_mask=b.silicon_effect_mask,
        egraph_steps=b.egraph_steps,
        egraph_cert_hash=b.egraph_cert_hash,
        affine_collapsed=affine_collapsed,
    )
