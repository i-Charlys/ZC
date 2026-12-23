"""Semantic Tap #2: Rust MIR -> Sealed Binary `ZcCapsule v3` (RVSDG).

Uses the real host `rustc --crate-type=lib --emit=mir -o -` output to project Rust's
borrow-checker exclusivity (`&mut [i64]` vs `&[i64]`) 1:1 into `ZcCapsule v3` disjoint
`RegionID`s (`LAW_EXCLUSIVE` + `FLAG_RUST_MIR_PROVEN`).

Honesty note:
  This host ships Fedora `rustc 1.95.0` without `rustc_private`/`rustc_public` dev
  headers. The textual MIR parser populates the clean `RustMirFunction` dataclass so
  `rustc_public` (StableMIR) can drop straight into the exact same ABI without altering
  `ZcCapsule v3`.

Pure Python 3 stdlib only. ZERO floats, ZERO `/`.
"""

from __future__ import annotations

import re
import subprocess
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

from zclang.capsule_v3 import (
    FLAG_RUST_MIR_PROVEN,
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
    OP_LOOP_ACC,
    OP_LOOP_AFFINE_CLOSED,
    OP_LOOP_IDX,
    OP_MEM_LOAD,
    OP_MEM_STORE,
    OP_MUL,
    OP_OR,
    OP_PARAM,
    OP_SHL,
    OP_SHR,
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
    TAP_RUST_MIR,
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


@dataclass(frozen=True)
class RustMirTapResult:
    capsule_bytes: bytes
    fn_name: str
    rw_regions: Tuple[str, ...]
    ro_regions: Tuple[str, ...]
    egraph_steps: int
    egraph_cert_hash: int
    affine_collapsed: bool


@dataclass(frozen=True)
class RustMirFunction:
    name: str
    params: Tuple[Tuple[str, str], ...]  # ((local_id, type_str), ...)
    debug_names: Dict[str, str]
    blocks: Dict[str, List[str]]


def _parse_mir_function(mir_text: str, fn_name: str) -> RustMirFunction:
    lines = mir_text.splitlines()
    sig_re = re.compile(rf"^\s*(?:pub\s+)?fn\s+{re.escape(fn_name)}\(([^)]*)\)")
    start_idx: Optional[int] = None
    params_raw = ""
    for i, ln in enumerate(lines):
        m = sig_re.match(ln)
        if m:
            start_idx = i
            params_raw = m.group(1)
            break
    if start_idx is None:
        raise ValueError(f"Rust MIR function `{fn_name}` not found")

    params: List[Tuple[str, str]] = []
    if params_raw.strip():
        for part in params_raw.split(","):
            part = part.strip()
            if ":" in part:
                lid, ty = part.split(":", 1)
                params.append((lid.strip(), ty.strip()))

    debug_names: Dict[str, str] = {}
    blocks: Dict[str, List[str]] = {}
    cur_bb: Optional[str] = None
    depth = 0
    for ln in lines[start_idx:]:
        depth += ln.count("{") - ln.count("}")
        stripped = ln.strip()
        dm = re.match(r"^debug\s+([A-Za-z0-9_]+)\s*=>\s*(_\d+);", stripped)
        if dm:
            debug_names[dm.group(2)] = dm.group(1)
        bm = re.match(r"^(bb\d+):\s*\{$", stripped)
        if bm:
            cur_bb = bm.group(1)
            blocks[cur_bb] = []
            continue
        if cur_bb is not None:
            if stripped == "}":
                cur_bb = None
            elif stripped:
                blocks[cur_bb].append(stripped)
        if depth == 0 and stripped == "}" and blocks:
            break

    return RustMirFunction(
        name=fn_name,
        params=tuple(params),
        debug_names=debug_names,
        blocks=blocks,
    )


def _bb_num(bb: str) -> int:
    return int(bb[2:]) if bb.startswith("bb") else 0


def _parse_all_mir_functions(mir_text: str) -> Dict[str, RustMirFunction]:
    fns: Dict[str, RustMirFunction] = {}
    sig_re = re.compile(r"^\s*(?:pub\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\(([^)]*)\)")
    for ln in mir_text.splitlines():
        m = sig_re.match(ln)
        if m:
            nm = m.group(1)
            if nm not in fns:
                fns[nm] = _parse_mir_function(mir_text, nm)
    return fns


def _parse_operand(tok: str) -> Tuple[str, str]:
    tok = tok.strip()
    m = re.match(r"^(?:copy|move)\s+(.+)$", tok)
    if m:
        tok = m.group(1).strip()
    cm = re.match(r"^const\s+(-?\d+)(?:_[A-Za-z0-9]+)?$", tok)
    if cm:
        return "const", cm.group(1)
    pm = re.match(r"^(_\d+)\.0$", tok)
    if pm:
        return "tuple0", pm.group(1)
    pm2 = re.match(r"^\((_\d+)\.0:\s*[^)]+\)$", tok)
    if pm2:
        return "tuple0", pm2.group(1)
    if re.match(r"^_\d+$", tok):
        return "local", tok
    return "other", tok


def _sym_eval_block(
    stmts: Sequence[str],
    sym: Dict[str, Any],
    mem_map: Dict[str, Tuple[int, bool]],
    stores: List[Tuple[int, Any, Any]],
) -> Tuple[Optional[str], Optional[Tuple[str, str, str]], Optional[str]]:
    """Symbolically execute a single MIR basic block into algebraic/memory AST tuples.

    Returns `(goto_bb, switch_info, terminator_kind)` where `switch_info` is
    `(cond_local, zero_bb, otherwise_bb)`.
    """
    goto_bb: Optional[str] = None
    switch_info: Optional[Tuple[str, str, str]] = None
    term_kind: Optional[str] = None

    def get_op(tok: str) -> Any:
        kind, val = _parse_operand(tok)
        if kind == "const":
            return ("const", int(val))
        if kind == "tuple0":
            return sym.get(val, ("var", val))
        if kind == "local":
            return sym.get(val, ("var", val))
        raise ValueError(f"unsupported MIR operand `{tok}`")

    for st in stmts:
        if st.startswith("StorageLive") or st.startswith("StorageDead") or st.startswith("FakeRead"):
            continue
        if st.startswith("return;"):
            term_kind = "return"
            break
        am = re.match(r"^assert\(.*?\)\s*->\s*\[success:\s*(bb\d+)", st)
        if am:
            goto_bb = am.group(1)
            break
        gm = re.match(r"^goto\s*->\s*(bb\d+);$", st)
        if gm:
            goto_bb = gm.group(1)
            break
        sm = re.match(
            r"^switchInt\(([^)]+)\)\s*->\s*\[0:\s*(bb\d+),\s*otherwise:\s*(bb\d+)\];$",
            st,
        )
        if sm:
            ckind, cval = _parse_operand(sm.group(1))
            if ckind not in ("local", "tuple0"):
                raise ValueError(f"unsupported switchInt cond `{sm.group(1)}`")
            switch_info = (cval, sm.group(2), sm.group(3))
            break
        # Memory store: `(*_3)[_21] = move _15;`
        stm = re.match(r"^\(\*(_\d+)\)\[([^\]]+)\]\s*=\s*(.+);$", st)
        if stm:
            base_l = stm.group(1)
            if base_l not in mem_map:
                raise ValueError(f"MIR store to unknown memory local `{base_l}`")
            rid, writable = mem_map[base_l]
            if not writable:
                raise ValueError(f"MIR store to immutable ref `{base_l}`")
            idx_e = get_op(stm.group(2))
            val_e = get_op(stm.group(3))
            stores.append((rid, idx_e, val_e))
            continue
        # Assignment
        eq = re.match(r"^(_\d+)\s*=\s*(.+);$", st)
        if not eq:
            continue
        dst, rhs = eq.group(1), eq.group(2).strip()
        if "PtrMetadata(" in rhs or rhs.startswith("&raw ") or rhs.startswith("&"):
            continue
        # Memory load: `copy (*_4)[_18]`
        ldm = re.match(r"^(?:copy|move)\s+\(\*(_\d+)\)\[([^\]]+)\]$", rhs)
        if ldm:
            base_l = ldm.group(1)
            if base_l not in mem_map:
                raise ValueError(f"MIR load from unknown ref `{base_l}`")
            rid, _w = mem_map[base_l]
            sym[dst] = ("load", rid, get_op(ldm.group(2)))
            continue
        # Cast: `copy _6 as usize (IntToInt)`
        cm_cast = re.match(r"^(?:copy|move)\s+(.+?)\s+as\s+[iu](?:size|\d+)\s+\([^)]+\)$", rhs)
        if cm_cast:
            sym[dst] = get_op(cm_cast.group(1))
            continue
        # wrapping_* call: `core::num::<impl i64>::wrapping_mul(move _11, const 3_i64) -> [return: bb3, ...]`
        wm = re.match(
            r"^core::num::<impl [iu]\d+>::wrapping_(add|sub|mul)\(([^,]+),\s*([^)]+)\)\s*->\s*\[return:\s*(bb\d+)",
            rhs,
        )
        if wm:
            op_name = {"add": "add", "sub": "sub", "mul": "mul"}[wm.group(1)]
            sym[dst] = (op_name, get_op(wm.group(2)), get_op(wm.group(3)))
            goto_bb = wm.group(4)
            break
        # 1- or 2-arg helper function call: `mix_key(move _x[, move _y]) -> [return: bbN, ...]`
        fcm = re.match(r"^([A-Za-z_][A-Za-z0-9_:]*)\(([^,)]+)(?:,\s*([^,)]+))?\)\s*->\s*\[return:\s*(bb\d+)", rhs)
        if fcm and not fcm.group(1).startswith("core::"):
            if fcm.group(3) is not None:
                sym[dst] = ("call2", fcm.group(1), get_op(fcm.group(2)), get_op(fcm.group(3)))
            else:
                sym[dst] = ("call", fcm.group(1), get_op(fcm.group(2)))
            goto_bb = fcm.group(4)
            break
        # Binary ops (incl. overflow-checked)
        bm = re.match(
            r"^(Add|Sub|Mul|BitXor|BitAnd|BitOr|Shl|Shr|Lt|Le|Eq|Gt)(?:WithOverflow)?\(([^,]+),\s*([^)]+)\)$",
            rhs,
        )
        if bm:
            bmap = {
                "Add": "add",
                "Sub": "sub",
                "Mul": "mul",
                "BitXor": "xor",
                "BitAnd": "and",
                "BitOr": "or",
                "Shl": "shl",
                "Shr": "shr",
                "Lt": "lt",
                "Le": "le",
                "Eq": "eq",
                "Gt": "gt",
            }
            sym[dst] = (bmap[bm.group(1)], get_op(bm.group(2)), get_op(bm.group(3)))
            continue
        # Simple copy/move/const/tuple0
        sym[dst] = get_op(rhs)

    return goto_bb, switch_info, term_kind


def _sym_to_ir(expr: Any, allowed_vars: set[str]) -> Optional[IRTerm]:
    tag = expr[0]
    if tag == "const":
        return ir_const(int(expr[1]))
    if tag == "var":
        return ir_var(expr[1]) if expr[1] in allowed_vars else None
    if tag in ("add", "sub", "mul", "xor", "and", "or", "shl"):
        l = _sym_to_ir(expr[1], allowed_vars)
        r = _sym_to_ir(expr[2], allowed_vars)
        if l is None or r is None:
            return None
        fn_map = {
            "add": ir_add,
            "sub": ir_sub,
            "mul": ir_mul,
            "xor": ir_xor,
            "and": ir_and,
            "or": ir_or,
            "shl": ir_shl,
        }
        return fn_map[tag](l, r)
    return None


def _match_sym_affine(expr: Any, acc_local: str) -> Optional[Tuple[int, int]]:
    """Match `('add', ('mul', acc, const a), const b)` or symmetric."""
    if not (isinstance(expr, tuple) and expr[0] == "add"):
        return None
    l, r = expr[1], expr[2]
    if not (isinstance(r, tuple) and r[0] == "const"):
        return None
    b_val = int(r[1])
    if not (isinstance(l, tuple) and l[0] == "mul"):
        return None
    ml, mr = l[1], l[2]
    if ml == ("var", acc_local) and isinstance(mr, tuple) and mr[0] == "const":
        return int(mr[1]), b_val
    if mr == ("var", acc_local) and isinstance(ml, tuple) and ml[0] == "const":
        return int(ml[1]), b_val
    return None


def _collect_linear_chain(
    mir: RustMirFunction,
    start_bb: str,
    stop_bbs: set[str],
    initial_sym: Dict[str, Any],
    mem_map: Dict[str, Tuple[int, bool]],
) -> Tuple[Dict[str, Any], List[Tuple[int, Any, Any]], Optional[str], Optional[Tuple[str, str, str]], Optional[str]]:
    sym = dict(initial_sym)
    stores: List[Tuple[int, Any, Any]] = []
    cur = start_bb
    visited: set[str] = set()
    while cur not in stop_bbs and cur not in visited:
        visited.add(cur)
        g, sw, tk = _sym_eval_block(mir.blocks[cur], sym, mem_map, stores)
        if sw is not None:
            return sym, stores, None, sw, None
        if tk == "return":
            return sym, stores, None, None, "return"
        if g is None:
            return sym, stores, None, None, None
        cur = g
    return sym, stores, cur, None, None


def tap_rust_mir_to_capsule_v3(
    rust_src: str,
    fn_name: str,
    *,
    mod_prime: int = 0,
    step_budget: int = 1000000000,
) -> RustMirTapResult:
    """Compile Rust source via real `rustc --emit=mir` and emit a sealed `ZcCapsule v3`."""
    proc = subprocess.run(
        ["rustc", "--crate-type=lib", "--emit=mir", "-o", "-", "-"],
        input=rust_src.encode("utf-8"),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"rustc MIR emit failed ({proc.returncode}):\n{proc.stderr.decode('utf-8', errors='replace')}"
        )
    mir_text = proc.stdout.decode("utf-8")
    all_fns = _parse_all_mir_functions(mir_text)
    if fn_name not in all_fns:
        raise ValueError(f"Rust MIR function `{fn_name}` not found")
    mir = all_fns[fn_name]

    def _find_mir_callees(fn_obj: RustMirFunction, out_order: List[str], seen: set[str]) -> None:
        call_re = re.compile(r"=\s*([A-Za-z_][A-Za-z0-9_]*)\([^)]+\)\s*->\s*\[return:")
        for bstmts in fn_obj.blocks.values():
            for st in bstmts:
                cm = call_re.search(st)
                if cm:
                    cn = cm.group(1)
                    if cn in all_fns and cn != fn_name and cn not in seen:
                        seen.add(cn)
                        _find_mir_callees(all_fns[cn], out_order, seen)
                        out_order.append(cn)

    helper_order: List[str] = []
    _find_mir_callees(mir, helper_order, set())

    scalar_params: Dict[str, int] = {}
    mem_map: Dict[str, Tuple[int, bool]] = {}
    rw_names: List[str] = []
    ro_names: List[str] = []
    rw_mask = 0
    ro_mask = 0
    ptr_count = 0
    for lid, ty in mir.params:
        nice = mir.debug_names.get(lid, lid)
        if ty.startswith("&mut "):
            rid = ptr_count
            ptr_count += 1
            mem_map[lid] = (rid, True)
            rw_mask |= 1 << rid
            rw_names.append(nice)
        elif ty.startswith("&"):
            rid = ptr_count
            ptr_count += 1
            mem_map[lid] = (rid, False)
            ro_mask |= 1 << rid
            ro_names.append(nice)
        else:
            scalar_params[lid] = len(scalar_params)

    law_mask = LAW_PURE | LAW_ASSOC | LAW_COMM | LAW_DISTRIB | LAW_MONOID | LAW_EXCLUSIVE
    req_caps = PERM_ARITH | PERM_FIBER | (PERM_MEM_REGION if ptr_count > 0 else 0)
    b = CapsuleV3Builder(
        param_count=len(scalar_params),
        mem_region_count=ptr_count,
        law_mask=law_mask,
        req_caps=req_caps,
        mod_prime=mod_prime,
        step_budget=step_budget,
        tap_id=TAP_RUST_MIR,
    )
    b.flags |= FLAG_RUST_MIR_PROVEN

    affine_collapsed = False
    compiled_helpers: Dict[str, Tuple[int, int]] = {}

    def emit_sym(reg: int, expr: Any, cur_env: Dict[str, NodeRef]) -> NodeRef:
        if mod_prime == 0:
            ir = _sym_to_ir(expr, set(cur_env.keys()))
            if ir is not None and expr[0] not in ("const", "var"):
                opt, chash, steps = optimize_ir_with_egraph(ir, bitwidth=64, prev_hash=b.egraph_cert_hash)
                if steps > 0:
                    b.record_egraph_cert(chash, steps)
                return emit_ir_term_into_builder(b, reg, opt, cur_env)
        tag = expr[0]
        if tag == "const":
            return b.add_node(reg, OP_CONST_I64, imm=int(expr[1]))
        if tag == "var":
            if expr[1] not in cur_env:
                raise ValueError(f"unresolved MIR local `{expr[1]}`")
            return cur_env[expr[1]]
        if tag == "load":
            idx_r = emit_sym(reg, expr[2], cur_env)
            return b.add_node(reg, OP_MEM_LOAD, region_id=int(expr[1]), lhs=idx_r)
        if tag == "call":
            cname = str(expr[1])
            if cname not in compiled_helpers:
                raise ValueError(f"unresolved Rust MIR helper `{cname}`")
            hreg, harity = compiled_helpers[cname]
            if harity != 1:
                raise ValueError(f"Rust MIR helper `{cname}` expects {harity} args, got 1")
            arg_r = emit_sym(reg, expr[2], cur_env)
            return b.add_node(reg, OP_LAMBDA_CALL, lhs=arg_r, aux=hreg)
        if tag == "call2":
            cname = str(expr[1])
            if cname not in compiled_helpers:
                raise ValueError(f"unresolved Rust MIR helper `{cname}`")
            hreg, harity = compiled_helpers[cname]
            if harity != 2:
                raise ValueError(f"Rust MIR helper `{cname}` expects {harity} args, got 2")
            a0_r = emit_sym(reg, expr[2], cur_env)
            a1_r = emit_sym(reg, expr[3], cur_env)
            return b.add_node(reg, OP_LAMBDA_CALL, lhs=a0_r, rhs=a1_r, aux=hreg, node_flags=1)
        op_map = {
            "add": OP_ADD,
            "sub": OP_SUB,
            "mul": OP_MUL,
            "xor": OP_XOR,
            "and": OP_AND,
            "or": OP_OR,
            "shl": OP_SHL,
            "shr": OP_SHR,
            "lt": OP_CMP_LT,
            "le": OP_CMP_LE,
            "eq": OP_CMP_EQ,
            "gt": OP_CMP_GT,
        }
        if tag in op_map:
            l = emit_sym(reg, expr[1], cur_env)
            r = emit_sym(reg, expr[2], cur_env)
            return b.add_node(reg, op_map[tag], lhs=l, rhs=r)
        raise ValueError(f"unsupported MIR symbolic expr `{tag}`")

    # Pre-compile 1- or 2-arg scalar helpers BEFORE entry lambda so `helper_reg < entry_reg`
    for hname in helper_order:
        hmir = all_fns[hname]
        if len(hmir.params) not in (1, 2):
            raise ValueError(f"Rust helper `{hname}` must take 1 or 2 scalar parameters")
        hreg = b.begin_region(REG_LAMBDA, mem_rw_mask=0, mem_ro_mask=0)
        henv: Dict[str, NodeRef] = {}
        hsym: Dict[str, Any] = {}
        for hp_idx, (hlid, _hty) in enumerate(hmir.params):
            henv[hlid] = b.add_node(hreg, OP_PARAM, lhs=hp_idx)
            hsym[hlid] = ("var", hlid)
        hs, _hstores, _hn, _hsw, htk = _collect_linear_chain(hmir, "bb0", set(), hsym, {})
        if htk != "return":
            raise ValueError(f"Rust helper `{hname}` must be single-path straight-line")
        b.end_region(hreg, emit_sym(hreg, hs["_0"], henv))
        compiled_helpers[hname] = (hreg, len(hmir.params))

    root = b.begin_region(REG_LAMBDA, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
    env: Dict[str, NodeRef] = {}
    for lid, pidx in scalar_params.items():
        env[lid] = b.add_node(root, OP_PARAM, lhs=pidx)

    # Walk structured MIR regions from bb0
    sym_state: Dict[str, Any] = {lid: ("var", lid) for lid in scalar_params}
    cur_bb = "bb0"
    visited_outer: set[str] = set()
    final_ref: Optional[NodeRef] = None

    while cur_bb is not None and cur_bb not in visited_outer:
        visited_outer.add(cur_bb)
        pre_stores: List[Tuple[int, Any, Any]] = []
        g, sw, tk = _sym_eval_block(mir.blocks[cur_bb], sym_state, mem_map, pre_stores)
        for rid, idx_e, val_e in pre_stores:
            b.add_node(root, OP_MEM_STORE, region_id=rid, lhs=emit_sym(root, idx_e, env), rhs=emit_sym(root, val_e, env))
        if tk == "return":
            final_ref = emit_sym(root, sym_state["_0"], env)
            break
        if sw is None:
            cur_bb = g
            continue

        cond_l, zero_bb, oth_bb = sw
        cond_expr = sym_state[cond_l]
        # Detect loop header: `oth_bb` leads back to `cur_bb`
        probe_sym = {k: ("var", k) for k in sym_state}
        _b_sym, b_stores, back_bb, b_sw, _b_tk = _collect_linear_chain(
            mir, oth_bb, {cur_bb, zero_bb}, probe_sym, mem_map
        )
        if back_bb == cur_bb and b_sw is None:
            # Structured loop! Match `cond_expr == ('lt', idx_expr, count_expr)`
            if cond_expr[0] != "lt":
                raise ValueError(f"unsupported MIR loop predicate `{cond_expr}`")
            # Identify counter & accumulator locals updated inside loop body
            updated = {
                k: v for k, v in _b_sym.items()
                if k in sym_state and v != ("var", k) and isinstance(v, tuple)
            }
            cnt_var_candidates = [
                k for k, v in updated.items()
                if v == ("add", ("var", k), ("const", 1))
            ]
            if not cnt_var_candidates:
                raise ValueError("unable to identify MIR loop induction counter")
            idx_local = cnt_var_candidates[0]
            acc_candidates = [k for k in updated if k != idx_local and sym_state[k][0] != "lt"]
            # Prefer debug-named accumulator
            acc_candidates.sort(key=lambda k: (0 if k in mir.debug_names else 1, k))
            if not acc_candidates:
                raise ValueError("unable to identify MIR loop accumulator")
            acc_local = acc_candidates[0]
            count_expr = cond_expr[2]
            cnt_ref = emit_sym(root, count_expr, env)
            init_ref = emit_sym(root, sym_state[acc_local], env)
            b.req_caps |= PERM_LOOP_THETA

            aff = _match_sym_affine(_b_sym[acc_local], acc_local) if not b_stores else None
            if aff is not None:
                a_val, b_val = aff
                b.req_caps |= PERM_POW_ASSOC
                b.law_mask |= LAW_ASSOC
                res_ref = b.add_node(
                    root,
                    OP_LOOP_AFFINE_CLOSED,
                    lhs=cnt_ref,
                    rhs=init_ref,
                    imm=pack_affine_ab(a_val, b_val),
                )
                affine_collapsed = True
            else:
                # Hoist immutable loop-invariant locals (e.g. `seed = mix_key(x)`) into `root` once
                for k, v in list(sym_state.items()):
                    if k not in env and k != acc_local and k != idx_local and k in mir.debug_names:
                        if isinstance(v, tuple) and v[0] != "lt":
                            env[k] = emit_sym(root, v, env)
                            sym_state[k] = ("var", k)
                body_reg = b.begin_region(
                    REG_THETA_BODY, root, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask, rank_witness=1
                )
                body_env = dict(env)
                body_env[acc_local] = b.add_node(body_reg, OP_LOOP_ACC)
                body_env[idx_local] = b.add_node(body_reg, OP_LOOP_IDX)
                for rid, idx_e, val_e in b_stores:
                    b.add_node(
                        body_reg,
                        OP_MEM_STORE,
                        region_id=rid,
                        lhs=emit_sym(body_reg, idx_e, body_env),
                        rhs=emit_sym(body_reg, val_e, body_env),
                    )
                next_acc = emit_sym(body_reg, _b_sym[acc_local], body_env)
                b.end_region(body_reg, next_acc)
                res_ref = b.add_node(root, OP_THETA, lhs=init_ref, rhs=cnt_ref, aux=body_reg)

            env[acc_local] = res_ref
            sym_state[acc_local] = ("var", acc_local)
            cur_bb = zero_bb
            continue

        # Otherwise diamond `if/else` -> OP_GAMMA
        # Flush existing materialized locals so branches reference live parent nodes
        branch_init_sym = {k: ("var", k) for k in env}
        for k, v in sym_state.items():
            if k not in branch_init_sym and k not in mem_map:
                branch_init_sym[k] = v
        pred_ref = emit_sym(root, cond_expr, env)
        b.req_caps |= PERM_BRANCH_GAMMA

        # Find merge block (largest bb reached by both arms or `return` arms)
        t_sym, t_stores, t_next, _t_sw, t_tk = _collect_linear_chain(mir, oth_bb, set(), branch_init_sym, mem_map)
        e_sym, e_stores, e_next, _e_sw, e_tk = _collect_linear_chain(mir, zero_bb, set(), branch_init_sym, mem_map)
        if t_tk == "return" and e_tk == "return":
            then_reg = b.begin_region(REG_GAMMA_THEN, root, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
            for rid, idx_e, val_e in t_stores:
                b.add_node(then_reg, OP_MEM_STORE, region_id=rid, lhs=emit_sym(then_reg, idx_e, env), rhs=emit_sym(then_reg, val_e, env))
            b.end_region(then_reg, emit_sym(then_reg, t_sym["_0"], env))

            else_reg = b.begin_region(REG_GAMMA_ELSE, root, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
            for rid, idx_e, val_e in e_stores:
                b.add_node(else_reg, OP_MEM_STORE, region_id=rid, lhs=emit_sym(else_reg, idx_e, env), rhs=emit_sym(else_reg, val_e, env))
            b.end_region(else_reg, emit_sym(else_reg, e_sym["_0"], env))

            final_ref = b.add_node(root, OP_GAMMA, lhs=pred_ref, rhs=then_reg, aux=else_reg)
            break

        # Find single join bb via shorter-stop re-collection (e.g. `bb12`)
        join_candidates = sorted(
            [bb for bb in mir.blocks if _bb_num(bb) > max(_bb_num(oth_bb), _bb_num(zero_bb))],
            key=_bb_num,
        )
        join_bb = join_candidates[-1] if join_candidates else (t_next or e_next)
        if join_bb is None:
            raise ValueError("cannot determine MIR gamma join block")
        t_sym, t_stores, _tn, _ts, _tt = _collect_linear_chain(mir, oth_bb, {join_bb}, branch_init_sym, mem_map)
        e_sym, e_stores, _en, _es, _et = _collect_linear_chain(mir, zero_bb, {join_bb}, branch_init_sym, mem_map)

        then_reg = b.begin_region(REG_GAMMA_THEN, root, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
        for rid, idx_e, val_e in t_stores:
            b.add_node(then_reg, OP_MEM_STORE, region_id=rid, lhs=emit_sym(then_reg, idx_e, env), rhs=emit_sym(then_reg, val_e, env))
        b.end_region(then_reg, emit_sym(then_reg, t_sym["_0"], env))

        else_reg = b.begin_region(REG_GAMMA_ELSE, root, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
        for rid, idx_e, val_e in e_stores:
            b.add_node(else_reg, OP_MEM_STORE, region_id=rid, lhs=emit_sym(else_reg, idx_e, env), rhs=emit_sym(else_reg, val_e, env))
        b.end_region(else_reg, emit_sym(else_reg, e_sym["_0"], env))

        gamma_ref = b.add_node(root, OP_GAMMA, lhs=pred_ref, rhs=then_reg, aux=else_reg)
        env["_0"] = gamma_ref
        sym_state["_0"] = ("var", "_0")
        cur_bb = join_bb

    if final_ref is None:
        raise ValueError(f"Rust MIR tap did not reach `return` in `{fn_name}`")
    b.end_region(root, final_ref)
    blob = b.finalize(entry_region=root)
    return RustMirTapResult(
        capsule_bytes=blob,
        fn_name=fn_name,
        rw_regions=tuple(rw_names),
        ro_regions=tuple(ro_names),
        egraph_steps=b.egraph_steps,
        egraph_cert_hash=b.egraph_cert_hash,
        affine_collapsed=affine_collapsed,
    )
