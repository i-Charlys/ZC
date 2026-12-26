"""Human- & Machine-Friendly Introspection Oracle (`zc inspect-fn`, `zc query`).

Pure Python 3 stdlib only. Zero floating-point arithmetic.
Gives humans and AI agents instant, deterministic answers without grep loops or guessing
emitted C11 ABI signatures:

  - `zc inspect-fn <file.zc> <fn_name> [--json]`
      Shows ZC signature, exact emitted C11 symbol & prototype (including whether
      `ZcRtEnv *` was elided), callers/callees, contracts, and AARA stack bounds.

  - `zc query <file.zc> <spec> [--json]`
      Supported queries:
        symbols         All top-level declarations with line span & visibility
        callers:<name>  Every function calling `<name>` (with line numbers)
        callees:<name>  Every function/builtin called by `<name>`
        layout:<Struct> Exact field types & layout kind (auto/soa/packed/extern/linear)
        effects         Per-function summary: env-elided, raw{}, #[deterministic], contracts
        debt            Collect `// shortcut: <limit>, <when to upgrade>` markers
        similar:<term>  Search local & stdlib functions to reuse before writing new code

  - `zc lean <file.zc> [--level=lite|full|ultra] [--json]`
      Ponytail-style anti-bloat audit (trivial wrappers, dead private fns,
      non-trivial fns without checks, shortcuts missing triggers, single-caller helpers).
"""

from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from zclang.aara_verifier import verify_aara_bounds
from zclang.ast import (
    BinExpr,
    Block,
    CImportDecl,
    CSourceDecl,
    CallExpr,
    ConstDef,
    ContractDecl,
    DeferStmt,
    EnumDef,
    Expr,
    ExprStmt,
    ExternBlock,
    FieldExpr,
    FlagsDef,
    FnDef,
    ForEachStmt,
    ForStmt,
    GhostStmt,
    IdentExpr,
    IfExpr,
    ImplBlock,
    IncrementalViewDef,
    LetStmt,
    LitExpr,
    MatchExpr,
    ParForStmt,
    PhaseDef,
    SwarmInteractDef,
    SwarmWireDef,
    Program,
    RawBlockExpr,
    ReturnStmt,
    Stmt,
    StructDef,
    TableDef,
    UnaryExpr,
    WhileStmt,
)
from zclang.codegen_c11 import emit_c11
from zclang.comptime import expand_imports_cimports_and_comptime, resolve_target_info
from zclang.contract_verifier import verify_contracts
from zclang.errors import ZcError
from zclang.monomorphize import monomorphize_program
from zclang.parser import parse_source
from zclang.qtt_regions import analyze_qtt_regions
from zclang.storage_coloring import analyze_storage_coloring
from zclang.typecheck import check_program


def _walk_calls_in_expr(expr: Optional[Expr], out: List[Tuple[str, int]]) -> None:
    if expr is None:
        return
    if isinstance(expr, CallExpr):
        if isinstance(expr.callee, IdentExpr):
            out.append((expr.callee.name, expr.span.start_line))
        elif isinstance(expr.callee, FieldExpr):
            out.append((expr.callee.field, expr.span.start_line))
            _walk_calls_in_expr(expr.callee.target, out)
        else:
            _walk_calls_in_expr(expr.callee, out)
        for a in expr.args:
            _walk_calls_in_expr(a, out)
        return
    if isinstance(expr, Block):
        _walk_calls_in_block(expr, out)
        return
    if isinstance(expr, IfExpr):
        _walk_calls_in_expr(expr.cond, out)
        _walk_calls_in_block(expr.then_block, out)
        if expr.else_branch is not None:
            _walk_calls_in_expr(expr.else_branch, out)
        return
    if isinstance(expr, MatchExpr):
        _walk_calls_in_expr(expr.scrutinee, out)
        for arm in expr.arms:
            _walk_calls_in_expr(arm.body, out)
        return
    if isinstance(expr, RawBlockExpr):
        _walk_calls_in_block(expr.body, out)
        return
    # Generic attribute walk for nested Expr children
    for attr in ("left", "right", "operand", "target", "expr", "value", "start", "end", "cond", "then_expr", "else_expr", "index"):
        ch = getattr(expr, attr, None)
        if isinstance(ch, Expr):
            _walk_calls_in_expr(ch, out)
    for attr in ("elems", "operands"):
        seq = getattr(expr, attr, None)
        if isinstance(seq, tuple):
            for item in seq:
                if isinstance(item, Expr):
                    _walk_calls_in_expr(item, out)


def _walk_calls_in_block(blk: Optional[Block], out: List[Tuple[str, int]]) -> None:
    if blk is None:
        return
    for st in blk.stmts:
        _walk_calls_in_stmt(st, out)
    _walk_calls_in_expr(blk.tail_expr, out)


def _walk_calls_in_stmt(stmt: Stmt, out: List[Tuple[str, int]]) -> None:
    if isinstance(stmt, LetStmt):
        _walk_calls_in_expr(stmt.init, out)
    elif isinstance(stmt, ReturnStmt):
        _walk_calls_in_expr(stmt.value, out)
    elif isinstance(stmt, ExprStmt):
        _walk_calls_in_expr(stmt.expr, out)
    elif isinstance(stmt, (ForStmt, ForEachStmt, WhileStmt, ParForStmt, DeferStmt, GhostStmt)):
        _walk_calls_in_block(stmt.body, out)
        for attr in ("start", "end", "cond", "iter_expr"):
            ch = getattr(stmt, attr, None)
            if isinstance(ch, Expr):
                _walk_calls_in_expr(ch, out)
    else:
        for attr in ("target", "value"):
            ch = getattr(stmt, attr, None)
            if isinstance(ch, Expr):
                _walk_calls_in_expr(ch, out)


def _has_raw_block(node: Any) -> bool:
    if node is None:
        return False
    if isinstance(node, RawBlockExpr):
        return True
    if isinstance(node, (list, tuple)):
        return any(_has_raw_block(item) for item in node)
    if isinstance(node, dict):
        return any(_has_raw_block(v) for v in node.values())
    if dataclasses.is_dataclass(node) and not isinstance(node, type):
        for f in dataclasses.fields(node):
            if f.name == "span":
                continue
            if _has_raw_block(getattr(node, f.name)):
                return True
    return False


def _eval_const_bool_or_int(expr: Any) -> Any:
    """Evaluate simple constant boolean/integer expressions for vacuous precondition detection."""
    if isinstance(expr, LitExpr):
        if expr.kind == "bool":
            return bool(expr.value)
        if expr.kind == "int":
            return int(expr.value)
        return None
    if isinstance(expr, UnaryExpr):
        v = _eval_const_bool_or_int(expr.operand)
        if expr.op == "!" and isinstance(v, bool):
            return not v
        if expr.op == "-" and isinstance(v, int) and not isinstance(v, bool):
            return -v
        return None
    if isinstance(expr, BinExpr):
        lv = _eval_const_bool_or_int(expr.left)
        rv = _eval_const_bool_or_int(expr.right)
        if expr.op == "&&":
            if lv is False or rv is False:
                return False
            if lv is True and rv is True:
                return True
            return None
        if expr.op == "||":
            if lv is True or rv is True:
                return True
            if lv is False and rv is False:
                return False
            return None
        if isinstance(lv, int) and not isinstance(lv, bool) and isinstance(rv, int) and not isinstance(rv, bool):
            if expr.op == "==":
                return lv == rv
            if expr.op == "!=":
                return lv != rv
            if expr.op == "<":
                return lv < rv
            if expr.op == "<=":
                return lv <= rv
            if expr.op == ">":
                return lv > rv
            if expr.op == ">=":
                return lv >= rv
            if expr.op == "+":
                return lv + rv
            if expr.op == "-":
                return lv - rv
            if expr.op == "*":
                return lv * rv
        if isinstance(lv, bool) and isinstance(rv, bool):
            if expr.op == "==":
                return lv == rv
            if expr.op == "!=":
                return lv != rv
    return None


def _flatten_conjuncts(expr: Any, out: List[Any]) -> None:
    if isinstance(expr, BinExpr) and expr.op == "&&":
        _flatten_conjuncts(expr.left, out)
        _flatten_conjuncts(expr.right, out)
    else:
        out.append(expr)


def _find_vacuous_preconditions(parsed: Program) -> List[Dict[str, Any]]:
    """Detect vacuously false or contradictory constant `requires(...)` clauses."""
    vacuous: List[Dict[str, Any]] = []

    def _check_fn(fn: FnDef, display_name: str) -> None:
        if not fn.requires:
            return
        conjuncts: List[Any] = []
        for req in fn.requires:
            _flatten_conjuncts(req, conjuncts)

        bounds: Dict[str, List[Optional[int]]] = {}
        neqs: Dict[str, Set[int]] = {}
        bool_vals: Dict[str, bool] = {}

        for c in conjuncts:
            cv = _eval_const_bool_or_int(c)
            if cv is False:
                vacuous.append({
                    "fn": display_name,
                    "line": getattr(c, "span", fn.span).start_line,
                    "reason": "requires clause evaluates to constant `false`",
                })
                return
            if isinstance(c, IdentExpr):
                if bool_vals.get(c.name) is False:
                    vacuous.append({
                        "fn": display_name,
                        "line": c.span.start_line,
                        "reason": f"contradictory requires clauses on `{c.name}`",
                    })
                    return
                bool_vals[c.name] = True
            elif isinstance(c, UnaryExpr) and c.op == "!" and isinstance(c.operand, IdentExpr):
                nm = c.operand.name
                if bool_vals.get(nm) is True:
                    vacuous.append({
                        "fn": display_name,
                        "line": c.span.start_line,
                        "reason": f"contradictory requires clauses on `{nm}`",
                    })
                    return
                bool_vals[nm] = False
            elif isinstance(c, BinExpr) and c.op in ("<", "<=", ">", ">=", "==", "!="):
                var_name: Optional[str] = None
                const_val: Optional[int] = None
                op = c.op
                rv = _eval_const_bool_or_int(c.right)
                lv = _eval_const_bool_or_int(c.left)
                if isinstance(c.left, IdentExpr) and isinstance(rv, int) and not isinstance(rv, bool):
                    var_name = c.left.name
                    const_val = rv
                elif isinstance(c.right, IdentExpr) and isinstance(lv, int) and not isinstance(lv, bool):
                    var_name = c.right.name
                    const_val = lv
                    flip = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==", "!=": "!="}
                    op = flip[op]
                if var_name is not None and const_val is not None:
                    b = bounds.setdefault(var_name, [None, None])
                    if op == ">":
                        lo_new = const_val + 1
                        b[0] = lo_new if b[0] is None else max(b[0], lo_new)
                    elif op == ">=":
                        b[0] = const_val if b[0] is None else max(b[0], const_val)
                    elif op == "<":
                        hi_new = const_val - 1
                        b[1] = hi_new if b[1] is None else min(b[1], hi_new)
                    elif op == "<=":
                        b[1] = const_val if b[1] is None else min(b[1], const_val)
                    elif op == "==":
                        b[0] = const_val if b[0] is None else max(b[0], const_val)
                        b[1] = const_val if b[1] is None else min(b[1], const_val)
                    elif op == "!=":
                        neqs.setdefault(var_name, set()).add(const_val)

        for vname, (lo, hi) in bounds.items():
            if lo is not None and hi is not None:
                if lo > hi:
                    vacuous.append({
                        "fn": display_name,
                        "line": fn.span.start_line,
                        "reason": f"contradictory requires bounds on `{vname}` ({lo} <= {vname} <= {hi})",
                    })
                    return
                if lo == hi and lo in neqs.get(vname, set()):
                    vacuous.append({
                        "fn": display_name,
                        "line": fn.span.start_line,
                        "reason": f"contradictory requires constraints `{vname} == {lo}` and `{vname} != {lo}`",
                    })
                    return

    for item in parsed.items:
        if isinstance(item, FnDef):
            _check_fn(item, item.name)
        elif isinstance(item, ImplBlock):
            for m in item.methods:
                _check_fn(m, f"{item.target_name}.{m.name}")
    return vacuous


_SHORTCUT_RE = re.compile(r"//\s*shortcut\s*:\s*(.+)$", re.IGNORECASE)
_STDLIB_FN_RE = re.compile(r"^\s*(pub\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)(?:\s*->\s*([^\s{]+))?", re.MULTILINE)


def _scan_shortcuts(path: Path) -> List[Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []
    source = path.read_text(encoding="utf-8")
    for idx, line in enumerate(source.splitlines(), start=1):
        m = _SHORTCUT_RE.search(line)
        if not m:
            continue
        body = m.group(1).strip()
        if "," in body:
            limit, trigger = body.split(",", 1)
            limit = limit.strip()
            trigger = trigger.strip()
        else:
            limit = body
            trigger = ""
        rows.append({
            "line": idx,
            "limit": limit,
            "trigger": trigger,
            "missing_trigger": not bool(trigger),
        })
    return rows


def _is_nontrivial_node(node: Any) -> bool:
    if isinstance(node, (IfExpr, MatchExpr, ForStmt, ForEachStmt, WhileStmt, ParForStmt, RawBlockExpr)):
        return True
    if isinstance(node, Block):
        return any(_is_nontrivial_node(s) for s in node.stmts) or _is_nontrivial_node(node.tail_expr)
    if isinstance(node, LetStmt):
        return _is_nontrivial_node(node.init)
    if isinstance(node, ReturnStmt):
        return _is_nontrivial_node(node.value)
    if isinstance(node, ExprStmt):
        return _is_nontrivial_node(node.expr)
    if isinstance(node, DeferStmt):
        return _is_nontrivial_node(node.body)
    return False


def _is_trivial_wrapper(fn: FnDef) -> Optional[str]:
    blk = fn.body
    if blk is None:
        return None
    call: Optional[CallExpr] = None
    if not blk.stmts and isinstance(blk.tail_expr, CallExpr):
        call = blk.tail_expr
    elif len(blk.stmts) == 1 and blk.tail_expr is None:
        st = blk.stmts[0]
        if isinstance(st, ReturnStmt) and isinstance(st.value, CallExpr):
            call = st.value
        elif isinstance(st, ExprStmt) and isinstance(st.expr, CallExpr):
            call = st.expr
    if call is None or not isinstance(call.callee, IdentExpr):
        return None
    target = call.callee.name
    if target == fn.name:
        return None
    if len(call.args) != len(fn.params):
        return None
    for p, a in zip(fn.params, call.args):
        if not isinstance(a, IdentExpr) or a.name != p.name:
            return None
    return target


def _similarity_score(term_low: str, term_tokens: Set[str], name: str, sig: str) -> int:
    name_low = name.lower()
    if name_low == term_low:
        return 100
    if name_low.startswith(term_low):
        return 80
    score = 0
    if term_low in name_low:
        score = max(score, 60)
    elif term_low in sig.lower():
        score = max(score, 35)
    name_tokens = {t for t in re.split(r"[^a-z0-9]+", name_low) if t}
    overlap = len(term_tokens & name_tokens)
    if overlap:
        score = max(score, 20 * overlap)
    return score


def _find_similar_fns(path: Path, prog: Program, tc: Any, term: str) -> List[Dict[str, Any]]:
    term_low = term.strip().lower()
    if not term_low:
        return []
    term_tokens = {t for t in re.split(r"[^a-z0-9]+", term_low) if t}
    hits: List[Tuple[int, Dict[str, Any]]] = []

    for item in prog.items:
        if not isinstance(item, FnDef):
            continue
        sig = _fmt_fn_sig(item, tc)
        sc = _similarity_score(term_low, term_tokens, item.name, sig)
        if sc > 0:
            hits.append((sc, {
                "name": item.name,
                "scope": "local",
                "line": item.span.start_line,
                "sig": sig,
                "score": sc,
            }))

    stdlib_dir = Path(__file__).resolve().parent.parent / "stdlib"
    if stdlib_dir.is_dir():
        for zf in sorted(stdlib_dir.rglob("*.zc")):
            try:
                text = zf.read_text(encoding="utf-8")
            except OSError:
                continue
            rel_scope = f"stdlib/{zf.relative_to(stdlib_dir).as_posix()}"
            for m in _STDLIB_FN_RE.finditer(text):
                vis = "pub " if m.group(1) else ""
                fname = m.group(2)
                params = " ".join(m.group(3).split())
                ret = f" -> {m.group(4)}" if m.group(4) else ""
                sig = f"{vis}fn {fname}({params}){ret}"
                sc = _similarity_score(term_low, term_tokens, fname, sig)
                if sc > 0:
                    ln = text.count("\n", 0, m.start()) + 1
                    hits.append((sc, {
                        "name": fname,
                        "scope": rel_scope,
                        "line": ln,
                        "sig": sig,
                        "score": sc,
                    }))

    hits.sort(key=lambda pair: (-pair[0], pair[1]["scope"], pair[1]["name"]))
    return [item for _, item in hits[:15]]


def _analyze_lean(path: Path, prog: Program, level: str = "full") -> Dict[str, Any]:
    if level not in ("lite", "full", "ultra"):
        raise ZcError.single(
            code="E0001",
            message=f"unknown lean level `{level}`",
            span=None,
            hint="use `lite`, `full`, or `ultra`",
        )
    callers, callees = _build_call_graph(prog)
    shortcuts = _scan_shortcuts(path)
    test_targets: Set[str] = set()
    for item in prog.items:
        if isinstance(item, FnDef) and item.name.startswith("test_"):
            for callee_name, _ in callees.get(item.name, []):
                test_targets.add(callee_name)

    findings: List[Dict[str, Any]] = []
    unchecked_fns = 0
    _ENTRY_ATTRS = {"export", "entry", "no_mangle", "test", "extern", "gpu_kernel"}

    for item in prog.items:
        if not isinstance(item, FnDef):
            continue
        attrs = {a.name for a in item.attrs}
        is_special = item.name == "main" or item.name.startswith("test_") or bool(attrs & _ENTRY_ATTRS)

        # W3001: trivial pass-through wrapper (lite | full | ultra)
        wrapped = _is_trivial_wrapper(item)
        if wrapped is not None and not is_special:
            findings.append({
                "code": "W3001",
                "line": item.span.start_line,
                "target": item.name,
                "message": f"trivial wrapper `{item.name}` forwards directly to `{wrapped}`",
                "hint": f"call `{wrapped}(...)` directly or remove wrapper",
            })

        # W3002: dead private function (lite | full | ultra)
        fn_callers = callers.get(item.name, [])
        if not item.is_pub and not is_special and len(fn_callers) == 0:
            findings.append({
                "code": "W3002",
                "line": item.span.start_line,
                "target": item.name,
                "message": f"private function `{item.name}` is never called in `{path.name}`",
                "hint": "delete it or mark `pub` if part of the module API",
            })

        # W3003: non-trivial function without check/contract/test (full | ultra)
        if not item.name.startswith("test_") and _is_nontrivial_node(item.body):
            has_contract = bool(item.requires or item.ensures)
            has_assert = any(cn in ("assert", "zc_assert") for cn, _ in callees.get(item.name, []))
            has_test = item.name in test_targets
            if not (has_contract or has_assert or has_test):
                unchecked_fns += 1
                if level in ("full", "ultra"):
                    findings.append({
                        "code": "W3003",
                        "line": item.span.start_line,
                        "target": item.name,
                        "message": f"non-trivial function `{item.name}` has no contract, assert, or test",
                        "hint": "add `requires(...)` / `ensures(...)`, an `assert(...)`, or a `test_*` caller",
                    })

        # W3005: single-caller private helper (ultra)
        if level == "ultra" and not item.is_pub and not is_special and len(fn_callers) == 1:
            caller_name, caller_line = fn_callers[0]
            findings.append({
                "code": "W3005",
                "line": item.span.start_line,
                "target": item.name,
                "message": f"private helper `{item.name}` has only 1 caller (`{caller_name}:{caller_line}`)",
                "hint": "inline into caller unless it isolates real complexity",
            })

    # W3004: shortcut comment without trigger (full | ultra)
    if level in ("full", "ultra"):
        for sc in shortcuts:
            if sc["missing_trigger"]:
                findings.append({
                    "code": "W3004",
                    "line": sc["line"],
                    "target": "shortcut",
                    "message": f"shortcut `{sc['limit']}` has no upgrade trigger",
                    "hint": "use `// shortcut: <limit>, <when to upgrade>`",
                })

    findings.sort(key=lambda f: (f["line"], f["code"], f["target"]))
    return {
        "file": str(path),
        "level": level,
        "findings": findings,
        "shortcuts": shortcuts,
        "unchecked_fns": unchecked_fns,
    }


def format_lean_report(data: Dict[str, Any]) -> str:
    lines: List[str] = []
    for f in data["findings"]:
        lines.append(f"  L{f['line']:<4} warning[{f['code']}] {f['message']} (hint: {f['hint']})")
    n_f = len(data["findings"])
    n_s = len(data["shortcuts"])
    n_miss = sum(1 for s in data["shortcuts"] if s["missing_trigger"])
    sc_note = f"{n_s} shortcut(s)" + (f" ({n_miss} missing trigger)" if n_miss else "")
    lines.append(
        f"lean[{data['level']}]: {n_f} finding(s), {sc_note}, {data['unchecked_fns']} unchecked fn(s)"
    )
    return "\n".join(lines)


def run_lean_report(path: Path, *, level: str = "full") -> str:
    repo_root = Path(__file__).resolve().parent.parent
    source = path.read_text(encoding="utf-8")
    target_info = resolve_target_info()
    prog = parse_source(source, filename=str(path))
    prog, _ = expand_imports_cimports_and_comptime(
        prog,
        filename=str(path),
        include_dirs=(),
        stdlib_dir=repo_root / "stdlib",
        csrc_dir=repo_root / "csrc",
        target=target_info,
    )
    data = _analyze_lean(path, prog, level=level)
    return format_lean_report(data)


def _extract_c_prototypes(c_code: str) -> Dict[str, str]:
    protos: Dict[str, str] = {}
    for m in re.finditer(r"(?:static\s+(?:inline\s+)?|ZC_NOINLINE\s+)*([A-Za-z_][A-Za-z0-9_\s\*]*?\b(zc_fn_[A-Za-z0-9_]+)\s*\([^;]*\))\s*;", c_code):
        full_sig = " ".join(m.group(1).split())
        sym = m.group(2)
        if sym not in protos:
            protos[sym] = full_sig
    return protos


def _compile_context(path: Path) -> Tuple[Program, Any, Any, Any, str, Dict[str, str], List[Dict[str, Any]]]:
    repo_root = Path(__file__).resolve().parent.parent
    source = path.read_text(encoding="utf-8")
    target_info = resolve_target_info()
    prog = parse_source(source, filename=str(path))
    prog, _ = expand_imports_cimports_and_comptime(
        prog,
        filename=str(path),
        include_dirs=(),
        stdlib_dir=repo_root / "stdlib",
        csrc_dir=repo_root / "csrc",
        target=target_info,
    )
    prog = monomorphize_program(prog)
    tc = check_program(prog)
    qr = analyze_qtt_regions(prog, tc)
    sc = analyze_storage_coloring(prog, tc, qr)
    aara = verify_aara_bounds(prog, tc, qr)
    c_rep = verify_contracts(prog, tc)
    c_code = emit_c11(prog, tc, qr, sc, aara, contract_report=c_rep)
    protos = _extract_c_prototypes(c_code)
    return prog, tc, aara, c_rep, c_code, protos, list(c_rep.to_dict().get("obligations", []))


def _build_call_graph(prog: Program) -> Tuple[Dict[str, List[Tuple[str, int]]], Dict[str, List[Tuple[str, int]]]]:
    callees: Dict[str, List[Tuple[str, int]]] = {}
    callers: Dict[str, List[Tuple[str, int]]] = {}
    for item in prog.items:
        if isinstance(item, FnDef):
            found: List[Tuple[str, int]] = []
            _walk_calls_in_block(item.body, found)
            callees[item.name] = found
            for target, ln in found:
                callers.setdefault(target, []).append((item.name, ln))
    return callers, callees


def _fmt_fn_sig(fn: FnDef, tc: Any) -> str:
    finfo = tc.fns.get(fn.name) if tc is not None else None
    if finfo is not None:
        ps = ", ".join(f"{p.name}: {p.ty.pretty()}" for p in finfo.params)
        ret = finfo.return_type.pretty()
        vis = "pub " if fn.is_pub else ""
        return f"{vis}fn {fn.name}({ps}) -> {ret}"
    vis = "pub " if fn.is_pub else ""
    ps = ", ".join(p.name for p in fn.params)
    return f"{vis}fn {fn.name}({ps})"


def _inspect_fn_data(path: Path, fn_name: str) -> Dict[str, Any]:
    prog, tc, aara, c_rep, _, protos, _ = _compile_context(path)
    callers, callees = _build_call_graph(prog)
    target_fn: Optional[FnDef] = None
    for item in prog.items:
        if isinstance(item, FnDef) and item.name == fn_name:
            target_fn = item
            break
    if target_fn is None:
        avail = sorted(item.name for item in prog.items if isinstance(item, FnDef))
        raise ZcError.single(
            code="E0002",
            message=f"function `{fn_name}` not found in `{path}`",
            span=None,
            hint=f"available functions: {', '.join(avail[:12])}" if avail else "no functions declared",
        )
    c_sym = f"zc_fn_{fn_name}"
    c_proto = protos.get(c_sym, "")
    env_elided = bool(c_proto) and ("ZcRtEnv" not in c_proto)
    attrs = [a.name for a in target_fn.attrs]
    has_raw = _has_raw_block(target_fn.body)
    aara_fn = aara.functions.get(fn_name)
    aara_info: Dict[str, Any] = {}
    if aara_fn is not None:
        aara_info = {
            "lp_status": aara_fn.lp_status,
            "dual_verified": aara_fn.dual_verified,
            "hwm_const_bytes": aara_fn.hwm_bytes_const,
            "max_degree": aara_fn.degree,
        }
    c_sum = c_rep.to_dict()
    fn_contracts = [
        o for o in c_sum.get("obligations", []) if o.get("function") == fn_name
    ] if isinstance(c_sum.get("obligations"), list) else []

    return {
        "file": str(path),
        "name": fn_name,
        "line": target_fn.span.start_line,
        "end_line": target_fn.span.end_line,
        "is_pub": target_fn.is_pub,
        "zc_signature": _fmt_fn_sig(target_fn, tc),
        "c_symbol": c_sym,
        "c_prototype": c_proto,
        "env_elided": env_elided,
        "uses_raw": has_raw,
        "attrs": attrs,
        "callers": [{"fn": f, "line": ln} for f, ln in callers.get(fn_name, [])],
        "callees": [{"name": f, "line": ln} for f, ln in callees.get(fn_name, [])],
        "aara": aara_info,
        "contracts": fn_contracts,
    }


def _query_data(path: Path, spec: str) -> Dict[str, Any]:
    if spec.startswith("similar:"):
        term = spec.split(":", 1)[1]
        repo_root = Path(__file__).resolve().parent.parent
        source = path.read_text(encoding="utf-8")
        target_info = resolve_target_info()
        parsed = parse_source(source, filename=str(path))
        parsed, _ = expand_imports_cimports_and_comptime(
            parsed,
            filename=str(path),
            include_dirs=(),
            stdlib_dir=repo_root / "stdlib",
            csrc_dir=repo_root / "csrc",
            target=target_info,
        )
        tc_opt: Any = None
        try:
            tc_opt = check_program(monomorphize_program(parsed))
        except ZcError:
            tc_opt = None
        return {
            "query": spec,
            "file": str(path),
            "results": _find_similar_fns(path, parsed, tc_opt, term),
        }

    prog, tc, _, c_rep, _, protos, _ = _compile_context(path)
    callers, callees = _build_call_graph(prog)

    if spec == "symbols":
        syms: List[Dict[str, Any]] = []
        for item in prog.items:
            if isinstance(item, FnDef):
                syms.append({"kind": "fn", "name": item.name, "pub": item.is_pub, "line": item.span.start_line, "sig": _fmt_fn_sig(item, tc)})
            elif isinstance(item, StructDef):
                syms.append({"kind": "struct", "name": item.name, "pub": item.is_pub, "line": item.span.start_line})
            elif isinstance(item, EnumDef):
                syms.append({"kind": "enum", "name": item.name, "pub": item.is_pub, "line": item.span.start_line})
            elif isinstance(item, FlagsDef):
                syms.append({"kind": "flags", "name": item.name, "pub": item.is_pub, "line": item.span.start_line})
            elif isinstance(item, ContractDecl):
                syms.append({"kind": "contract", "name": item.name, "pub": item.is_pub, "line": item.span.start_line})
            elif isinstance(item, TableDef):
                syms.append({"kind": "table", "name": item.name, "pub": item.is_pub, "line": item.span.start_line})
            elif isinstance(item, IncrementalViewDef):
                syms.append({"kind": "view", "name": item.name, "pub": item.is_pub, "line": item.span.start_line})
            elif isinstance(item, PhaseDef):
                syms.append({"kind": "phase", "name": item.name, "pub": item.is_pub, "line": item.span.start_line})
            elif isinstance(item, SwarmInteractDef):
                syms.append({"kind": "swarm_interact", "name": item.name, "pub": item.is_pub, "line": item.span.start_line})
            elif isinstance(item, SwarmWireDef):
                syms.append({"kind": "swarm_wire", "name": item.name, "pub": item.is_pub, "line": item.span.start_line})
            elif isinstance(item, ConstDef):
                syms.append({"kind": "const", "name": item.name, "pub": item.is_pub, "line": item.span.start_line})
        return {"query": "symbols", "file": str(path), "results": syms}

    if spec.startswith("callers:"):
        target = spec.split(":", 1)[1]
        return {
            "query": spec,
            "file": str(path),
            "results": [{"fn": f, "line": ln} for f, ln in callers.get(target, [])],
        }

    if spec.startswith("callees:"):
        target = spec.split(":", 1)[1]
        return {
            "query": spec,
            "file": str(path),
            "results": [{"name": f, "line": ln} for f, ln in callees.get(target, [])],
        }

    if spec.startswith("layout:"):
        sname = spec.split(":", 1)[1]
        sinfo = tc.structs.get(sname)
        if sinfo is None:
            raise ZcError.single(
                code="E0002",
                message=f"struct `{sname}` not found in `{path}`",
                span=None,
                hint=f"available structs: {', '.join(sorted(tc.structs.keys()))}",
            )
        fields = [
            {
                "name": f.name,
                "type": f.ty.pretty(),
                "bit_offset": f.bit_offset,
                "bit_width": f.bit_width,
            }
            for f in sinfo.fields
        ]
        mode = sinfo.layout or "auto"
        return {
            "query": spec,
            "file": str(path),
            "struct": sname,
            "layout": mode,
            "c_size": sinfo.c_size,
            "c_align": sinfo.c_align,
            "linear": bool(sinfo.is_linear),
            "fields": fields,
        }

    if spec == "effects":
        rows: List[Dict[str, Any]] = []
        for item in prog.items:
            if isinstance(item, FnDef):
                c_proto = protos.get(f"zc_fn_{item.name}", "")
                rows.append({
                    "fn": item.name,
                    "line": item.span.start_line,
                    "env_elided": bool(c_proto) and ("ZcRtEnv" not in c_proto),
                    "uses_raw": _has_raw_block(item.body),
                    "deterministic": any(a.name == "deterministic" for a in item.attrs),
                })
        return {"query": "effects", "file": str(path), "results": rows}

    if spec.startswith("similar:"):
        term = spec.split(":", 1)[1]
        return {
            "query": spec,
            "file": str(path),
            "results": _find_similar_fns(path, prog, tc, term),
        }

    raise ZcError.single(
        code="E0001",
        message=f"unknown query `{spec}`",
        span=None,
        hint="use `symbols`, `callers:<fn>`, `callees:<fn>`, `layout:<Struct>`, `effects`, `debt`, or `similar:<term>`",
    )


def cmd_inspect_fn(argv: Sequence[str], *, prog: str = "zc") -> int:
    ap = argparse.ArgumentParser(prog=f"{prog} inspect-fn", description="Inspect ZC function ABI, C11 prototype, callers, and proofs")
    ap.add_argument("file", help="Path to .zc file")
    ap.add_argument("fn_name", help="Function name to inspect")
    ap.add_argument("--json", action="store_true", help="Emit compact machine-readable JSON")
    ns = ap.parse_args(list(argv))
    try:
        data = _inspect_fn_data(Path(ns.file), ns.fn_name)
    except (ZcError, OSError) as exc:
        print(f"error[E0002]: {exc}" if isinstance(exc, OSError) else str(exc), file=sys.stderr)
        return 1
    if ns.json:
        print(json.dumps(data, indent=2))
    else:
        print(f"{data['zc_signature']}  ({data['file']}:{data['line']}-{data['end_line']})")
        print(f"  C11 symbol   : {data['c_symbol']}")
        print(f"  C11 proto    : {data['c_prototype'] or '(inlined/omitted)'}")
        print(f"  env elided   : {data['env_elided']}")
        print(f"  uses raw{{}}   : {data['uses_raw']}")
        if data["aara"]:
            a = data["aara"]
            print(f"  AARA stack   : lp={a['lp_status']} dual={a['dual_verified']} hwm_const={a['hwm_const_bytes']} B")
        if data["callers"]:
            print(f"  callers      : " + ", ".join(f"{c['fn']}:{c['line']}" for c in data["callers"]))
        if data["callees"]:
            print(f"  callees      : " + ", ".join(f"{c['name']}:{c['line']}" for c in data["callees"]))
    return 0


def cmd_query(argv: Sequence[str], *, prog: str = "zc") -> int:
    ap = argparse.ArgumentParser(prog=f"{prog} query", description="Run semantic queries on a .zc file")
    ap.add_argument("file", help="Path to .zc file")
    ap.add_argument("spec", help="symbols | callers:<fn> | callees:<fn> | layout:<Struct> | effects | debt | similar:<term>")
    ap.add_argument("--json", action="store_true", help="Emit compact machine-readable JSON")
    ns = ap.parse_args(list(argv))
    try:
        if ns.spec == "debt":
            data: Dict[str, Any] = {
                "query": "debt",
                "file": str(Path(ns.file)),
                "results": _scan_shortcuts(Path(ns.file)),
            }
        elif ns.spec in ("axioms", "trust"):
            data = _collect_trust_axioms(Path(ns.file))
        else:
            data = _query_data(Path(ns.file), ns.spec)
    except (ZcError, OSError) as exc:
        print(f"error[E0002]: {exc}" if isinstance(exc, OSError) else str(exc), file=sys.stderr)
        return 1
    if ns.json:
        print(json.dumps(data, indent=2))
        return 0
    q = data["query"]
    if q == "symbols":
        for r in data["results"]:
            vis = "pub " if r["pub"] else ""
            extra = f"  {r['sig']}" if "sig" in r else ""
            print(f"  L{r['line']:<4} {vis}{r['kind']:<8} {r['name']}{extra}")
    elif q.startswith("layout:"):
        lin = " linear" if data["linear"] else ""
        sz = f" size={data['c_size']}B align={data['c_align']}B" if data.get("c_size") is not None else ""
        print(f"struct {data['struct']} [layout={data['layout']}{sz}{lin}]")
        for f in data["fields"]:
            print(f"  {f['name']}: {f['type']}")
    elif q == "effects":
        for r in data["results"]:
            flags = []
            if r["env_elided"]:
                flags.append("no-env")
            if r["uses_raw"]:
                flags.append("raw{}")
            if r["deterministic"]:
                flags.append("#[deterministic]")
            print(f"  L{r['line']:<4} {r['fn']:<24} {', '.join(flags) or 'env'}")
    elif q == "debt":
        if not data["results"]:
            print("  (no `// shortcut:` markers found)")
        for r in data["results"]:
            trig = r["trigger"] if not r["missing_trigger"] else "[MISSING TRIGGER]"
            print(f"  L{r['line']:<4} limit={r['limit']}  trigger={trig}")
    elif q in ("axioms", "trust"):
        for r in data["raw_blocks"]:
            print(f"  L{r['line']:<4} [raw{{}}]   fn {r['fn']} (trusted unsafe boundary)")
        for r in data["extern_fns"]:
            print(f"  L{r['line']:<4} [extern]   fn {r['fn']} (ABI contract taken as axiom)")
        for r in data["missing_triggers"]:
            print(f"  L{r['line']:<4} [shortcut] limit={r['limit']} (missing upgrade trigger)")
        n_ax = data["total_boundaries"]
        verdict = "CLEAN (0 raw{}, 0 extern, 0 untriggered shortcuts)" if n_ax == 0 else f"{n_ax} trusted boundary(ies)"
        print(f"trust: {verdict} | contracted={data['contracted_fns']}/{data['total_fns']} fns")
    elif q.startswith("similar:"):
        if not data["results"]:
            print("  (no matching local or stdlib functions)")
        for r in data["results"]:
            print(f"  [{r['scope']}:{r['line']}] {r['sig']}  (score={r['score']})")
    else:
        for r in data["results"]:
            who = r.get("fn", r.get("name", "?"))
            print(f"  L{r['line']:<4} {who}")
    return 0


def cmd_lean(argv: Sequence[str], *, prog: str = "zc") -> int:
    ap = argparse.ArgumentParser(
        prog=f"{prog} lean",
        description="Ponytail-style anti-bloat audit for a .zc file",
    )
    ap.add_argument("file", help="Path to .zc file")
    ap.add_argument(
        "--level",
        choices=["lite", "full", "ultra"],
        default="full",
        help="Strictness level: lite | full (default) | ultra",
    )
    ap.add_argument("--json", action="store_true", help="Emit compact machine-readable JSON")
    ns = ap.parse_args(list(argv))
    path = Path(ns.file)
    try:
        repo_root = Path(__file__).resolve().parent.parent
        source = path.read_text(encoding="utf-8")
        target_info = resolve_target_info()
        parsed = parse_source(source, filename=str(path))
        parsed, _ = expand_imports_cimports_and_comptime(
            parsed,
            filename=str(path),
            include_dirs=(),
            stdlib_dir=repo_root / "stdlib",
            csrc_dir=repo_root / "csrc",
            target=target_info,
        )
        data = _analyze_lean(path, parsed, level=ns.level)
    except (ZcError, OSError) as exc:
        print(f"error[E0002]: {exc}" if isinstance(exc, OSError) else str(exc), file=sys.stderr)
        return 1
    if ns.json:
        print(json.dumps(data, indent=2))
    else:
        print(format_lean_report(data))
    return 0


def cmd_arxiv(argv: Sequence[str], *, prog: str = "zc") -> int:
    ap = argparse.ArgumentParser(
        prog=f"{prog} arxiv",
        description="Run deterministic zero-float Super-Analysis and constrained-grammar export on a .zc file",
    )
    ap.add_argument("file", help="Path to .zc file")
    ap.add_argument("--json", action="store_true", help="Emit compact machine-readable JSON")
    ns = ap.parse_args(list(argv))
    path = Path(ns.file)
    try:
        from zclang.arxiv_engines import analyze_super_facts, emit_constrained_grammar

        repo_root = Path(__file__).resolve().parent.parent
        source = path.read_text(encoding="utf-8")
        target_info = resolve_target_info()
        parsed = parse_source(source, filename=str(path))
        parsed, _ = expand_imports_cimports_and_comptime(
            parsed,
            filename=str(path),
            include_dirs=(),
            stdlib_dir=repo_root / "stdlib",
            csrc_dir=repo_root / "csrc",
            target=target_info,
        )
        facts = [
            {"fn": f.fn_name, "kind": f.kind, "subject": f.subject, "detail": f.detail}
            for f in analyze_super_facts(parsed)
        ]
        grammar = emit_constrained_grammar(parsed)
        data = {
            "file": str(path),
            "super_facts": facts,
            "grammar": grammar,
        }
    except (ZcError, OSError) as exc:
        print(f"error[E0002]: {exc}" if isinstance(exc, OSError) else str(exc), file=sys.stderr)
        return 1
    if ns.json:
        print(json.dumps(data, indent=2))
    else:
        print(f"arxiv[{path.name}]: {len(facts)} super-fact(s), {len(grammar['functions'])} fn(s), {len(grammar['structs'])} struct(s)")
        for f in facts:
            print(f"  [{f['kind']}] {f['fn']} ({f['subject']}) — {f['detail']}")
        print(f"  forbidden: {', '.join(grammar['forbidden_members'])}")
    return 0


def _collect_trust_axioms(path: Path) -> Dict[str, Any]:
    """List every trusted assumption in a `.zc` file (inspired by Rattle's `.verdict.axioms`)."""
    repo_root = Path(__file__).resolve().parent.parent
    source = path.read_text(encoding="utf-8")
    target_info = resolve_target_info()
    raw_parsed = parse_source(source, filename=str(path))
    parsed, _ = expand_imports_cimports_and_comptime(
        raw_parsed,
        filename=str(path),
        include_dirs=(),
        stdlib_dir=repo_root / "stdlib",
        csrc_dir=repo_root / "csrc",
        target=target_info,
    )
    raw_blocks: List[Dict[str, Any]] = []
    extern_fns: List[Dict[str, Any]] = []
    seen_extern: Set[Tuple[str, int]] = set()
    total_fns = 0
    contracted_fns = 0

    def _add_extern(name: str, line: int, abi: str) -> None:
        key = (name, line)
        if key not in seen_extern:
            seen_extern.add(key)
            extern_fns.append({"fn": name, "line": line, "abi": abi})

    for item in raw_parsed.items:
        if isinstance(item, CImportDecl):
            _add_extern(f'cimport "{item.path}"', item.span.start_line, "C")
        elif isinstance(item, CSourceDecl):
            _add_extern(f'csource "{item.path}"', item.span.start_line, "C")

    for hdr in parsed.cimport_headers:
        if not any(e["fn"] == f'cimport "{hdr}"' for e in extern_fns):
            _add_extern(f'cimport "{hdr}"', 0, "C")
    for csrc in parsed.csource_files:
        if not any(e["fn"] == f'csource "{csrc}"' for e in extern_fns):
            _add_extern(f'csource "{csrc}"', 0, "C")

    for item in parsed.items:
        if isinstance(item, FnDef):
            total_fns += 1
            if item.requires or item.ensures:
                contracted_fns += 1
            if item.extern_abi:
                _add_extern(item.name, item.span.start_line, item.extern_abi)
            if _has_raw_block(item.body):
                raw_blocks.append({"fn": item.name, "line": item.span.start_line})
        elif isinstance(item, ExternBlock):
            abi = item.abi or "C"
            for efn in item.fns:
                _add_extern(efn.name, efn.span.start_line, abi)
        elif isinstance(item, ImplBlock):
            for m in item.methods:
                total_fns += 1
                m_name = f"{item.target_name}.{m.name}"
                if m.requires or m.ensures:
                    contracted_fns += 1
                if m.extern_abi:
                    _add_extern(m_name, m.span.start_line, m.extern_abi)
                if _has_raw_block(m.body):
                    raw_blocks.append({"fn": m_name, "line": m.span.start_line})

    shortcuts = _scan_shortcuts(path)
    missing_triggers = [s for s in shortcuts if s["missing_trigger"]]
    return {
        "query": "axioms",
        "file": str(path),
        "raw_blocks": raw_blocks,
        "extern_fns": extern_fns,
        "missing_triggers": missing_triggers,
        "total_boundaries": len(raw_blocks) + len(extern_fns) + len(missing_triggers),
        "total_fns": total_fns,
        "contracted_fns": contracted_fns,
    }


def _load_parsed_for_contracts(path: Path) -> Tuple[str, Program]:
    repo_root = Path(__file__).resolve().parent.parent
    source = path.read_text(encoding="utf-8")
    target_info = resolve_target_info()
    parsed = parse_source(source, filename=str(path))
    parsed, _ = expand_imports_cimports_and_comptime(
        parsed,
        filename=str(path),
        include_dirs=(),
        stdlib_dir=repo_root / "stdlib",
        csrc_dir=repo_root / "csrc",
        target=target_info,
    )
    return source, parsed


def _canonical_slice_lines(source_lines: Sequence[str], start_line: int, end_line: int) -> str:
    lo = max(1, start_line) - 1
    hi = min(len(source_lines), max(start_line, end_line))
    raw = " ".join(line.strip() for line in source_lines[lo:hi])
    return re.sub(r"\s+", " ", raw).strip()


def _ast_canon(node: Any) -> Any:
    """Serialize an AST node canonically, stripping source spans (pure stdlib, zero floats)."""
    if dataclasses.is_dataclass(node) and not isinstance(node, type):
        out: Dict[str, Any] = {"__t": type(node).__name__}
        for f in dataclasses.fields(node):
            if f.name == "span":
                continue
            out[f.name] = _ast_canon(getattr(node, f.name))
        return out
    if isinstance(node, (list, tuple)):
        return [_ast_canon(x) for x in node]
    if isinstance(node, dict):
        return {str(k): _ast_canon(v) for k, v in sorted(node.items(), key=lambda kv: str(kv[0]))}
    if node is None or isinstance(node, (bool, int, str)):
        return node
    if hasattr(node, "value") and hasattr(node, "name"):
        return f"{type(node).__name__}.{node.name}"
    return repr(node)


def _collect_ast_idents(node: Any, out: Set[str]) -> None:
    """Collect identifier and type-name tokens reachable inside an AST node."""
    if dataclasses.is_dataclass(node) and not isinstance(node, type):
        nm = type(node).__name__
        if nm in ("IdentExpr", "NamedType") and isinstance(getattr(node, "name", None), str):
            out.add(node.name)
        elif nm == "CallExpr":
            callee = getattr(node, "callee", None)
            if dataclasses.is_dataclass(callee) and isinstance(getattr(callee, "name", None), str):
                out.add(callee.name)
        for f in dataclasses.fields(node):
            if f.name == "span":
                continue
            _collect_ast_idents(getattr(node, f.name), out)
    elif isinstance(node, (list, tuple)):
        for x in node:
            _collect_ast_idents(x, out)
    elif isinstance(node, dict):
        for v in node.values():
            _collect_ast_idents(v, out)


def _extract_fn_spec_snapshot(path: Path) -> Dict[str, Dict[str, Any]]:
    """Extract canonical per-function contract & transitive AST closure snapshot for anti-cheat diffing."""
    source, parsed = _load_parsed_for_contracts(path)
    lines = source.splitlines()

    top_defs: Dict[str, Any] = {}
    dup_fns: List[str] = []
    seen_fns: Set[str] = set()
    for item in parsed.items:
        if isinstance(item, ExternBlock):
            for efn in item.fns:
                if efn.name in seen_fns:
                    dup_fns.append(efn.name)
                seen_fns.add(efn.name)
                top_defs[efn.name] = efn
            continue
        if isinstance(item, ImplBlock):
            for m in item.methods:
                m_nm = f"{item.target_name}.{m.name}"
                if m_nm in seen_fns:
                    dup_fns.append(m_nm)
                seen_fns.add(m_nm)
                top_defs[m_nm] = m
            continue
        nm = getattr(item, "name", None)
        if isinstance(nm, str) and nm:
            if isinstance(item, FnDef):
                if nm in seen_fns:
                    dup_fns.append(nm)
                seen_fns.add(nm)
            if type(item).__name__ in ("ConstDef", "ConstDecl", "StructDef", "EnumDef", "FlagsDef", "FnDef", "ContractDef", "TypeAlias", "TypeAliasDef"):
                top_defs[nm] = item

    def _transitive_hash(fdef: Any, raw_params: Any, raw_ret: Any, raw_reqs: Any, raw_enss: Any) -> Tuple[str, List[str]]:
        visited: Set[str] = set()
        queue: Set[str] = set()
        _collect_ast_idents(raw_params, queue)
        _collect_ast_idents(raw_ret, queue)
        _collect_ast_idents(raw_reqs, queue)
        _collect_ast_idents(raw_enss, queue)
        closure_nodes: Dict[str, Any] = {}
        while queue:
            sym = sorted(queue)[0]
            queue.remove(sym)
            if sym in visited or sym == getattr(fdef, "name", ""):
                continue
            visited.add(sym)
            defn = top_defs.get(sym)
            if defn is None:
                continue
            closure_nodes[sym] = _ast_canon(defn)
            _collect_ast_idents(defn, queue)
        payload = {
            "params": _ast_canon(raw_params),
            "ret": _ast_canon(raw_ret),
            "requires": _ast_canon(raw_reqs),
            "ensures": _ast_canon(raw_enss),
            "closure": closure_nodes,
        }
        blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        return hashlib.sha256(blob).hexdigest(), sorted(closure_nodes.keys())

    def _record_fn_snap(item: FnDef, snap_name: str) -> None:
        params = [
            f"{p.name}: {_canonical_slice_lines(lines, p.type_expr.span.start_line, p.type_expr.span.end_line)}"
            if getattr(p, "type_expr", None) is not None and getattr(p.type_expr, "span", None) is not None
            else p.name
            for p in item.params
        ]
        reqs = [
            _canonical_slice_lines(lines, r.span.start_line, r.span.end_line)
            for r in item.requires
        ]
        enss = [
            _canonical_slice_lines(lines, e.span.start_line, e.span.end_line)
            for e in item.ensures
        ]
        t_hash, t_deps = _transitive_hash(
            item,
            item.params,
            item.return_type,
            item.requires,
            item.ensures,
        )
        snap[snap_name] = {
            "is_pub": bool(item.is_pub),
            "line": item.span.start_line,
            "params": params,
            "ret": _canonical_slice_lines(lines, item.return_type.span.start_line, item.return_type.span.end_line)
            if item.return_type is not None and getattr(item.return_type, "span", None) is not None
            else "",
            "requires": reqs,
            "ensures": enss,
            "uses_raw": _has_raw_block(item.body),
            "extern_abi": item.extern_abi or "",
            "transitive_hash": t_hash,
            "transitive_deps": t_deps,
            "duplicate_fn": snap_name in dup_fns,
        }

    snap: Dict[str, Dict[str, Any]] = {}
    for item in parsed.items:
        if isinstance(item, FnDef):
            _record_fn_snap(item, item.name)
        elif isinstance(item, ImplBlock):
            for m in item.methods:
                _record_fn_snap(m, f"{item.target_name}.{m.name}")
        elif isinstance(item, ExternBlock):
            abi = item.abi or "C"
            for efn in item.fns:
                t_hash, t_deps = _transitive_hash(efn, efn.params, efn.return_type, (), ())
                snap[efn.name] = {
                    "is_pub": True,
                    "line": efn.span.start_line,
                    "params": [p.name for p in efn.params],
                    "ret": "",
                    "requires": [],
                    "ensures": [],
                    "uses_raw": False,
                    "extern_abi": abi,
                    "transitive_hash": t_hash,
                    "transitive_deps": t_deps,
                    "duplicate_fn": efn.name in dup_fns,
                }
    for hdr in parsed.cimport_headers:
        snap[f"__cimport__:{hdr}"] = {
            "is_pub": True,
            "line": 0,
            "params": [],
            "ret": "",
            "requires": [],
            "ensures": [],
            "uses_raw": False,
            "extern_abi": "C",
            "transitive_hash": hashlib.sha256(hdr.encode("utf-8")).hexdigest(),
            "transitive_deps": [],
            "duplicate_fn": False,
        }
    for csrc in parsed.csource_files:
        snap[f"__csource__:{csrc}"] = {
            "is_pub": True,
            "line": 0,
            "params": [],
            "ret": "",
            "requires": [],
            "ensures": [],
            "uses_raw": False,
            "extern_abi": "C",
            "transitive_hash": hashlib.sha256(csrc.encode("utf-8")).hexdigest(),
            "transitive_deps": [],
            "duplicate_fn": False,
        }
    return snap


def _diff_contract_snapshots(
    base_snap: Dict[str, Dict[str, Any]],
    new_snap: Dict[str, Dict[str, Any]],
) -> List[Dict[str, Any]]:
    """Detect removed functions, changed specs/contracts, transitive spec tampering, or new raw/extern boundaries."""
    violations: List[Dict[str, Any]] = []
    for name, cur in sorted(new_snap.items()):
        if cur.get("duplicate_fn"):
            violations.append({
                "fn": name,
                "kind": "duplicate_fn",
                "detail": f"duplicate function definition `{name}` detected (fail-closed)",
            })
    for name, base in sorted(base_snap.items()):
        if name not in new_snap:
            if base["is_pub"] or base["requires"] or base["ensures"]:
                violations.append({
                    "fn": name,
                    "kind": "removed_fn",
                    "detail": f"previously declared function `{name}` was removed",
                })
            continue
        cur = new_snap[name]
        if base["params"] != cur["params"] or base["ret"] != cur["ret"]:
            violations.append({
                "fn": name,
                "kind": "signature_changed",
                "base": {"params": base["params"], "ret": base["ret"]},
                "new": {"params": cur["params"], "ret": cur["ret"]},
            })
        if base["requires"] != cur["requires"]:
            violations.append({
                "fn": name,
                "kind": "requires_changed",
                "base": base["requires"],
                "new": cur["requires"],
            })
        if base["ensures"] != cur["ensures"]:
            violations.append({
                "fn": name,
                "kind": "ensures_changed",
                "base": base["ensures"],
                "new": cur["ensures"],
            })
        if (
            base["params"] == cur["params"]
            and base["ret"] == cur["ret"]
            and base["requires"] == cur["requires"]
            and base["ensures"] == cur["ensures"]
            and base.get("transitive_hash") != cur.get("transitive_hash")
        ):
            violations.append({
                "fn": name,
                "kind": "transitive_spec_changed",
                "base_hash": base.get("transitive_hash", ""),
                "new_hash": cur.get("transitive_hash", ""),
                "base_deps": base.get("transitive_deps", []),
                "new_deps": cur.get("transitive_deps", []),
                "detail": f"transitive spec dependency of `{name}` changed (const/struct/enum/helper altered)",
            })
        if (not base["uses_raw"]) and cur["uses_raw"]:
            violations.append({
                "fn": name,
                "kind": "raw_added",
                "detail": f"new raw{{}} block added inside `{name}`",
            })
        if (not base["extern_abi"]) and cur["extern_abi"]:
            violations.append({
                "fn": name,
                "kind": "extern_added",
                "detail": f"new extern boundary added on `{name}`",
            })

    for name, cur in sorted(new_snap.items()):
        if name in base_snap:
            continue
        if cur["uses_raw"]:
            violations.append({
                "fn": name,
                "kind": "raw_added",
                "detail": f"new function `{name}` contains a raw{{}} block",
            })
        if cur["extern_abi"]:
            violations.append({
                "fn": name,
                "kind": "extern_added",
                "detail": f"new extern declaration `{name}` added",
            })
    return violations


def cmd_proof_gate(argv: Sequence[str], *, prog: str = "zc") -> int:
    ap = argparse.ArgumentParser(
        prog=f"{prog} proof-gate",
        description="Blocking mathematical verification gate for AI agents (contracts + trust axioms)",
    )
    ap.add_argument("file", help="Path to .zc file")
    ap.add_argument("--strict", action="store_true", help="Exit non-zero on any unproved obligation, raw{}, extern, or untriggered shortcut")
    ap.add_argument("--allow-raw", action="store_true", help="Permit raw{} blocks even in --strict mode")
    ap.add_argument("--allow-extern", action="store_true", help="Permit extern declarations even in --strict mode")
    ap.add_argument("--require-contracts", action="store_true", help="Require requires/ensures on every non-trivial function (except main)")
    ap.add_argument("--json", action="store_true", help="Emit machine-readable JSON verdict")
    ns = ap.parse_args(list(argv))

    path = Path(ns.file)
    try:
        parsed, tc, aara, c_rep, _, _, _ = _compile_context(path)
        trust = _collect_trust_axioms(path)
        vacuous = _find_vacuous_preconditions(parsed)
    except (ZcError, OSError) as exc:
        err_msg = f"error[E0002]: {exc}" if isinstance(exc, OSError) else str(exc)
        if ns.json:
            print(json.dumps({
                "file": str(path),
                "ok": False,
                "strict": bool(ns.strict),
                "error": err_msg,
            }, indent=2))
        else:
            print(err_msg, file=sys.stderr)
        return 1

    obligations: List[Dict[str, Any]] = []
    proved_count = 0
    runtime_count = 0
    violated_count = 0
    for rec in c_rep.records:
        if rec.status.startswith("PROVED"):
            proved_count += 1
        elif rec.status.startswith("VIOLATED"):
            violated_count += 1
        else:
            runtime_count += 1
        entry: Dict[str, Any] = {
            "fn": rec.fn_name,
            "line": rec.span.start_line if rec.span else 0,
            "kind": rec.kind,
            "status": rec.status,
            "obligation": rec.obligation_text,
        }
        if rec.reason:
            entry["reason"] = rec.reason
        if rec.counterexample:
            entry["counterexample"] = rec.counterexample
        obligations.append(entry)

    uncontracted: List[Dict[str, Any]] = []
    for item in parsed.items:
        if isinstance(item, FnDef) and item.name != "main" and not item.extern_abi:
            if not item.requires and not item.ensures and _is_nontrivial_node(item.body):
                uncontracted.append({"fn": item.name, "line": item.span.start_line})

    blocking: List[str] = []
    if violated_count > 0:
        blocking.append(f"{violated_count} violated contract obligation(s)")
    if ns.strict:
        if vacuous:
            blocking.append(f"{len(vacuous)} vacuous/unsatisfiable requires(...) precondition(s)")
        if runtime_count > 0:
            blocking.append(f"{runtime_count} unproved obligation(s) falling back to runtime checks")
        if trust["raw_blocks"] and not ns.allow_raw:
            blocking.append(f"{len(trust['raw_blocks'])} raw{{}} block(s) (pass --allow-raw to permit)")
        if trust["extern_fns"] and not ns.allow_extern:
            blocking.append(f"{len(trust['extern_fns'])} extern declaration(s) (pass --allow-extern to permit)")
        if trust["missing_triggers"]:
            blocking.append(f"{len(trust['missing_triggers'])} // shortcut: comment(s) missing upgrade trigger")
        if ns.require_contracts and uncontracted:
            blocking.append(f"{len(uncontracted)} non-trivial function(s) without requires/ensures")

    ok = len(blocking) == 0
    data: Dict[str, Any] = {
        "file": str(path),
        "ok": ok,
        "strict": bool(ns.strict),
        "summary": {
            "total_obligations": len(obligations),
            "proved": proved_count,
            "runtime_checked": runtime_count,
            "violated": violated_count,
            "vacuous_preconditions": len(vacuous),
            "raw_blocks": len(trust["raw_blocks"]),
            "extern_fns": len(trust["extern_fns"]),
            "missing_triggers": len(trust["missing_triggers"]),
            "uncontracted_nontrivial": len(uncontracted),
        },
        "obligations": obligations,
        "vacuous_preconditions": vacuous,
        "axioms": {
            "raw_blocks": trust["raw_blocks"],
            "extern_fns": trust["extern_fns"],
            "missing_triggers": trust["missing_triggers"],
        },
        "uncontracted_nontrivial": uncontracted,
        "blocking_issues": blocking,
    }
    _ = aara
    if ns.json:
        print(json.dumps(data, indent=2))
    else:
        status_tag = "VERIFIED" if ok else "BLOCKED"
        print(
            f"verify[{path.name}]: {status_tag} | "
            f"proved={proved_count} runtime={runtime_count} violated={violated_count} | "
            f"raw={len(trust['raw_blocks'])} extern={len(trust['extern_fns'])} "
            f"untriggered_shortcuts={len(trust['missing_triggers'])}"
        )
        for ob in obligations:
            if not ob["status"].startswith("PROVED"):
                cx = f" counterexample={ob['counterexample']}" if ob.get("counterexample") else ""
                rsn = f" ({ob['reason']})" if ob.get("reason") else ""
                print(f"  L{ob['line']:<4} [{ob['status']}] {ob['fn']} {ob['kind']}: {ob['obligation']}{rsn}{cx}")
        for msg in blocking:
            print(f"  [BLOCK] {msg}")
    return 0 if ok else 1


def cmd_diff_contracts(argv: Sequence[str], *, prog: str = "zc") -> int:
    ap = argparse.ArgumentParser(
        prog=f"{prog} diff-contracts",
        description="Anti-cheat contract diff: reject removed/changed requires/ensures or new raw/extern boundaries",
    )
    ap.add_argument("base_file", help="Reference/locked .zc specification file")
    ap.add_argument("new_file", help="Candidate modified .zc file")
    ap.add_argument("--json", action="store_true", help="Emit machine-readable JSON verdict")
    ns = ap.parse_args(list(argv))

    base_path = Path(ns.base_file)
    new_path = Path(ns.new_file)
    try:
        base_snap = _extract_fn_spec_snapshot(base_path)
        new_snap = _extract_fn_spec_snapshot(new_path)
    except (ZcError, OSError) as exc:
        print(f"error[E0002]: {exc}" if isinstance(exc, OSError) else str(exc), file=sys.stderr)
        return 1

    violations = _diff_contract_snapshots(base_snap, new_snap)
    ok = len(violations) == 0
    data: Dict[str, Any] = {
        "base": str(base_path),
        "new": str(new_path),
        "ok": ok,
        "violations": violations,
    }
    if ns.json:
        print(json.dumps(data, indent=2))
    else:
        tag = "INTACT" if ok else "SPEC_MODIFIED"
        print(f"diff-contracts[{base_path.name} -> {new_path.name}]: {tag} ({len(violations)} violation(s))")
        for v in violations:
            detail = v.get("detail")
            if detail:
                print(f"  [{v['kind']}] {v['fn']}: {detail}")
            else:
                print(f"  [{v['kind']}] {v['fn']}: {v.get('base')} -> {v.get('new')}")
    return 0 if ok else 1


