"""Conservative POSIX non-escaping `pipe()` -> `ZcPosixFastPipe` AST lowering pass.

Zero-float, zero-`ast.Div` pure stdlib pass operating on `CLiftUnit` from
`zclang.c_lift_ast`.

For each function with a body, locates local `int fds[2];` declarations paired
with a single `pipe(fds)` call. If and only if `fds`, `fds[0]`, and `fds[1]`
never escape — specifically:
  - `fds` only appears in `pipe(fds)`, `read(fds[0], ...)`, `write(fds[1], ...)`,
    `close(fds[0])`, and `close(fds[1])`.
  - No `fork`/`vfork`/`clone` call appears anywhere in the enclosing function.
  - Neither `fds` nor `&fds[0]`/`&fds[1]` is ever taken by address, returned,
    assigned elsewhere, indexed dynamically, or passed to any other call
    (`dup`, `dup2`, `dup3`, `exec*`, `epoll*`, `poll`, `select`, `pselect`,
    `fcntl`, `ioctl`, `sendmsg`, unknown helpers, ...).
  - Read/write ends are never swapped (`read(fds[1], ...)` or `write(fds[0], ...)`).
then the pass rewrites:
  - `int fds[2];`       -> `struct ZcPosixFastPipeBuf __zc_fp_fds;`
  - `pipe(fds)`         -> `zc_fp_buf_init(&__zc_fp_fds, 0)`
  - `read(fds[0], b,n)` -> `zc_fp_buf_read(&__zc_fp_fds, b, n)`
  - `write(fds[1],b,n)` -> `zc_fp_buf_write(&__zc_fp_fds, b, n)`
  - `close(fds[0])`     -> `zc_fp_buf_close_read(&__zc_fp_fds)`
  - `close(fds[1])`     -> `zc_fp_buf_close_write(&__zc_fp_fds)`
and ensures `"zc_posix_fastpipe.h"` is included in `unit.includes`.

Whenever ANY escape occurs, the original POSIX `pipe()` is left 100% untouched
and the exact escape reason is recorded in `PosixLoweringResult.kept`.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Dict, List, Optional, Set, Tuple

from zclang.c_lift_ast import (
    CAsmStmt,
    CAssign,
    CBinOp,
    CBlock,
    CBreak,
    CBuiltinChooseExpr,
    CCall,
    CCase,
    CCast,
    CComma,
    CContinue,
    CDoWhile,
    CEmptyStmt,
    CExpr,
    CExprStmt,
    CFor,
    CFuncDecl,
    CGoto,
    CGotoExpr,
    CIdent,
    CIf,
    CIndex,
    CInitList,
    CIntLit,
    CLabel,
    CLiftUnit,
    CMember,
    CParam,
    CReturn,
    CSizeof,
    CStmt,
    CStmtExpr,
    CSwitch,
    CTernary,
    CType,
    CUnaryOp,
    CVarDecl,
    CWhile,
)

FASTPIPE_HEADER = '"zc_posix_fastpipe.h"'
FASTFORK_HEADER = '"zc_posix_fastfork.h"'

_FORK_CALLS: frozenset[str] = frozenset({"fork", "vfork", "clone", "posix_spawn", "posix_spawnp"})

_KNOWN_ESCAPE_PREFIXES: Tuple[str, ...] = ("exec", "epoll")

_KNOWN_ESCAPE_CALLS: frozenset[str] = frozenset({
    "dup",
    "dup2",
    "dup3",
    "poll",
    "ppoll",
    "select",
    "pselect",
    "fcntl",
    "ioctl",
    "sendmsg",
    "recvmsg",
    "fork",
    "vfork",
    "clone",
    "splice",
    "tee",
    "vmsplice",
    "sendfile",
})


@dataclass(frozen=True)
class PosixPipeDecision:
    """Outcome of escape analysis for a single local `int fds[2];` + `pipe(fds)` site."""

    func_name: str
    var_name: str
    lowered: bool
    reason: str
    fastpipe_name: str = ""


@dataclass(frozen=True)
class PosixLoweringResult:
    """Result returned by `lower_posix_pipes_unit`."""

    unit: CLiftUnit
    lowered: Tuple[PosixPipeDecision, ...] = ()
    kept: Tuple[PosixPipeDecision, ...] = ()
    added_includes: Tuple[str, ...] = ()

    @property
    def changed(self) -> bool:
        return len(self.lowered) > 0


def _is_fd_pair_type(ty: CType) -> bool:
    """Return True if `ty` represents `int[2]` (32-bit signed integer array of length 2)."""
    if ty.ptr_depth != 0 or ty.kind != "i32":
        return False
    return ty.array_dims == (2,)


def _match_fd_index(expr: CExpr, var_name: str) -> Optional[int]:
    """If `expr` is `var_name[0]` or `var_name[1]`, return `0` or `1`; else `None`."""
    if not isinstance(expr, CIndex):
        return None
    if not isinstance(expr.base, CIdent) or expr.base.name != var_name:
        return None
    if isinstance(expr.index, CIntLit) and expr.index.value in (0, 1):
        return expr.index.value
    return None


def _expr_mentions_var(expr: Optional[CExpr], var_name: str) -> bool:
    if expr is None:
        return False
    if isinstance(expr, CIdent):
        return expr.name == var_name
    if isinstance(expr, CIndex):
        return _expr_mentions_var(expr.base, var_name) or _expr_mentions_var(expr.index, var_name)
    if isinstance(expr, CUnaryOp):
        return _expr_mentions_var(expr.operand, var_name)
    if isinstance(expr, CBinOp):
        return _expr_mentions_var(expr.left, var_name) or _expr_mentions_var(expr.right, var_name)
    if isinstance(expr, CAssign):
        return _expr_mentions_var(expr.target, var_name) or _expr_mentions_var(expr.value, var_name)
    if isinstance(expr, CCall):
        if _expr_mentions_var(expr.callee, var_name):
            return True
        return any(_expr_mentions_var(a, var_name) for a in expr.args)
    if isinstance(expr, CMember):
        return _expr_mentions_var(expr.base, var_name)
    if isinstance(expr, CCast):
        return _expr_mentions_var(expr.expr, var_name)
    if isinstance(expr, CSizeof):
        return _expr_mentions_var(expr.expr, var_name)
    if isinstance(expr, CTernary):
        return (
            _expr_mentions_var(expr.cond, var_name)
            or _expr_mentions_var(expr.then_expr, var_name)
            or _expr_mentions_var(expr.else_expr, var_name)
        )
    if isinstance(expr, CComma):
        return any(_expr_mentions_var(e, var_name) for e in expr.exprs)
    if isinstance(expr, CInitList):
        return any(_expr_mentions_var(it, var_name) for it in expr.items)
    if isinstance(expr, CBuiltinChooseExpr):
        return (
            _expr_mentions_var(expr.cond, var_name)
            or _expr_mentions_var(expr.then_expr, var_name)
            or _expr_mentions_var(expr.else_expr, var_name)
        )
    if isinstance(expr, CStmtExpr):
        return any(_stmt_mentions_var(s, var_name) for s in expr.block.stmts)
    return False


def _stmt_mentions_var(stmt: Optional[CStmt], var_name: str) -> bool:
    if stmt is None:
        return False
    if isinstance(stmt, CBlock):
        return any(_stmt_mentions_var(s, var_name) for s in stmt.stmts)
    if isinstance(stmt, CVarDecl):
        return _expr_mentions_var(stmt.init, var_name)
    if isinstance(stmt, CExprStmt):
        return _expr_mentions_var(stmt.expr, var_name)
    if isinstance(stmt, CReturn):
        return _expr_mentions_var(stmt.value, var_name)
    if isinstance(stmt, CIf):
        return (
            _expr_mentions_var(stmt.cond, var_name)
            or _stmt_mentions_var(stmt.then_branch, var_name)
            or _stmt_mentions_var(stmt.else_branch, var_name)
        )
    if isinstance(stmt, CFor):
        init_hit = (
            _stmt_mentions_var(stmt.init, var_name)
            if isinstance(stmt.init, CStmt)
            else _expr_mentions_var(stmt.init, var_name)
        )
        return (
            init_hit
            or _expr_mentions_var(stmt.cond, var_name)
            or _expr_mentions_var(stmt.step, var_name)
            or _stmt_mentions_var(stmt.body, var_name)
        )
    if isinstance(stmt, CWhile):
        return _expr_mentions_var(stmt.cond, var_name) or _stmt_mentions_var(stmt.body, var_name)
    if isinstance(stmt, CDoWhile):
        return _stmt_mentions_var(stmt.body, var_name) or _expr_mentions_var(stmt.cond, var_name)
    if isinstance(stmt, CSwitch):
        if _expr_mentions_var(stmt.expr, var_name):
            return True
        for c in stmt.cases:
            if _expr_mentions_var(c.value, var_name):
                return True
            if any(_stmt_mentions_var(s, var_name) for s in c.stmts):
                return True
        return _stmt_mentions_var(stmt.body, var_name)
    if isinstance(stmt, CLabel):
        return _stmt_mentions_var(stmt.stmt, var_name)
    return False


def _callee_name(expr: CExpr) -> Optional[str]:
    if isinstance(expr, CIdent):
        return expr.name
    return None


def _is_escape_call_name(name: str) -> bool:
    if name in _KNOWN_ESCAPE_CALLS:
        return True
    for pref in _KNOWN_ESCAPE_PREFIXES:
        if name.startswith(pref):
            return True
    return False


class _PipeEscapeAnalyzer:
    """Flow-insensitive conservative escape analyzer for one local `int fds[2];`."""

    def __init__(self, var_name: str) -> None:
        self.var_name = var_name
        self.pipe_calls = 0
        self.has_fork = False
        self.escape_reason: Optional[str] = None
        self.shadowed_or_static = False

    def _record_escape(self, reason: str) -> None:
        if self.escape_reason is None:
            self.escape_reason = reason

    def analyze_func(self, fn: CFuncDecl) -> Optional[str]:
        if fn.body is None:
            return "function has no body"
        self._scan_block(fn.body)
        if self.pipe_calls == 0:
            return None  # Not a pipe(fds) variable
        if self.shadowed_or_static:
            return f"`{self.var_name}` is static or initialized"
        if self.escape_reason is not None:
            return self.escape_reason
        if self.has_fork:
            return f"fork/spawn call in function `{fn.name}` with live pipe `{self.var_name}`"
        if self.pipe_calls > 1:
            return f"multiple pipe({self.var_name}) calls for same variable"
        return ""  # Empty string = proved safe to lower!

    def _scan_block(self, block: CBlock) -> None:
        for st in block.stmts:
            self._scan_stmt(st)

    def _scan_stmt(self, stmt: Optional[CStmt]) -> None:
        if stmt is None:
            return
        if isinstance(stmt, CBlock):
            self._scan_block(stmt)
        elif isinstance(stmt, CVarDecl):
            if stmt.name == self.var_name:
                if stmt.is_static or stmt.init is not None:
                    self.shadowed_or_static = True
                return
            self._scan_expr(stmt.init)
        elif isinstance(stmt, CExprStmt):
            self._scan_expr(stmt.expr)
        elif isinstance(stmt, CReturn):
            if _expr_mentions_var(stmt.value, self.var_name):
                self._record_escape(f"escaped to return (`{self.var_name}`)")
            self._scan_expr(stmt.value)
        elif isinstance(stmt, CIf):
            self._scan_expr(stmt.cond)
            self._scan_stmt(stmt.then_branch)
            self._scan_stmt(stmt.else_branch)
        elif isinstance(stmt, CFor):
            if isinstance(stmt.init, CStmt):
                self._scan_stmt(stmt.init)
            else:
                self._scan_expr(stmt.init)
            self._scan_expr(stmt.cond)
            self._scan_expr(stmt.step)
            self._scan_stmt(stmt.body)
        elif isinstance(stmt, CWhile):
            self._scan_expr(stmt.cond)
            self._scan_stmt(stmt.body)
        elif isinstance(stmt, CDoWhile):
            self._scan_stmt(stmt.body)
            self._scan_expr(stmt.cond)
        elif isinstance(stmt, CSwitch):
            self._scan_expr(stmt.expr)
            for c in stmt.cases:
                self._scan_expr(c.value)
                for s in c.stmts:
                    self._scan_stmt(s)
            self._scan_stmt(stmt.body)
        elif isinstance(stmt, CLabel):
            self._scan_stmt(stmt.stmt)

    def _scan_expr(self, expr: Optional[CExpr]) -> None:
        if expr is None:
            return
        if isinstance(expr, CIdent):
            if expr.name == self.var_name:
                self._record_escape(f"bare reference to `{self.var_name}` outside pipe()")
            return
        if isinstance(expr, CUnaryOp):
            if expr.op == "&" and _expr_mentions_var(expr.operand, self.var_name):
                idx = _match_fd_index(expr.operand, self.var_name)
                if idx is not None:
                    self._record_escape(f"address taken (`&{self.var_name}[{idx}]`)")
                else:
                    self._record_escape(f"address taken (`&{self.var_name}`)")
                return
            self._scan_expr(expr.operand)
            return
        if isinstance(expr, CIndex):
            if isinstance(expr.base, CIdent) and expr.base.name == self.var_name:
                idx = _match_fd_index(expr, self.var_name)
                if idx is None:
                    self._record_escape(f"dynamic or out-of-bounds index on `{self.var_name}`")
                else:
                    self._record_escape(f"`{self.var_name}[{idx}]` used outside read/write/close")
                return
            self._scan_expr(expr.base)
            self._scan_expr(expr.index)
            return
        if isinstance(expr, CCall):
            cname = _callee_name(expr.callee)
            if cname in _FORK_CALLS:
                self.has_fork = True
            # Case 1: pipe(fds)
            if cname == "pipe" and len(expr.args) == 1:
                arg0 = expr.args[0]
                if isinstance(arg0, CIdent) and arg0.name == self.var_name:
                    self.pipe_calls += 1
                    return
            # Case 2: read(fds[0], buf, n)
            if cname == "read" and len(expr.args) == 3:
                idx = _match_fd_index(expr.args[0], self.var_name)
                if idx == 0:
                    self._scan_expr(expr.args[1])
                    self._scan_expr(expr.args[2])
                    return
                if idx == 1:
                    self._record_escape(f"read() called on write end `{self.var_name}[1]`")
                    return
            # Case 3: write(fds[1], buf, n)
            if cname == "write" and len(expr.args) == 3:
                idx = _match_fd_index(expr.args[0], self.var_name)
                if idx == 1:
                    self._scan_expr(expr.args[1])
                    self._scan_expr(expr.args[2])
                    return
                if idx == 0:
                    self._record_escape(f"write() called on read end `{self.var_name}[0]`")
                    return
            # Case 4: close(fds[0]) or close(fds[1])
            if cname == "close" and len(expr.args) == 1:
                idx = _match_fd_index(expr.args[0], self.var_name)
                if idx in (0, 1):
                    return
            # Any other call mentioning fds escapes!
            for arg in expr.args:
                if _expr_mentions_var(arg, self.var_name):
                    if cname is not None:
                        if _is_escape_call_name(cname):
                            self._record_escape(f"escaped to {cname}()")
                        else:
                            self._record_escape(f"escaped to unknown call {cname}()")
                    else:
                        self._record_escape(f"escaped to indirect call")
                    return
            self._scan_expr(expr.callee)
            for arg in expr.args:
                self._scan_expr(arg)
            return
        if isinstance(expr, CAssign):
            if _expr_mentions_var(expr.target, self.var_name):
                self._record_escape(f"assigned or copied (`{self.var_name}`)")
                return
            self._scan_expr(expr.target)
            self._scan_expr(expr.value)
            return
        if isinstance(expr, CBinOp):
            self._scan_expr(expr.left)
            self._scan_expr(expr.right)
        elif isinstance(expr, CMember):
            self._scan_expr(expr.base)
        elif isinstance(expr, CCast):
            self._scan_expr(expr.expr)
        elif isinstance(expr, CSizeof):
            self._scan_expr(expr.expr)
        elif isinstance(expr, CTernary):
            self._scan_expr(expr.cond)
            self._scan_expr(expr.then_expr)
            self._scan_expr(expr.else_expr)
        elif isinstance(expr, CComma):
            for e in expr.exprs:
                self._scan_expr(e)
        elif isinstance(expr, CInitList):
            for it in expr.items:
                self._scan_expr(it)
        elif isinstance(expr, CBuiltinChooseExpr):
            self._scan_expr(expr.cond)
            self._scan_expr(expr.then_expr)
            self._scan_expr(expr.else_expr)
        elif isinstance(expr, CStmtExpr):
            self._scan_block(expr.block)


def _rewrite_expr(expr: CExpr, var_to_fp: Dict[str, str]) -> CExpr:
    if isinstance(expr, CCall):
        cname = _callee_name(expr.callee)
        if cname == "pipe" and len(expr.args) == 1 and isinstance(expr.args[0], CIdent):
            fp_name = var_to_fp.get(expr.args[0].name)
            if fp_name is not None:
                return CCall(
                    callee=CIdent(name="zc_fp_buf_init", span=expr.span),
                    args=(
                        CUnaryOp(op="&", operand=CIdent(name=fp_name, span=expr.span), span=expr.span),
                        CIntLit(value=0, raw="0", span=expr.span),
                    ),
                    span=expr.span,
                )
        if cname == "read" and len(expr.args) == 3:
            for vname, fp_name in var_to_fp.items():
                if _match_fd_index(expr.args[0], vname) == 0:
                    return CCall(
                        callee=CIdent(name="zc_fp_buf_read", span=expr.span),
                        args=(
                            CUnaryOp(op="&", operand=CIdent(name=fp_name, span=expr.span), span=expr.span),
                            _rewrite_expr(expr.args[1], var_to_fp),
                            _rewrite_expr(expr.args[2], var_to_fp),
                        ),
                        span=expr.span,
                    )
        if cname == "write" and len(expr.args) == 3:
            for vname, fp_name in var_to_fp.items():
                if _match_fd_index(expr.args[0], vname) == 1:
                    return CCall(
                        callee=CIdent(name="zc_fp_buf_write", span=expr.span),
                        args=(
                            CUnaryOp(op="&", operand=CIdent(name=fp_name, span=expr.span), span=expr.span),
                            _rewrite_expr(expr.args[1], var_to_fp),
                            _rewrite_expr(expr.args[2], var_to_fp),
                        ),
                        span=expr.span,
                    )
        if cname == "close" and len(expr.args) == 1:
            for vname, fp_name in var_to_fp.items():
                idx = _match_fd_index(expr.args[0], vname)
                if idx == 0:
                    return CCall(
                        callee=CIdent(name="zc_fp_buf_close_read", span=expr.span),
                        args=(
                            CUnaryOp(op="&", operand=CIdent(name=fp_name, span=expr.span), span=expr.span),
                        ),
                        span=expr.span,
                    )
                if idx == 1:
                    return CCall(
                        callee=CIdent(name="zc_fp_buf_close_write", span=expr.span),
                        args=(
                            CUnaryOp(op="&", operand=CIdent(name=fp_name, span=expr.span), span=expr.span),
                        ),
                        span=expr.span,
                    )
        return replace(
            expr,
            callee=_rewrite_expr(expr.callee, var_to_fp),
            args=tuple(_rewrite_expr(a, var_to_fp) for a in expr.args),
        )
    if isinstance(expr, CUnaryOp):
        return replace(expr, operand=_rewrite_expr(expr.operand, var_to_fp))
    if isinstance(expr, CBinOp):
        return replace(expr, left=_rewrite_expr(expr.left, var_to_fp), right=_rewrite_expr(expr.right, var_to_fp))
    if isinstance(expr, CAssign):
        return replace(expr, target=_rewrite_expr(expr.target, var_to_fp), value=_rewrite_expr(expr.value, var_to_fp))
    if isinstance(expr, CIndex):
        return replace(expr, base=_rewrite_expr(expr.base, var_to_fp), index=_rewrite_expr(expr.index, var_to_fp))
    if isinstance(expr, CMember):
        return replace(expr, base=_rewrite_expr(expr.base, var_to_fp))
    if isinstance(expr, CCast):
        return replace(expr, expr=_rewrite_expr(expr.expr, var_to_fp))
    if isinstance(expr, CSizeof) and expr.expr is not None:
        return replace(expr, expr=_rewrite_expr(expr.expr, var_to_fp))
    if isinstance(expr, CTernary):
        return replace(
            expr,
            cond=_rewrite_expr(expr.cond, var_to_fp),
            then_expr=_rewrite_expr(expr.then_expr, var_to_fp),
            else_expr=_rewrite_expr(expr.else_expr, var_to_fp),
        )
    if isinstance(expr, CComma):
        return replace(expr, exprs=tuple(_rewrite_expr(e, var_to_fp) for e in expr.exprs))
    if isinstance(expr, CInitList):
        return replace(expr, items=tuple(_rewrite_expr(it, var_to_fp) for it in expr.items))
    if isinstance(expr, CBuiltinChooseExpr):
        return replace(
            expr,
            cond=_rewrite_expr(expr.cond, var_to_fp),
            then_expr=_rewrite_expr(expr.then_expr, var_to_fp),
            else_expr=_rewrite_expr(expr.else_expr, var_to_fp),
        )
    if isinstance(expr, CStmtExpr):
        return replace(expr, block=_rewrite_block(expr.block, var_to_fp))
    return expr


def _rewrite_stmt(stmt: CStmt, var_to_fp: Dict[str, str]) -> CStmt:
    if isinstance(stmt, CBlock):
        return _rewrite_block(stmt, var_to_fp)
    if isinstance(stmt, CVarDecl):
        fp_name = var_to_fp.get(stmt.name)
        if fp_name is not None:
            return CVarDecl(
                name=fp_name,
                type=CType.struct("ZcPosixFastPipeBuf"),
                init=None,
                is_static=False,
                is_const=False,
                span=stmt.span,
            )
        if stmt.init is not None:
            return replace(stmt, init=_rewrite_expr(stmt.init, var_to_fp))
        return stmt
    if isinstance(stmt, CExprStmt):
        return replace(stmt, expr=_rewrite_expr(stmt.expr, var_to_fp))
    if isinstance(stmt, CReturn):
        if stmt.value is not None:
            return replace(stmt, value=_rewrite_expr(stmt.value, var_to_fp))
        return stmt
    if isinstance(stmt, CIf):
        return replace(
            stmt,
            cond=_rewrite_expr(stmt.cond, var_to_fp),
            then_branch=_rewrite_stmt(stmt.then_branch, var_to_fp),
            else_branch=_rewrite_stmt(stmt.else_branch, var_to_fp) if stmt.else_branch is not None else None,
        )
    if isinstance(stmt, CFor):
        new_init = (
            _rewrite_stmt(stmt.init, var_to_fp)
            if isinstance(stmt.init, CStmt)
            else (_rewrite_expr(stmt.init, var_to_fp) if stmt.init is not None else None)
        )
        return replace(
            stmt,
            init=new_init,
            cond=_rewrite_expr(stmt.cond, var_to_fp) if stmt.cond is not None else None,
            step=_rewrite_expr(stmt.step, var_to_fp) if stmt.step is not None else None,
            body=_rewrite_stmt(stmt.body, var_to_fp),
        )
    if isinstance(stmt, CWhile):
        return replace(
            stmt,
            cond=_rewrite_expr(stmt.cond, var_to_fp),
            body=_rewrite_stmt(stmt.body, var_to_fp),
        )
    if isinstance(stmt, CDoWhile):
        return replace(
            stmt,
            body=_rewrite_stmt(stmt.body, var_to_fp),
            cond=_rewrite_expr(stmt.cond, var_to_fp),
        )
    if isinstance(stmt, CSwitch):
        new_cases = tuple(
            CCase(
                value=_rewrite_expr(c.value, var_to_fp) if c.value is not None else None,
                stmts=tuple(_rewrite_stmt(s, var_to_fp) for s in c.stmts),
                is_default=c.is_default,
                falls_through=c.falls_through,
                span=c.span,
            )
            for c in stmt.cases
        )
        return replace(
            stmt,
            expr=_rewrite_expr(stmt.expr, var_to_fp),
            cases=new_cases,
            body=_rewrite_block(stmt.body, var_to_fp) if stmt.body is not None else None,
        )
    if isinstance(stmt, CLabel):
        return replace(stmt, stmt=_rewrite_stmt(stmt.stmt, var_to_fp) if stmt.stmt is not None else None)
    return stmt


def _rewrite_block(block: CBlock, var_to_fp: Dict[str, str]) -> CBlock:
    return replace(block, stmts=tuple(_rewrite_stmt(s, var_to_fp) for s in block.stmts))


def _collect_local_fd_pairs(block: CBlock, counts: Dict[str, int]) -> None:
    for st in block.stmts:
        if isinstance(st, CVarDecl) and _is_fd_pair_type(st.type):
            counts[st.name] = counts.get(st.name, 0) + 1
        elif isinstance(st, CBlock):
            _collect_local_fd_pairs(st, counts)
        elif isinstance(st, CIf):
            if isinstance(st.then_branch, CBlock):
                _collect_local_fd_pairs(st.then_branch, counts)
            if isinstance(st.else_branch, CBlock):
                _collect_local_fd_pairs(st.else_branch, counts)
        elif isinstance(st, CFor):
            if isinstance(st.body, CBlock):
                _collect_local_fd_pairs(st.body, counts)
        elif isinstance(st, (CWhile, CDoWhile)):
            if isinstance(st.body, CBlock):
                _collect_local_fd_pairs(st.body, counts)
        elif isinstance(st, CSwitch) and st.body is not None:
            _collect_local_fd_pairs(st.body, counts)


def lower_posix_pipes_unit(unit: CLiftUnit) -> PosixLoweringResult:
    """Analyze every function in `unit` and lower proved non-escaping `pipe()` calls."""
    lowered: List[PosixPipeDecision] = []
    kept: List[PosixPipeDecision] = []
    new_funcs: List[CFuncDecl] = []

    for fn in unit.functions:
        if fn.body is None:
            new_funcs.append(fn)
            continue

        decl_counts: Dict[str, int] = {}
        _collect_local_fd_pairs(fn.body, decl_counts)
        if not decl_counts:
            new_funcs.append(fn)
            continue

        var_to_fp: Dict[str, str] = {}
        for vname, cnt in decl_counts.items():
            analyzer = _PipeEscapeAnalyzer(vname)
            res = analyzer.analyze_func(fn)
            if res is None:
                continue  # int arr[2] not used with pipe()
            if cnt > 1:
                kept.append(
                    PosixPipeDecision(
                        func_name=fn.name,
                        var_name=vname,
                        lowered=False,
                        reason=f"multiple declarations of `{vname}` in function `{fn.name}`",
                    )
                )
                continue
            if res == "":
                fp_name = f"__zc_fp_{vname}"
                var_to_fp[vname] = fp_name
                lowered.append(
                    PosixPipeDecision(
                        func_name=fn.name,
                        var_name=vname,
                        lowered=True,
                        reason="proved non-escaping (read/write/close only)",
                        fastpipe_name=fp_name,
                    )
                )
            else:
                kept.append(
                    PosixPipeDecision(
                        func_name=fn.name,
                        var_name=vname,
                        lowered=False,
                        reason=res,
                    )
                )

        if var_to_fp:
            new_funcs.append(replace(fn, body=_rewrite_block(fn.body, var_to_fp)))
        else:
            new_funcs.append(fn)

    added_includes: Tuple[str, ...] = ()
    new_includes: Tuple[str, ...] = unit.includes
    if lowered:
        existing: Set[str] = {inc.strip() for inc in unit.includes}
        if FASTPIPE_HEADER not in existing and "zc_posix_fastpipe.h" not in existing:
            new_includes = unit.includes + (FASTPIPE_HEADER,)
            added_includes = (FASTPIPE_HEADER,)

    if lowered:
        new_unit = replace(unit, includes=new_includes, functions=tuple(new_funcs))
    else:
        new_unit = unit

    return PosixLoweringResult(
        unit=new_unit,
        lowered=tuple(lowered),
        kept=tuple(kept),
        added_includes=added_includes,
    )


# ---------------------------------------------------------------------------
# POSIX isolated `fork() + _exit() + waitpid()` -> `ZcPosixFastFork` lowering
# ---------------------------------------------------------------------------

_EXIT_CALLS: frozenset[str] = frozenset({"_exit", "exit"})

_FORBIDDEN_FORK_CHILD_PREFIXES: Tuple[str, ...] = ("exec",)

_FORBIDDEN_FORK_CHILD_CALLS: frozenset[str] = frozenset({
    "chdir",
    "fchdir",
    "chroot",
    "setuid",
    "seteuid",
    "setreuid",
    "setgid",
    "setegid",
    "setregid",
    "setsid",
    "setpgid",
    "umask",
    "signal",
    "sigaction",
    "dup",
    "dup2",
    "dup3",
    "close",
    "open",
    "openat",
    "pipe",
    "pipe2",
    "fork",
    "vfork",
    "clone",
    "posix_spawn",
    "posix_spawnp",
    "socket",
    "connect",
    "bind",
    "listen",
    "accept",
    "kill",
    "raise",
    "abort",
    "system",
    "popen",
    "mmap",
    "munmap",
    "mprotect",
    "pthread_create",
})

_INCDEC_OPS: frozenset[str] = frozenset({"++", "--", "++_post", "--_post", "post++", "post--"})


@dataclass(frozen=True)
class PosixForkDecision:
    """Outcome of strict isolation analysis for a single `fork() + _exit() + waitpid()` site."""

    func_name: str
    pid_var: str
    lowered: bool
    reason: str
    fastfork_name: str = ""


@dataclass(frozen=True)
class PosixForkLoweringResult:
    """Result returned by `lower_posix_forks_unit` / `lower_posix_forks`."""

    unit: CLiftUnit
    lowered: Tuple[PosixForkDecision, ...] = ()
    kept: Tuple[PosixForkDecision, ...] = ()
    added_includes: Tuple[str, ...] = ()

    @property
    def changed(self) -> bool:
        return len(self.lowered) > 0


def _is_zero_int_lit(expr: CExpr) -> bool:
    return isinstance(expr, CIntLit) and expr.value == 0


def _is_fork_call(expr: Optional[CExpr]) -> bool:
    return (
        isinstance(expr, CCall)
        and _callee_name(expr.callee) == "fork"
        and len(expr.args) == 0
    )


def _match_fork_stmt(stmt: CStmt) -> Optional[str]:
    """If `stmt` is `<T> pid = fork();` or `pid = fork();`, return `pid`; else `None`."""
    if isinstance(stmt, CVarDecl) and not stmt.is_static and _is_fork_call(stmt.init):
        return stmt.name
    if (
        isinstance(stmt, CExprStmt)
        and isinstance(stmt.expr, CAssign)
        and stmt.expr.op == "="
        and isinstance(stmt.expr.target, CIdent)
        and _is_fork_call(stmt.expr.value)
    ):
        return stmt.expr.target.name
    return None


def _is_pid_eq_zero(cond: CExpr, pid_var: str) -> bool:
    if isinstance(cond, CBinOp) and cond.op == "==":
        if isinstance(cond.left, CIdent) and cond.left.name == pid_var and _is_zero_int_lit(cond.right):
            return True
        if isinstance(cond.right, CIdent) and cond.right.name == pid_var and _is_zero_int_lit(cond.left):
            return True
    return False


def _is_pid_lt_zero(cond: CExpr, pid_var: str) -> bool:
    if isinstance(cond, CBinOp):
        if cond.op == "<" and isinstance(cond.left, CIdent) and cond.left.name == pid_var and _is_zero_int_lit(cond.right):
            return True
        if cond.op == ">" and isinstance(cond.right, CIdent) and cond.right.name == pid_var and _is_zero_int_lit(cond.left):
            return True
    return False


def _is_waitpid_for_pid(expr: CExpr, pid_var: str) -> bool:
    if not isinstance(expr, CCall):
        return False
    if _callee_name(expr.callee) != "waitpid" or len(expr.args) != 3:
        return False
    arg0 = expr.args[0]
    if not (isinstance(arg0, CIdent) and arg0.name == pid_var):
        return False
    return True


def _is_supported_waitpid_call(expr: CExpr, pid_var: str) -> bool:
    """Return True if `expr` is `waitpid(pid_var, status_ptr, 0)`."""
    if not _is_waitpid_for_pid(expr, pid_var):
        return False
    assert isinstance(expr, CCall)
    return _is_zero_int_lit(expr.args[2])


def _stmt_has_waitpid(stmt: Optional[CStmt], pid_var: str) -> Tuple[bool, bool]:
    """Return `(found_any, found_unsupported_options)` for `waitpid(pid_var, ...)` in `stmt`."""
    if stmt is None:
        return (False, False)
    found = False
    bad_opts = False

    def _visit_expr(e: Optional[CExpr]) -> None:
        nonlocal found, bad_opts
        if e is None:
            return
        if isinstance(e, CCall):
            if _is_waitpid_for_pid(e, pid_var):
                found = True
                if not _is_zero_int_lit(e.args[2]):
                    bad_opts = True
            _visit_expr(e.callee)
            for a in e.args:
                _visit_expr(a)
        elif isinstance(e, CUnaryOp):
            _visit_expr(e.operand)
        elif isinstance(e, CBinOp):
            _visit_expr(e.left)
            _visit_expr(e.right)
        elif isinstance(e, CAssign):
            _visit_expr(e.target)
            _visit_expr(e.value)
        elif isinstance(e, CIndex):
            _visit_expr(e.base)
            _visit_expr(e.index)
        elif isinstance(e, CMember):
            _visit_expr(e.base)
        elif isinstance(e, CCast):
            _visit_expr(e.expr)
        elif isinstance(e, CSizeof):
            _visit_expr(e.expr)
        elif isinstance(e, CTernary):
            _visit_expr(e.cond)
            _visit_expr(e.then_expr)
            _visit_expr(e.else_expr)
        elif isinstance(e, CComma):
            for sub in e.exprs:
                _visit_expr(sub)
        elif isinstance(e, CInitList):
            for it in e.items:
                _visit_expr(it)
        elif isinstance(e, CStmtExpr):
            for s in e.block.stmts:
                f, b = _stmt_has_waitpid(s, pid_var)
                found = found or f
                bad_opts = bad_opts or b

    if isinstance(stmt, CBlock):
        for s in stmt.stmts:
            f, b = _stmt_has_waitpid(s, pid_var)
            found = found or f
            bad_opts = bad_opts or b
    elif isinstance(stmt, CVarDecl):
        _visit_expr(stmt.init)
    elif isinstance(stmt, CExprStmt):
        _visit_expr(stmt.expr)
    elif isinstance(stmt, CReturn):
        _visit_expr(stmt.value)
    elif isinstance(stmt, CIf):
        _visit_expr(stmt.cond)
        f1, b1 = _stmt_has_waitpid(stmt.then_branch, pid_var)
        f2, b2 = _stmt_has_waitpid(stmt.else_branch, pid_var)
        found = found or f1 or f2
        bad_opts = bad_opts or b1 or b2
    elif isinstance(stmt, CFor):
        if isinstance(stmt.init, CStmt):
            f, b = _stmt_has_waitpid(stmt.init, pid_var)
            found = found or f
            bad_opts = bad_opts or b
        else:
            _visit_expr(stmt.init)
        _visit_expr(stmt.cond)
        _visit_expr(stmt.step)
        f, b = _stmt_has_waitpid(stmt.body, pid_var)
        found = found or f
        bad_opts = bad_opts or b
    elif isinstance(stmt, (CWhile, CDoWhile)):
        _visit_expr(stmt.cond)
        f, b = _stmt_has_waitpid(stmt.body, pid_var)
        found = found or f
        bad_opts = bad_opts or b
    elif isinstance(stmt, CSwitch):
        _visit_expr(stmt.expr)
        for c in stmt.cases:
            for s in c.stmts:
                f, b = _stmt_has_waitpid(s, pid_var)
                found = found or f
                bad_opts = bad_opts or b
        f, b = _stmt_has_waitpid(stmt.body, pid_var)
        found = found or f
        bad_opts = bad_opts or b
    elif isinstance(stmt, CLabel):
        f, b = _stmt_has_waitpid(stmt.stmt, pid_var)
        found = found or f
        bad_opts = bad_opts or b
    return (found, bad_opts)


def _is_forbidden_child_call_name(name: str) -> bool:
    if name in _FORBIDDEN_FORK_CHILD_CALLS:
        return True
    for pref in _FORBIDDEN_FORK_CHILD_PREFIXES:
        if name.startswith(pref):
            return True
    return False


def _stmt_always_exits(stmt: CStmt) -> bool:
    """Return True if every path through `stmt` terminates via `_exit(expr)` / `exit(expr)`."""
    if isinstance(stmt, CExprStmt):
        e = stmt.expr
        if isinstance(e, CCall):
            cname = _callee_name(e.callee)
            if cname in _EXIT_CALLS and len(e.args) == 1:
                return True
        return False
    if isinstance(stmt, CBlock):
        if not stmt.stmts:
            return False
        for s in stmt.stmts:
            if isinstance(s, CEmptyStmt):
                continue
            if _stmt_always_exits(s):
                return True
        return _stmt_always_exits(stmt.stmts[-1])
    if isinstance(stmt, CIf):
        if stmt.else_branch is None:
            return False
        return _stmt_always_exits(stmt.then_branch) and _stmt_always_exits(stmt.else_branch)
    return False


class _ForkChildIsolationAnalyzer:
    """Strict AST isolation analyzer for a `fork()` child branch."""

    def __init__(self, global_names: Set[str]) -> None:
        self.global_names = global_names
        self.reason: Optional[str] = None
        self.saw_exit = False

    def _fail(self, reason: str) -> None:
        if self.reason is None:
            self.reason = reason

    def analyze(self, body: CStmt) -> Optional[str]:
        """Return `None` if strictly isolated and terminates via `_exit`/`exit`, else reason."""
        stmts: Tuple[CStmt, ...] = body.stmts if isinstance(body, CBlock) else (body,)
        child_locals: Set[str] = set()
        for s in stmts:
            self._scan_stmt(s, child_locals)
            if self.reason is not None:
                return self.reason
        if not self.saw_exit or not _stmt_always_exits(body):
            return "child body does not unambiguously terminate via _exit() or exit()"
        return None

    def _check_write_target(self, target: CExpr, locals_set: Set[str]) -> None:
        if isinstance(target, CIdent):
            name = target.name
            if name in self.global_names:
                self._fail(f"write to global variable `{name}` in child")
            elif name not in locals_set:
                self._fail(f"write to outer variable `{name}` in child")
            return
        if isinstance(target, CIndex) and isinstance(target.base, CIdent):
            name = target.base.name
            if name in self.global_names:
                self._fail(f"array write to global variable `{name}` in child")
            elif name not in locals_set:
                self._fail(f"array write to outer variable `{name}` in child")
            self._scan_expr(target.index, locals_set)
            return
        self._fail("pointer or indirect write in child")

    def _scan_stmt(self, stmt: Optional[CStmt], locals_set: Set[str]) -> None:
        if stmt is None or self.reason is not None:
            return
        if isinstance(stmt, CEmptyStmt):
            return
        if isinstance(stmt, CBlock):
            inner_locals = set(locals_set)
            for s in stmt.stmts:
                self._scan_stmt(s, inner_locals)
                if self.reason is not None:
                    return
            return
        if isinstance(stmt, CVarDecl):
            if stmt.is_static:
                self._fail(f"static local variable `{stmt.name}` in child")
                return
            if stmt.type.ptr_depth > 0:
                self._fail(f"pointer local variable `{stmt.name}` in child")
                return
            if stmt.init is not None:
                self._scan_expr(stmt.init, locals_set)
            locals_set.add(stmt.name)
            return
        if isinstance(stmt, CExprStmt):
            self._scan_expr(stmt.expr, locals_set)
            return
        if isinstance(stmt, CIf):
            self._scan_expr(stmt.cond, locals_set)
            self._scan_stmt(stmt.then_branch, set(locals_set))
            if stmt.else_branch is not None:
                self._scan_stmt(stmt.else_branch, set(locals_set))
            return
        if isinstance(stmt, CFor):
            inner = set(locals_set)
            if isinstance(stmt.init, CStmt):
                self._scan_stmt(stmt.init, inner)
            else:
                self._scan_expr(stmt.init, inner)
            self._scan_expr(stmt.cond, inner)
            self._scan_expr(stmt.step, inner)
            self._scan_stmt(stmt.body, inner)
            return
        if isinstance(stmt, CWhile):
            self._scan_expr(stmt.cond, locals_set)
            self._scan_stmt(stmt.body, set(locals_set))
            return
        if isinstance(stmt, CDoWhile):
            self._scan_stmt(stmt.body, set(locals_set))
            self._scan_expr(stmt.cond, locals_set)
            return
        if isinstance(stmt, CSwitch):
            self._scan_expr(stmt.expr, locals_set)
            inner = set(locals_set)
            for c in stmt.cases:
                if c.value is not None:
                    self._scan_expr(c.value, inner)
                for s in c.stmts:
                    self._scan_stmt(s, inner)
            if stmt.body is not None:
                self._scan_stmt(stmt.body, inner)
            return
        if isinstance(stmt, (CBreak, CContinue)):
            return
        if isinstance(stmt, CReturn):
            self._fail("return statement inside fork() child")
            return
        if isinstance(stmt, (CGoto, CGotoExpr)):
            self._fail("goto statement inside fork() child")
            return
        if isinstance(stmt, CAsmStmt):
            self._fail("inline assembly inside fork() child")
            return
        if isinstance(stmt, CLabel):
            self._scan_stmt(stmt.stmt, locals_set)
            return
        self._fail(f"unsupported statement `{type(stmt).__name__}` in fork() child")

    def _scan_expr(self, expr: Optional[CExpr], locals_set: Set[str]) -> None:
        if expr is None or self.reason is not None:
            return
        if isinstance(expr, CCall):
            cname = _callee_name(expr.callee)
            if cname is None:
                self._fail("indirect call in fork() child")
                return
            if cname in _EXIT_CALLS and len(expr.args) == 1:
                self.saw_exit = True
                self._scan_expr(expr.args[0], locals_set)
                return
            if _is_forbidden_child_call_name(cname):
                self._fail(f"forbidden call `{cname}()` in fork() child")
                return
            self._fail(f"unknown external call `{cname}()` in fork() child")
            return
        if isinstance(expr, CAssign):
            self._check_write_target(expr.target, locals_set)
            if self.reason is not None:
                return
            self._scan_expr(expr.value, locals_set)
            return
        if isinstance(expr, CUnaryOp):
            if expr.op == "*":
                self._fail("pointer dereference in fork() child")
                return
            if expr.op == "&":
                self._fail("address-of operator in fork() child")
                return
            if expr.op in _INCDEC_OPS:
                self._check_write_target(expr.operand, locals_set)
                return
            self._scan_expr(expr.operand, locals_set)
            return
        if isinstance(expr, CIdent):
            name = expr.name
            if name in self.global_names:
                self._fail(f"read of global variable `{name}` in child")
            elif name not in locals_set:
                self._fail(f"read of outer variable `{name}` in child")
            return
        if isinstance(expr, CIndex):
            if isinstance(expr.base, CIdent):
                name = expr.base.name
                if name in self.global_names:
                    self._fail(f"read of global variable `{name}` in child")
                    return
                if name not in locals_set:
                    self._fail(f"read of outer variable `{name}` in child")
                    return
            else:
                self._scan_expr(expr.base, locals_set)
            self._scan_expr(expr.index, locals_set)
            return
        if isinstance(expr, CBinOp):
            self._scan_expr(expr.left, locals_set)
            self._scan_expr(expr.right, locals_set)
            return
        if isinstance(expr, CMember):
            if expr.is_arrow:
                self._fail("pointer member access in fork() child")
                return
            self._scan_expr(expr.base, locals_set)
            return
        if isinstance(expr, CCast):
            if expr.target_type.ptr_depth > 0:
                self._fail("pointer cast in fork() child")
                return
            self._scan_expr(expr.expr, locals_set)
            return
        if isinstance(expr, CSizeof):
            if expr.expr is not None:
                self._scan_expr(expr.expr, locals_set)
            return
        if isinstance(expr, CTernary):
            self._scan_expr(expr.cond, locals_set)
            self._scan_expr(expr.then_expr, locals_set)
            self._scan_expr(expr.else_expr, locals_set)
            return
        if isinstance(expr, CComma):
            for e in expr.exprs:
                self._scan_expr(e, locals_set)
            return
        if isinstance(expr, CInitList):
            for it in expr.items:
                self._scan_expr(it, locals_set)
            return
        if isinstance(expr, CBuiltinChooseExpr):
            self._scan_expr(expr.cond, locals_set)
            self._scan_expr(expr.then_expr, locals_set)
            self._scan_expr(expr.else_expr, locals_set)
            return
        if isinstance(expr, CStmtExpr):
            self._fail("statement expression in fork() child")
            return


def _rewrite_child_exit_to_return(stmt: CStmt) -> CStmt:
    """Rewrite `_exit(expr)` / `exit(expr)` statements in a proved-isolated child into `return expr;`."""
    if isinstance(stmt, CExprStmt) and isinstance(stmt.expr, CCall):
        cname = _callee_name(stmt.expr.callee)
        if cname in _EXIT_CALLS and len(stmt.expr.args) == 1:
            return CReturn(value=stmt.expr.args[0], span=stmt.span)
        return stmt
    if isinstance(stmt, CBlock):
        return replace(stmt, stmts=tuple(_rewrite_child_exit_to_return(s) for s in stmt.stmts))
    if isinstance(stmt, CIf):
        return replace(
            stmt,
            then_branch=_rewrite_child_exit_to_return(stmt.then_branch),
            else_branch=_rewrite_child_exit_to_return(stmt.else_branch) if stmt.else_branch is not None else None,
        )
    if isinstance(stmt, CFor):
        return replace(stmt, body=_rewrite_child_exit_to_return(stmt.body))
    if isinstance(stmt, CWhile):
        return replace(stmt, body=_rewrite_child_exit_to_return(stmt.body))
    if isinstance(stmt, CDoWhile):
        return replace(stmt, body=_rewrite_child_exit_to_return(stmt.body))
    if isinstance(stmt, CSwitch):
        new_cases = tuple(
            CCase(
                value=c.value,
                stmts=tuple(_rewrite_child_exit_to_return(s) for s in c.stmts),
                is_default=c.is_default,
                falls_through=c.falls_through,
                span=c.span,
            )
            for c in stmt.cases
        )
        return replace(
            stmt,
            cases=new_cases,
            body=replace(
                stmt.body,
                stmts=tuple(_rewrite_child_exit_to_return(s) for s in stmt.body.stmts),
            )
            if stmt.body is not None
            else None,
        )
    if isinstance(stmt, CLabel):
        return replace(
            stmt,
            stmt=_rewrite_child_exit_to_return(stmt.stmt) if stmt.stmt is not None else None,
        )
    return stmt


def _rewrite_waitpid_expr(expr: CExpr, pid_var: str, ff_name: str) -> CExpr:
    if isinstance(expr, CCall):
        if _is_supported_waitpid_call(expr, pid_var):
            return CCall(
                callee=CIdent(name="zc_ff_waitpid", span=expr.span),
                args=(
                    CUnaryOp(op="&", operand=CIdent(name=ff_name, span=expr.span), span=expr.span),
                    expr.args[1],
                    expr.args[2],
                ),
                span=expr.span,
            )
        return replace(
            expr,
            callee=_rewrite_waitpid_expr(expr.callee, pid_var, ff_name),
            args=tuple(_rewrite_waitpid_expr(a, pid_var, ff_name) for a in expr.args),
        )
    if isinstance(expr, CUnaryOp):
        return replace(expr, operand=_rewrite_waitpid_expr(expr.operand, pid_var, ff_name))
    if isinstance(expr, CBinOp):
        return replace(
            expr,
            left=_rewrite_waitpid_expr(expr.left, pid_var, ff_name),
            right=_rewrite_waitpid_expr(expr.right, pid_var, ff_name),
        )
    if isinstance(expr, CAssign):
        return replace(
            expr,
            target=_rewrite_waitpid_expr(expr.target, pid_var, ff_name),
            value=_rewrite_waitpid_expr(expr.value, pid_var, ff_name),
        )
    if isinstance(expr, CIndex):
        return replace(
            expr,
            base=_rewrite_waitpid_expr(expr.base, pid_var, ff_name),
            index=_rewrite_waitpid_expr(expr.index, pid_var, ff_name),
        )
    if isinstance(expr, CMember):
        return replace(expr, base=_rewrite_waitpid_expr(expr.base, pid_var, ff_name))
    if isinstance(expr, CCast):
        return replace(expr, expr=_rewrite_waitpid_expr(expr.expr, pid_var, ff_name))
    if isinstance(expr, CTernary):
        return replace(
            expr,
            cond=_rewrite_waitpid_expr(expr.cond, pid_var, ff_name),
            then_expr=_rewrite_waitpid_expr(expr.then_expr, pid_var, ff_name),
            else_expr=_rewrite_waitpid_expr(expr.else_expr, pid_var, ff_name),
        )
    if isinstance(expr, CComma):
        return replace(expr, exprs=tuple(_rewrite_waitpid_expr(e, pid_var, ff_name) for e in expr.exprs))
    return expr


def _rewrite_waitpid_stmt(stmt: CStmt, pid_var: str, ff_name: str) -> CStmt:
    if isinstance(stmt, CBlock):
        return replace(stmt, stmts=tuple(_rewrite_waitpid_stmt(s, pid_var, ff_name) for s in stmt.stmts))
    if isinstance(stmt, CVarDecl):
        if stmt.init is not None:
            return replace(stmt, init=_rewrite_waitpid_expr(stmt.init, pid_var, ff_name))
        return stmt
    if isinstance(stmt, CExprStmt):
        return replace(stmt, expr=_rewrite_waitpid_expr(stmt.expr, pid_var, ff_name))
    if isinstance(stmt, CReturn):
        if stmt.value is not None:
            return replace(stmt, value=_rewrite_waitpid_expr(stmt.value, pid_var, ff_name))
        return stmt
    if isinstance(stmt, CIf):
        return replace(
            stmt,
            cond=_rewrite_waitpid_expr(stmt.cond, pid_var, ff_name),
            then_branch=_rewrite_waitpid_stmt(stmt.then_branch, pid_var, ff_name),
            else_branch=_rewrite_waitpid_stmt(stmt.else_branch, pid_var, ff_name)
            if stmt.else_branch is not None
            else None,
        )
    if isinstance(stmt, CFor):
        new_init = (
            _rewrite_waitpid_stmt(stmt.init, pid_var, ff_name)
            if isinstance(stmt.init, CStmt)
            else (_rewrite_waitpid_expr(stmt.init, pid_var, ff_name) if stmt.init is not None else None)
        )
        return replace(
            stmt,
            init=new_init,
            cond=_rewrite_waitpid_expr(stmt.cond, pid_var, ff_name) if stmt.cond is not None else None,
            step=_rewrite_waitpid_expr(stmt.step, pid_var, ff_name) if stmt.step is not None else None,
            body=_rewrite_waitpid_stmt(stmt.body, pid_var, ff_name),
        )
    if isinstance(stmt, (CWhile, CDoWhile)):
        return replace(
            stmt,
            cond=_rewrite_waitpid_expr(stmt.cond, pid_var, ff_name),
            body=_rewrite_waitpid_stmt(stmt.body, pid_var, ff_name),
        )
    if isinstance(stmt, CLabel):
        return replace(
            stmt,
            stmt=_rewrite_waitpid_stmt(stmt.stmt, pid_var, ff_name) if stmt.stmt is not None else None,
        )
    return stmt


def _build_child_helper_func(helper_name: str, child_body: CStmt) -> CFuncDecl:
    """Build `static int helper_name(void *__zc_unused_ctx) { (void)__zc_unused_ctx; ... }`."""
    rewritten = _rewrite_child_exit_to_return(child_body)
    body_stmts: Tuple[CStmt, ...] = rewritten.stmts if isinstance(rewritten, CBlock) else (rewritten,)
    silence_unused = CExprStmt(
        expr=CCast(
            target_type=CType.prim("void"),
            expr=CIdent(name="__zc_unused_ctx"),
        )
    )
    return CFuncDecl(
        name=helper_name,
        ret_type=CType.prim("i32"),
        params=(CParam(name="__zc_unused_ctx", type=CType.prim("void", ptr_depth=1)),),
        body=CBlock(stmts=(silence_unused,) + body_stmts),
        is_static=True,
    )


def lower_posix_forks_unit(unit: CLiftUnit) -> PosixForkLoweringResult:
    """Analyze every function in `unit` and lower proved-isolated `fork() + _exit() + waitpid()`."""
    global_names: Set[str] = {gv.name for gv in unit.globals}
    lowered: List[PosixForkDecision] = []
    kept: List[PosixForkDecision] = []
    helper_funcs: List[CFuncDecl] = []
    new_funcs: List[CFuncDecl] = []
    helper_seq = 0

    for fn in unit.functions:
        if fn.body is None:
            new_funcs.append(fn)
            continue

        stmts = list(fn.body.stmts)
        out_stmts: List[CStmt] = []
        changed_fn = False
        i = 0
        n = len(stmts)
        while i < n:
            st = stmts[i]
            pid_var = _match_fork_stmt(st)
            if pid_var is None:
                out_stmts.append(st)
                i += 1
                continue

            # Look for optional `if (pid < 0) { ... }` followed by `if (pid == 0) { ... }`
            j = i + 1
            err_guard_stmts: List[CStmt] = []
            if j < n and isinstance(stmts[j], CIf) and _is_pid_lt_zero(stmts[j].cond, pid_var):
                err_guard_stmts.append(stmts[j])
                j += 1

            if j >= n or not isinstance(stmts[j], CIf) or not _is_pid_eq_zero(stmts[j].cond, pid_var):
                kept.append(
                    PosixForkDecision(
                        func_name=fn.name,
                        pid_var=pid_var,
                        lowered=False,
                        reason=f"fork() result `{pid_var}` not immediately guarded by `if ({pid_var} == 0)`",
                    )
                )
                out_stmts.append(st)
                i += 1
                continue

            if_node = stmts[j]
            analyzer = _ForkChildIsolationAnalyzer(global_names)
            fail_reason = analyzer.analyze(if_node.then_branch)
            if fail_reason is not None:
                kept.append(
                    PosixForkDecision(
                        func_name=fn.name,
                        pid_var=pid_var,
                        lowered=False,
                        reason=fail_reason,
                    )
                )
                out_stmts.append(st)
                i += 1
                continue

            # Verify waitpid(pid, &status, 0) appears after the child branch in the same block
            found_wp = False
            bad_wp_opts = False
            for k in range(j + 1, n):
                f_k, b_k = _stmt_has_waitpid(stmts[k], pid_var)
                found_wp = found_wp or f_k
                bad_wp_opts = bad_wp_opts or b_k
            if not found_wp:
                kept.append(
                    PosixForkDecision(
                        func_name=fn.name,
                        pid_var=pid_var,
                        lowered=False,
                        reason=f"missing waitpid({pid_var}, &status, 0) after fork()",
                    )
                )
                out_stmts.append(st)
                i += 1
                continue
            if bad_wp_opts:
                kept.append(
                    PosixForkDecision(
                        func_name=fn.name,
                        pid_var=pid_var,
                        lowered=False,
                        reason=f"unsupported waitpid({pid_var}, ..., options != 0) flags",
                    )
                )
                out_stmts.append(st)
                i += 1
                continue

            # Proved isolated! Build helper and rewrite fork() / if (pid == 0) / waitpid().
            helper_seq += 1
            helper_name = f"__zc_ff_child_{fn.name}_{helper_seq}"
            ff_name = f"__zc_ff_{pid_var}_{helper_seq}"
            helper_funcs.append(_build_child_helper_func(helper_name, if_node.then_branch))

            run_call = CCall(
                callee=CIdent(name="zc_ff_run_isolated", span=st.span),
                args=(
                    CIdent(name=helper_name, span=st.span),
                    CCast(target_type=CType.prim("void", ptr_depth=1), expr=CIntLit(value=0, raw="0", span=st.span)),
                    CIntLit(value=helper_seq, raw=str(helper_seq), span=st.span),
                ),
                span=st.span,
            )
            ff_decl = CVarDecl(
                name=ff_name,
                type=CType.struct("ZcPosixFastFork"),
                init=run_call,
                is_static=False,
                is_const=False,
                span=st.span,
            )
            fake_pid_expr = CMember(
                base=CIdent(name=ff_name, span=st.span),
                field="fake_pid",
                is_arrow=False,
                span=st.span,
            )
            if isinstance(st, CVarDecl):
                pid_assign: CStmt = replace(st, init=fake_pid_expr)
            else:
                assert isinstance(st, CExprStmt) and isinstance(st.expr, CAssign)
                pid_assign = CExprStmt(
                    expr=replace(st.expr, value=fake_pid_expr),
                    span=st.span,
                )

            out_stmts.append(ff_decl)
            out_stmts.append(pid_assign)
            out_stmts.extend(err_guard_stmts)
            if if_node.else_branch is not None:
                out_stmts.append(if_node.else_branch)

            # Rewrite remaining statements' waitpid(pid, &status, 0) -> zc_ff_waitpid(&ff, &status, 0)
            for k in range(j + 1, n):
                stmts[k] = _rewrite_waitpid_stmt(stmts[k], pid_var, ff_name)

            lowered.append(
                PosixForkDecision(
                    func_name=fn.name,
                    pid_var=pid_var,
                    lowered=True,
                    reason="proved isolated child (locals + pure ops + _exit/exit only)",
                    fastfork_name=ff_name,
                )
            )
            changed_fn = True
            i = j + 1

        if changed_fn:
            new_funcs.append(replace(fn, body=replace(fn.body, stmts=tuple(out_stmts))))
        else:
            new_funcs.append(fn)

    added_includes: Tuple[str, ...] = ()
    new_includes: Tuple[str, ...] = unit.includes
    if lowered:
        existing: Set[str] = {inc.strip() for inc in unit.includes}
        if FASTFORK_HEADER not in existing and "zc_posix_fastfork.h" not in existing:
            new_includes = unit.includes + (FASTFORK_HEADER,)
            added_includes = (FASTFORK_HEADER,)

    if lowered:
        # Emit static child helpers before functions that reference them.
        new_unit = replace(unit, includes=new_includes, functions=tuple(helper_funcs + new_funcs))
    else:
        new_unit = unit

    return PosixForkLoweringResult(
        unit=new_unit,
        lowered=tuple(lowered),
        kept=tuple(kept),
        added_includes=added_includes,
    )


def lower_posix_forks(unit: CLiftUnit) -> PosixForkLoweringResult:
    """Alias for `lower_posix_forks_unit`."""
    return lower_posix_forks_unit(unit)
