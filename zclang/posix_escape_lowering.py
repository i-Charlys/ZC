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
    CAlignof,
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
FASTIPC_HEADER = '"zc_posix_fastipc.h"'
FASTSYNC_HEADER = '"zc_posix_fastsync.h"'
FASTTMP_HEADER = '"zc_posix_fasttmp.h"'

# ---------------------------------------------------------------------------
# POSIX.1-2017 Syscall Escape / Lowering Tier Catalog (Honest Classification)
# ---------------------------------------------------------------------------

POSIX_SYSCALL_CATALOG: Dict[str, str] = {
    # ZERO_SYSCALL_PROVED (when local escape / isolation proof succeeds)
    "pipe": "ZERO_SYSCALL_PROVED",
    "fork": "KERNEL_REQUIRED",
    "waitpid": "KERNEL_REQUIRED",
    "_exit": "KERNEL_REQUIRED",
    "socketpair": "ZERO_SYSCALL_PROVED",
    "mmap": "ZERO_SYSCALL_PROVED",
    "munmap": "ZERO_SYSCALL_PROVED",
    "pthread_mutex_init": "ZERO_SYSCALL_PROVED",
    "pthread_mutex_lock": "ZERO_SYSCALL_PROVED",
    "pthread_mutex_trylock": "ZERO_SYSCALL_PROVED",
    "pthread_mutex_unlock": "ZERO_SYSCALL_PROVED",
    "pthread_mutex_destroy": "ZERO_SYSCALL_PROVED",
    "getpid": "ZERO_SYSCALL_PROVED",
    "getuid": "ZERO_SYSCALL_PROVED",
    "getgid": "ZERO_SYSCALL_PROVED",
    "mkstemp": "ZERO_SYSCALL_PROVED",
    "tmpfile": "ZERO_SYSCALL_PROVED",
    "pread": "ZERO_SYSCALL_PROVED",
    "pwrite": "ZERO_SYSCALL_PROVED",
    "lseek": "ZERO_SYSCALL_PROVED",
    "ftruncate": "ZERO_SYSCALL_PROVED",
    # HOIST_CONTROL_PLANE (cold setup / vDSO / zero-copy channel creation)
    "open": "HOIST_CONTROL_PLANE",
    "openat": "HOIST_CONTROL_PLANE",
    "memfd_create": "HOIST_CONTROL_PLANE",
    "shm_open": "HOIST_CONTROL_PLANE",
    "clock_gettime": "HOIST_CONTROL_PLANE",
    "AF_XDP": "HOIST_CONTROL_PLANE",
    "io_uring_setup": "HOIST_CONTROL_PLANE",
    # KERNEL_REQUIRED (must stay on OS kernel syscall path)
    "execve": "KERNEL_REQUIRED",
    "execvp": "KERNEL_REQUIRED",
    "execl": "KERNEL_REQUIRED",
    "execlp": "KERNEL_REQUIRED",
    "execv": "KERNEL_REQUIRED",
    "dup": "KERNEL_REQUIRED",
    "dup2": "KERNEL_REQUIRED",
    "dup3": "KERNEL_REQUIRED",
    "epoll_create": "KERNEL_REQUIRED",
    "epoll_create1": "KERNEL_REQUIRED",
    "epoll_ctl": "KERNEL_REQUIRED",
    "epoll_wait": "KERNEL_REQUIRED",
    "epoll_pwait": "KERNEL_REQUIRED",
    "poll": "KERNEL_REQUIRED",
    "ppoll": "KERNEL_REQUIRED",
    "select": "KERNEL_REQUIRED",
    "pselect": "KERNEL_REQUIRED",
    "fcntl": "KERNEL_REQUIRED",
    "ioctl": "KERNEL_REQUIRED",
    "sendmsg": "KERNEL_REQUIRED",
    "recvmsg": "KERNEL_REQUIRED",
    "connect": "KERNEL_REQUIRED",
    "bind": "KERNEL_REQUIRED",
    "listen": "KERNEL_REQUIRED",
    "accept": "KERNEL_REQUIRED",
    "accept4": "KERNEL_REQUIRED",
    "chdir": "KERNEL_REQUIRED",
    "fchdir": "KERNEL_REQUIRED",
    "chroot": "KERNEL_REQUIRED",
    "setuid": "KERNEL_REQUIRED",
    "seteuid": "KERNEL_REQUIRED",
    "setreuid": "KERNEL_REQUIRED",
    "setgid": "KERNEL_REQUIRED",
    "setegid": "KERNEL_REQUIRED",
    "setregid": "KERNEL_REQUIRED",
    "setsid": "KERNEL_REQUIRED",
    "setpgid": "KERNEL_REQUIRED",
    "signal": "KERNEL_REQUIRED",
    "sigaction": "KERNEL_REQUIRED",
    "mprotect": "KERNEL_REQUIRED",
    "chmod": "KERNEL_REQUIRED",
    "fchmod": "KERNEL_REQUIRED",
    "chown": "KERNEL_REQUIRED",
    "fchown": "KERNEL_REQUIRED",
    "unlink": "KERNEL_REQUIRED",
    "unlinkat": "KERNEL_REQUIRED",
    "rename": "KERNEL_REQUIRED",
    "renameat": "KERNEL_REQUIRED",
    "fsync": "KERNEL_REQUIRED",
    "fdatasync": "KERNEL_REQUIRED",
    "kill": "KERNEL_REQUIRED",
}


def posix_catalog_summary() -> Dict[str, int]:
    """Return honest per-tier counts across `POSIX_SYSCALL_CATALOG`."""
    counts: Dict[str, int] = {
        "ZERO_SYSCALL_PROVED": 0,
        "HOIST_CONTROL_PLANE": 0,
        "KERNEL_REQUIRED": 0,
    }
    for tier in POSIX_SYSCALL_CATALOG.values():
        counts[tier] = counts.get(tier, 0) + 1
    counts["total"] = len(POSIX_SYSCALL_CATALOG)
    return counts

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
    if isinstance(expr, (CSizeof, CAlignof)):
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
    if isinstance(stmt, CCase):
        return _expr_mentions_var(stmt.value, var_name) or any(
            _stmt_mentions_var(s, var_name) for s in stmt.stmts
        )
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
        elif isinstance(stmt, CCase):
            self._scan_expr(stmt.value)
            for s in stmt.stmts:
                self._scan_stmt(s)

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
        elif isinstance(expr, (CSizeof, CAlignof)):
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
    if isinstance(expr, (CSizeof, CAlignof)) and expr.expr is not None:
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
    if isinstance(stmt, CCase):
        return CCase(
            value=_rewrite_expr(stmt.value, var_to_fp) if stmt.value is not None else None,
            stmts=tuple(_rewrite_stmt(s, var_to_fp) for s in stmt.stmts),
            is_default=stmt.is_default,
            falls_through=stmt.falls_through,
            span=stmt.span,
        )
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
        elif isinstance(e, (CSizeof, CAlignof)):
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
    elif isinstance(stmt, CCase):
        _visit_expr(stmt.value)
        for s in stmt.stmts:
            f, b = _stmt_has_waitpid(s, pid_var)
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
        if isinstance(stmt, CCase):
            if stmt.value is not None:
                self._scan_expr(stmt.value, locals_set)
            for s in stmt.stmts:
                self._scan_stmt(s, locals_set)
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
        if isinstance(expr, (CSizeof, CAlignof)):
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
    if isinstance(stmt, CCase):
        return CCase(
            value=stmt.value,
            stmts=tuple(_rewrite_child_exit_to_return(s) for s in stmt.stmts),
            is_default=stmt.is_default,
            falls_through=stmt.falls_through,
            span=stmt.span,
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
    if isinstance(stmt, CCase):
        return CCase(
            value=_rewrite_waitpid_expr(stmt.value, pid_var, ff_name) if stmt.value is not None else None,
            stmts=tuple(_rewrite_waitpid_stmt(s, pid_var, ff_name) for s in stmt.stmts),
            is_default=stmt.is_default,
            falls_through=stmt.falls_through,
            span=stmt.span,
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


def _add_include_once(includes: Tuple[str, ...], header: str) -> Tuple[Tuple[str, ...], Tuple[str, ...]]:
    bare = header.strip().strip('"').strip("<>")
    existing: Set[str] = {inc.strip() for inc in includes}
    if header in existing or bare in existing:
        return includes, ()
    return includes + (header,), (header,)


def _is_null_like_expr(expr: CExpr) -> bool:
    if isinstance(expr, CIntLit) and expr.value == 0:
        return True
    if isinstance(expr, CIdent) and expr.name == "NULL":
        return True
    if isinstance(expr, CCast) and expr.target_type.ptr_depth > 0:
        return _is_null_like_expr(expr.expr)
    return False


def _is_neg_one_lit(expr: CExpr) -> bool:
    if isinstance(expr, CIntLit) and expr.value == -1:
        return True
    if isinstance(expr, CUnaryOp) and expr.op == "-" and isinstance(expr.operand, CIntLit) and expr.operand.value == 1:
        return True
    return False


def _collect_or_flags(expr: CExpr) -> Optional[frozenset[str]]:
    if isinstance(expr, CIdent):
        return frozenset({expr.name})
    if isinstance(expr, CBinOp) and expr.op == "|":
        left = _collect_or_flags(expr.left)
        right = _collect_or_flags(expr.right)
        if left is not None and right is not None:
            return left | right
    return None


def _is_ident_in_set(expr: CExpr, names: frozenset[str]) -> bool:
    return isinstance(expr, CIdent) and expr.name in names


def _is_pthread_mutex_type(ty: CType) -> bool:
    if ty.ptr_depth != 0 or ty.array_dims:
        return False
    cname = (ty.c_name or "").strip()
    tname = (ty.name or "").strip()
    return cname == "pthread_mutex_t" or tname == "pthread_mutex_t"


def _is_addr_of_var(expr: CExpr, var_name: str) -> bool:
    return (
        isinstance(expr, CUnaryOp)
        and expr.op == "&"
        and isinstance(expr.operand, CIdent)
        and expr.operand.name == var_name
    )


def _rewrite_stmt_with_expr_fn(stmt: CStmt, expr_fn) -> CStmt:
    if isinstance(stmt, CBlock):
        return replace(stmt, stmts=tuple(_rewrite_stmt_with_expr_fn(s, expr_fn) for s in stmt.stmts))
    if isinstance(stmt, CVarDecl):
        if stmt.init is not None:
            return replace(stmt, init=expr_fn(stmt.init))
        return stmt
    if isinstance(stmt, CExprStmt):
        return replace(stmt, expr=expr_fn(stmt.expr))
    if isinstance(stmt, CReturn):
        if stmt.value is not None:
            return replace(stmt, value=expr_fn(stmt.value))
        return stmt
    if isinstance(stmt, CIf):
        return replace(
            stmt,
            cond=expr_fn(stmt.cond),
            then_branch=_rewrite_stmt_with_expr_fn(stmt.then_branch, expr_fn),
            else_branch=_rewrite_stmt_with_expr_fn(stmt.else_branch, expr_fn) if stmt.else_branch is not None else None,
        )
    if isinstance(stmt, CFor):
        new_init = (
            _rewrite_stmt_with_expr_fn(stmt.init, expr_fn)
            if isinstance(stmt.init, CStmt)
            else (expr_fn(stmt.init) if stmt.init is not None else None)
        )
        return replace(
            stmt,
            init=new_init,
            cond=expr_fn(stmt.cond) if stmt.cond is not None else None,
            step=expr_fn(stmt.step) if stmt.step is not None else None,
            body=_rewrite_stmt_with_expr_fn(stmt.body, expr_fn),
        )
    if isinstance(stmt, CWhile):
        return replace(stmt, cond=expr_fn(stmt.cond), body=_rewrite_stmt_with_expr_fn(stmt.body, expr_fn))
    if isinstance(stmt, CDoWhile):
        return replace(stmt, body=_rewrite_stmt_with_expr_fn(stmt.body, expr_fn), cond=expr_fn(stmt.cond))
    if isinstance(stmt, CSwitch):
        new_cases = tuple(
            CCase(
                value=expr_fn(c.value) if c.value is not None else None,
                stmts=tuple(_rewrite_stmt_with_expr_fn(s, expr_fn) for s in c.stmts),
                is_default=c.is_default,
                falls_through=c.falls_through,
                span=c.span,
            )
            for c in stmt.cases
        )
        return replace(
            stmt,
            expr=expr_fn(stmt.expr),
            cases=new_cases,
            body=_rewrite_stmt_with_expr_fn(stmt.body, expr_fn) if stmt.body is not None else None,
        )
    if isinstance(stmt, CLabel):
        return replace(stmt, stmt=_rewrite_stmt_with_expr_fn(stmt.stmt, expr_fn) if stmt.stmt is not None else None)
    if isinstance(stmt, CCase):
        return CCase(
            value=expr_fn(stmt.value) if stmt.value is not None else None,
            stmts=tuple(_rewrite_stmt_with_expr_fn(s, expr_fn) for s in stmt.stmts),
            is_default=stmt.is_default,
            falls_through=stmt.falls_through,
            span=stmt.span,
        )
    return stmt


# ---------------------------------------------------------------------------
# 3. POSIX non-escaping `socketpair()` -> `ZcPosixFastSockPairBuf`
# ---------------------------------------------------------------------------

_SP_DOMAINS: frozenset[str] = frozenset({"AF_UNIX", "AF_LOCAL"})
_SP_TYPES: frozenset[str] = frozenset({"SOCK_STREAM", "SOCK_DGRAM"})


@dataclass(frozen=True)
class PosixSocketPairDecision:
    func_name: str
    var_name: str
    lowered: bool
    reason: str
    fastsockpair_name: str = ""


@dataclass(frozen=True)
class PosixSocketPairLoweringResult:
    unit: CLiftUnit
    lowered: Tuple[PosixSocketPairDecision, ...] = ()
    kept: Tuple[PosixSocketPairDecision, ...] = ()
    added_includes: Tuple[str, ...] = ()

    @property
    def changed(self) -> bool:
        return len(self.lowered) > 0


def _is_socketpair_call_for(expr: CExpr, var_name: str) -> bool:
    if not isinstance(expr, CCall) or _callee_name(expr.callee) != "socketpair" or len(expr.args) != 4:
        return False
    arg3 = expr.args[3]
    return isinstance(arg3, CIdent) and arg3.name == var_name


def _is_supported_socketpair_call(expr: CCall) -> bool:
    return (
        _is_ident_in_set(expr.args[0], _SP_DOMAINS)
        and _is_ident_in_set(expr.args[1], _SP_TYPES)
        and _is_zero_int_lit(expr.args[2])
    )


class _SocketPairEscapeAnalyzer:
    def __init__(self, var_name: str) -> None:
        self.var_name = var_name
        self.sp_calls = 0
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
        if self.sp_calls == 0:
            return None
        if self.shadowed_or_static:
            return f"`{self.var_name}` is static or initialized"
        if self.escape_reason is not None:
            return self.escape_reason
        if self.has_fork:
            return f"fork/spawn call in function `{fn.name}` with live socketpair `{self.var_name}`"
        if self.sp_calls > 1:
            return f"multiple socketpair({self.var_name}) calls for same variable"
        return ""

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
        elif isinstance(stmt, (CWhile, CDoWhile)):
            self._scan_expr(stmt.cond)
            self._scan_stmt(stmt.body)
        elif isinstance(stmt, CSwitch):
            self._scan_expr(stmt.expr)
            for c in stmt.cases:
                self._scan_expr(c.value)
                for s in c.stmts:
                    self._scan_stmt(s)
            self._scan_stmt(stmt.body)
        elif isinstance(stmt, CLabel):
            self._scan_stmt(stmt.stmt)
        elif isinstance(stmt, CCase):
            self._scan_expr(stmt.value)
            for s in stmt.stmts:
                self._scan_stmt(s)

    def _scan_expr(self, expr: Optional[CExpr]) -> None:
        if expr is None:
            return
        if isinstance(expr, CIdent):
            if expr.name == self.var_name:
                self._record_escape(f"bare reference to `{self.var_name}` outside socketpair()")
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
                    self._record_escape(f"`{self.var_name}[{idx}]` used outside read/write/send/recv/close")
                return
            self._scan_expr(expr.base)
            self._scan_expr(expr.index)
            return
        if isinstance(expr, CCall):
            cname = _callee_name(expr.callee)
            if cname in _FORK_CALLS:
                self.has_fork = True
            if _is_socketpair_call_for(expr, self.var_name):
                self.sp_calls += 1
                if not _is_supported_socketpair_call(expr):
                    self._record_escape("unsupported socketpair() domain/type/protocol")
                return
            if cname in ("read", "write") and len(expr.args) == 3:
                idx = _match_fd_index(expr.args[0], self.var_name)
                if idx in (0, 1):
                    self._scan_expr(expr.args[1])
                    self._scan_expr(expr.args[2])
                    return
            if cname in ("send", "recv") and len(expr.args) == 4:
                idx = _match_fd_index(expr.args[0], self.var_name)
                if idx in (0, 1):
                    if not _is_zero_int_lit(expr.args[3]):
                        self._record_escape(f"unsupported flags in {cname}() on `{self.var_name}[{idx}]`")
                        return
                    self._scan_expr(expr.args[1])
                    self._scan_expr(expr.args[2])
                    return
            if cname == "close" and len(expr.args) == 1:
                idx = _match_fd_index(expr.args[0], self.var_name)
                if idx in (0, 1):
                    return
            for arg in expr.args:
                if _expr_mentions_var(arg, self.var_name):
                    if cname is not None:
                        if _is_escape_call_name(cname):
                            self._record_escape(f"escaped to {cname}()")
                        else:
                            self._record_escape(f"escaped to unknown call {cname}()")
                    else:
                        self._record_escape("escaped to indirect call")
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
        elif isinstance(expr, (CSizeof, CAlignof)):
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


def _rewrite_socketpair_expr(expr: CExpr, var_to_fsp: Dict[str, str]) -> CExpr:
    if isinstance(expr, CCall):
        cname = _callee_name(expr.callee)
        if cname == "socketpair" and len(expr.args) == 4 and isinstance(expr.args[3], CIdent):
            fsp_name = var_to_fsp.get(expr.args[3].name)
            if fsp_name is not None:
                return CCall(
                    callee=CIdent(name="zc_fsp_buf_init", span=expr.span),
                    args=(
                        CUnaryOp(op="&", operand=CIdent(name=fsp_name, span=expr.span), span=expr.span),
                        CIntLit(value=0, raw="0", span=expr.span),
                    ),
                    span=expr.span,
                )
        if cname in ("send", "write") and len(expr.args) >= 3:
            for vname, fsp_name in var_to_fsp.items():
                idx = _match_fd_index(expr.args[0], vname)
                if idx in (0, 1):
                    return CCall(
                        callee=CIdent(name="zc_fsp_send", span=expr.span),
                        args=(
                            CUnaryOp(op="&", operand=CIdent(name=fsp_name, span=expr.span), span=expr.span),
                            CIntLit(value=idx, raw=str(idx), span=expr.span),
                            _rewrite_socketpair_expr(expr.args[1], var_to_fsp),
                            _rewrite_socketpair_expr(expr.args[2], var_to_fsp),
                        ),
                        span=expr.span,
                    )
        if cname in ("recv", "read") and len(expr.args) >= 3:
            for vname, fsp_name in var_to_fsp.items():
                idx = _match_fd_index(expr.args[0], vname)
                if idx in (0, 1):
                    return CCall(
                        callee=CIdent(name="zc_fsp_recv", span=expr.span),
                        args=(
                            CUnaryOp(op="&", operand=CIdent(name=fsp_name, span=expr.span), span=expr.span),
                            CIntLit(value=idx, raw=str(idx), span=expr.span),
                            _rewrite_socketpair_expr(expr.args[1], var_to_fsp),
                            _rewrite_socketpair_expr(expr.args[2], var_to_fsp),
                        ),
                        span=expr.span,
                    )
        if cname == "close" and len(expr.args) == 1:
            for vname, fsp_name in var_to_fsp.items():
                idx = _match_fd_index(expr.args[0], vname)
                if idx in (0, 1):
                    return CCall(
                        callee=CIdent(name="zc_fsp_close", span=expr.span),
                        args=(
                            CUnaryOp(op="&", operand=CIdent(name=fsp_name, span=expr.span), span=expr.span),
                            CIntLit(value=idx, raw=str(idx), span=expr.span),
                        ),
                        span=expr.span,
                    )
        return replace(
            expr,
            callee=_rewrite_socketpair_expr(expr.callee, var_to_fsp),
            args=tuple(_rewrite_socketpair_expr(a, var_to_fsp) for a in expr.args),
        )
    if isinstance(expr, CUnaryOp):
        return replace(expr, operand=_rewrite_socketpair_expr(expr.operand, var_to_fsp))
    if isinstance(expr, CBinOp):
        return replace(
            expr,
            left=_rewrite_socketpair_expr(expr.left, var_to_fsp),
            right=_rewrite_socketpair_expr(expr.right, var_to_fsp),
        )
    if isinstance(expr, CAssign):
        return replace(
            expr,
            target=_rewrite_socketpair_expr(expr.target, var_to_fsp),
            value=_rewrite_socketpair_expr(expr.value, var_to_fsp),
        )
    if isinstance(expr, CIndex):
        return replace(
            expr,
            base=_rewrite_socketpair_expr(expr.base, var_to_fsp),
            index=_rewrite_socketpair_expr(expr.index, var_to_fsp),
        )
    if isinstance(expr, CMember):
        return replace(expr, base=_rewrite_socketpair_expr(expr.base, var_to_fsp))
    if isinstance(expr, CCast):
        return replace(expr, expr=_rewrite_socketpair_expr(expr.expr, var_to_fsp))
    if isinstance(expr, CTernary):
        return replace(
            expr,
            cond=_rewrite_socketpair_expr(expr.cond, var_to_fsp),
            then_expr=_rewrite_socketpair_expr(expr.then_expr, var_to_fsp),
            else_expr=_rewrite_socketpair_expr(expr.else_expr, var_to_fsp),
        )
    if isinstance(expr, CComma):
        return replace(expr, exprs=tuple(_rewrite_socketpair_expr(e, var_to_fsp) for e in expr.exprs))
    return expr


def _rewrite_socketpair_stmt(stmt: CStmt, var_to_fsp: Dict[str, str]) -> CStmt:
    if isinstance(stmt, CVarDecl):
        fsp_name = var_to_fsp.get(stmt.name)
        if fsp_name is not None:
            return CVarDecl(
                name=fsp_name,
                type=CType.struct("ZcPosixFastSockPairBuf"),
                init=None,
                is_static=False,
                is_const=False,
                span=stmt.span,
            )
        if stmt.init is not None:
            return replace(stmt, init=_rewrite_socketpair_expr(stmt.init, var_to_fsp))
        return stmt
    if isinstance(stmt, CBlock):
        return replace(stmt, stmts=tuple(_rewrite_socketpair_stmt(s, var_to_fsp) for s in stmt.stmts))
    if isinstance(stmt, CIf):
        return replace(
            stmt,
            cond=_rewrite_socketpair_expr(stmt.cond, var_to_fsp),
            then_branch=_rewrite_socketpair_stmt(stmt.then_branch, var_to_fsp),
            else_branch=_rewrite_socketpair_stmt(stmt.else_branch, var_to_fsp) if stmt.else_branch is not None else None,
        )
    if isinstance(stmt, CFor):
        new_init = (
            _rewrite_socketpair_stmt(stmt.init, var_to_fsp)
            if isinstance(stmt.init, CStmt)
            else (_rewrite_socketpair_expr(stmt.init, var_to_fsp) if stmt.init is not None else None)
        )
        return replace(
            stmt,
            init=new_init,
            cond=_rewrite_socketpair_expr(stmt.cond, var_to_fsp) if stmt.cond is not None else None,
            step=_rewrite_socketpair_expr(stmt.step, var_to_fsp) if stmt.step is not None else None,
            body=_rewrite_socketpair_stmt(stmt.body, var_to_fsp),
        )
    if isinstance(stmt, CWhile):
        return replace(
            stmt,
            cond=_rewrite_socketpair_expr(stmt.cond, var_to_fsp),
            body=_rewrite_socketpair_stmt(stmt.body, var_to_fsp),
        )
    if isinstance(stmt, CDoWhile):
        return replace(
            stmt,
            body=_rewrite_socketpair_stmt(stmt.body, var_to_fsp),
            cond=_rewrite_socketpair_expr(stmt.cond, var_to_fsp),
        )
    return _rewrite_stmt_with_expr_fn(stmt, lambda e: _rewrite_socketpair_expr(e, var_to_fsp))


def lower_posix_socketpairs_unit(unit: CLiftUnit) -> PosixSocketPairLoweringResult:
    """Analyze every function in `unit` and lower proved non-escaping `socketpair()` calls."""
    lowered: List[PosixSocketPairDecision] = []
    kept: List[PosixSocketPairDecision] = []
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

        var_to_fsp: Dict[str, str] = {}
        for vname, cnt in decl_counts.items():
            analyzer = _SocketPairEscapeAnalyzer(vname)
            res = analyzer.analyze_func(fn)
            if res is None:
                continue
            if cnt > 1:
                kept.append(
                    PosixSocketPairDecision(
                        func_name=fn.name,
                        var_name=vname,
                        lowered=False,
                        reason=f"multiple declarations of `{vname}` in function `{fn.name}`",
                    )
                )
                continue
            if res == "":
                fsp_name = f"__zc_fsp_{vname}"
                var_to_fsp[vname] = fsp_name
                lowered.append(
                    PosixSocketPairDecision(
                        func_name=fn.name,
                        var_name=vname,
                        lowered=True,
                        reason="proved non-escaping (read/write/send/recv/close only)",
                        fastsockpair_name=fsp_name,
                    )
                )
            else:
                kept.append(PosixSocketPairDecision(func_name=fn.name, var_name=vname, lowered=False, reason=res))

        if var_to_fsp:
            new_funcs.append(replace(fn, body=_rewrite_socketpair_stmt(fn.body, var_to_fsp)))
        else:
            new_funcs.append(fn)

    new_includes, added = (
        _add_include_once(unit.includes, FASTIPC_HEADER) if lowered else (unit.includes, ())
    )
    new_unit = replace(unit, includes=new_includes, functions=tuple(new_funcs)) if lowered else unit
    return PosixSocketPairLoweringResult(unit=new_unit, lowered=tuple(lowered), kept=tuple(kept), added_includes=added)


# ---------------------------------------------------------------------------
# 4. POSIX non-escaping anonymous private `mmap()` -> `ZcPosixFastAnonMmap`
# ---------------------------------------------------------------------------

_MMAP_ESCAPE_CALLS: frozenset[str] = frozenset({
    "mprotect",
    "mremap",
    "msync",
    "madvise",
    "mlock",
    "munlock",
    "mincore",
    "fork",
    "vfork",
    "clone",
})


@dataclass(frozen=True)
class PosixAnonMmapDecision:
    func_name: str
    var_name: str
    lowered: bool
    reason: str
    fastmmap_name: str = ""


@dataclass(frozen=True)
class PosixAnonMmapLoweringResult:
    unit: CLiftUnit
    lowered: Tuple[PosixAnonMmapDecision, ...] = ()
    kept: Tuple[PosixAnonMmapDecision, ...] = ()
    added_includes: Tuple[str, ...] = ()

    @property
    def changed(self) -> bool:
        return len(self.lowered) > 0


def _is_anon_rw_mmap_call(expr: Optional[CExpr]) -> bool:
    if not isinstance(expr, CCall) or _callee_name(expr.callee) != "mmap" or len(expr.args) != 6:
        return False
    addr, _length, prot, flags, fd, off = expr.args
    if not _is_null_like_expr(addr):
        return False
    prot_set = _collect_or_flags(prot)
    if prot_set is None or not prot_set.issubset({"PROT_READ", "PROT_WRITE"}) or "PROT_READ" not in prot_set:
        return False
    flag_set = _collect_or_flags(flags)
    if flag_set is None:
        return False
    if "MAP_PRIVATE" not in flag_set:
        return False
    if "MAP_ANONYMOUS" not in flag_set and "MAP_ANON" not in flag_set:
        return False
    if not flag_set.issubset({"MAP_PRIVATE", "MAP_ANONYMOUS", "MAP_ANON"}):
        return False
    if not _is_neg_one_lit(fd):
        return False
    if not _is_zero_int_lit(off):
        return False
    return True


def _is_any_mmap_call(expr: Optional[CExpr]) -> bool:
    return isinstance(expr, CCall) and _callee_name(expr.callee) == "mmap"


def _collect_local_mmap_vars(block: CBlock, found: Dict[str, Tuple[bool, bool]]) -> None:
    """Map `var_name -> (is_anon_rw, has_any_mmap)` for local `void *p = mmap(...);` / `p = mmap(...);`."""
    for st in block.stmts:
        if isinstance(st, CVarDecl) and st.type.ptr_depth > 0 and not st.is_static and _is_any_mmap_call(st.init):
            found[st.name] = (_is_anon_rw_mmap_call(st.init), True)
        elif (
            isinstance(st, CExprStmt)
            and isinstance(st.expr, CAssign)
            and st.expr.op == "="
            and isinstance(st.expr.target, CIdent)
            and _is_any_mmap_call(st.expr.value)
        ):
            found[st.expr.target.name] = (_is_anon_rw_mmap_call(st.expr.value), True)
        elif isinstance(st, CBlock):
            _collect_local_mmap_vars(st, found)
        elif isinstance(st, CIf):
            if isinstance(st.then_branch, CBlock):
                _collect_local_mmap_vars(st.then_branch, found)
            if isinstance(st.else_branch, CBlock):
                _collect_local_mmap_vars(st.else_branch, found)


class _AnonMmapEscapeAnalyzer:
    def __init__(self, var_name: str, is_anon_rw: bool) -> None:
        self.var_name = var_name
        self.is_anon_rw = is_anon_rw
        self.mmap_calls = 0
        self.has_fork = False
        self.escape_reason: Optional[str] = None

    def _record_escape(self, reason: str) -> None:
        if self.escape_reason is None:
            self.escape_reason = reason

    def analyze_func(self, fn: CFuncDecl) -> Optional[str]:
        if fn.body is None:
            return "function has no body"
        if not self.is_anon_rw:
            return "mmap() is not MAP_PRIVATE | MAP_ANONYMOUS with PROT_READ|PROT_WRITE and fd=-1"
        self._scan_block(fn.body)
        if self.mmap_calls == 0:
            return None
        if self.escape_reason is not None:
            return self.escape_reason
        if self.has_fork:
            return f"fork/spawn call in function `{fn.name}` with live anon mmap `{self.var_name}`"
        if self.mmap_calls > 1:
            return f"multiple mmap() calls assigned to `{self.var_name}`"
        return ""

    def _scan_block(self, block: CBlock) -> None:
        for st in block.stmts:
            self._scan_stmt(st)

    def _scan_stmt(self, stmt: Optional[CStmt]) -> None:
        if stmt is None:
            return
        if isinstance(stmt, CBlock):
            self._scan_block(stmt)
        elif isinstance(stmt, CVarDecl):
            if stmt.name == self.var_name and _is_anon_rw_mmap_call(stmt.init):
                self.mmap_calls += 1
                return
            if stmt.init is not None and _expr_mentions_var(stmt.init, self.var_name):
                self._record_escape(f"`{self.var_name}` aliased into `{stmt.name}`")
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
        elif isinstance(stmt, (CWhile, CDoWhile)):
            self._scan_expr(stmt.cond)
            self._scan_stmt(stmt.body)
        elif isinstance(stmt, CSwitch):
            self._scan_expr(stmt.expr)
            for c in stmt.cases:
                self._scan_expr(c.value)
                for s in c.stmts:
                    self._scan_stmt(s)
            self._scan_stmt(stmt.body)
        elif isinstance(stmt, CLabel):
            self._scan_stmt(stmt.stmt)
        elif isinstance(stmt, CCase):
            self._scan_expr(stmt.value)
            for s in stmt.stmts:
                self._scan_stmt(s)

    def _scan_expr(self, expr: Optional[CExpr]) -> None:
        if expr is None:
            return
        if isinstance(expr, CUnaryOp):
            if expr.op == "&" and _expr_mentions_var(expr.operand, self.var_name):
                self._record_escape(f"address taken (`&{self.var_name}`)")
                return
            self._scan_expr(expr.operand)
            return
        if isinstance(expr, CAssign):
            if (
                expr.op == "="
                and isinstance(expr.target, CIdent)
                and expr.target.name == self.var_name
                and _is_anon_rw_mmap_call(expr.value)
            ):
                self.mmap_calls += 1
                return
            if (
                isinstance(expr.target, CIndex)
                and isinstance(expr.target.base, CIdent)
                and expr.target.base.name == self.var_name
            ):
                self._scan_expr(expr.target.index)
                self._scan_expr(expr.value)
                return
            if (
                isinstance(expr.target, CUnaryOp)
                and expr.target.op == "*"
                and _expr_mentions_var(expr.target.operand, self.var_name)
            ):
                self._scan_expr(expr.value)
                return
            if _expr_mentions_var(expr.value, self.var_name) and not (
                isinstance(expr.target, CIdent) and expr.target.name == self.var_name
            ):
                self._record_escape(f"`{self.var_name}` escaped via assignment")
                return
            self._scan_expr(expr.target)
            self._scan_expr(expr.value)
            return
        if isinstance(expr, CCall):
            cname = _callee_name(expr.callee)
            if cname in _FORK_CALLS:
                self.has_fork = True
            if cname == "munmap" and len(expr.args) == 2:
                if isinstance(expr.args[0], CIdent) and expr.args[0].name == self.var_name:
                    self._scan_expr(expr.args[1])
                    return
            for arg in expr.args:
                if _expr_mentions_var(arg, self.var_name):
                    if cname in _MMAP_ESCAPE_CALLS:
                        self._record_escape(f"escaped to {cname}()")
                    elif cname is not None:
                        self._record_escape(f"escaped to call {cname}()")
                    else:
                        self._record_escape("escaped to indirect call")
                    return
            self._scan_expr(expr.callee)
            for arg in expr.args:
                self._scan_expr(arg)
            return
        if isinstance(expr, CBinOp):
            self._scan_expr(expr.left)
            self._scan_expr(expr.right)
        elif isinstance(expr, CIndex):
            self._scan_expr(expr.base)
            self._scan_expr(expr.index)
        elif isinstance(expr, CMember):
            self._scan_expr(expr.base)
        elif isinstance(expr, CCast):
            self._scan_expr(expr.expr)
        elif isinstance(expr, CTernary):
            self._scan_expr(expr.cond)
            self._scan_expr(expr.then_expr)
            self._scan_expr(expr.else_expr)
        elif isinstance(expr, CComma):
            for e in expr.exprs:
                self._scan_expr(e)


def _make_anon_mmap_preamble(var_name: str, fam_name: str, span) -> Tuple[CStmt, ...]:
    buf_name = f"__zc_fam_buf_{var_name}"
    fam_decl = CVarDecl(name=fam_name, type=CType.struct("ZcPosixFastAnonMmap"), span=span)
    buf_decl = CVarDecl(
        name=buf_name,
        type=CType.prim("u8", array_dims=(65536,)),
        span=span,
    )
    init_call = CExprStmt(
        expr=CCall(
            callee=CIdent(name="zc_fam_init", span=span),
            args=(
                CUnaryOp(op="&", operand=CIdent(name=fam_name, span=span), span=span),
                CIdent(name=buf_name, span=span),
                CIntLit(value=65536, raw="65536", span=span),
            ),
            span=span,
        ),
        span=span,
    )
    return (fam_decl, buf_decl, init_call)


def _rewrite_anon_mmap_expr(expr: CExpr, var_to_fam: Dict[str, str]) -> CExpr:
    if isinstance(expr, CCall) and _callee_name(expr.callee) == "munmap" and len(expr.args) == 2:
        arg0 = expr.args[0]
        if isinstance(arg0, CIdent) and arg0.name in var_to_fam:
            fam_name = var_to_fam[arg0.name]
            return CCall(
                callee=CIdent(name="zc_fam_munmap", span=expr.span),
                args=(
                    CUnaryOp(op="&", operand=CIdent(name=fam_name, span=expr.span), span=expr.span),
                    arg0,
                    _rewrite_anon_mmap_expr(expr.args[1], var_to_fam),
                ),
                span=expr.span,
            )
    if isinstance(expr, CCall):
        return replace(
            expr,
            callee=_rewrite_anon_mmap_expr(expr.callee, var_to_fam),
            args=tuple(_rewrite_anon_mmap_expr(a, var_to_fam) for a in expr.args),
        )
    if isinstance(expr, CUnaryOp):
        return replace(expr, operand=_rewrite_anon_mmap_expr(expr.operand, var_to_fam))
    if isinstance(expr, CBinOp):
        return replace(
            expr,
            left=_rewrite_anon_mmap_expr(expr.left, var_to_fam),
            right=_rewrite_anon_mmap_expr(expr.right, var_to_fam),
        )
    if isinstance(expr, CAssign):
        return replace(
            expr,
            target=_rewrite_anon_mmap_expr(expr.target, var_to_fam),
            value=_rewrite_anon_mmap_expr(expr.value, var_to_fam),
        )
    if isinstance(expr, CCast):
        return replace(expr, expr=_rewrite_anon_mmap_expr(expr.expr, var_to_fam))
    if isinstance(expr, CIndex):
        return replace(
            expr,
            base=_rewrite_anon_mmap_expr(expr.base, var_to_fam),
            index=_rewrite_anon_mmap_expr(expr.index, var_to_fam),
        )
    return expr


def _rewrite_anon_mmap_block(block: CBlock, var_to_fam: Dict[str, str], emitted_preamble: Set[str]) -> CBlock:
    out: List[CStmt] = []
    for st in block.stmts:
        if isinstance(st, CVarDecl) and st.name in var_to_fam and _is_anon_rw_mmap_call(st.init):
            assert isinstance(st.init, CCall)
            fam_name = var_to_fam[st.name]
            if st.name not in emitted_preamble:
                emitted_preamble.add(st.name)
                out.extend(_make_anon_mmap_preamble(st.name, fam_name, st.span))
            out.append(replace(st, init=CCast(target_type=CType.prim("void", ptr_depth=1), expr=CIntLit(value=0, raw="0", span=st.span))))
            out.append(
                CExprStmt(
                    expr=CCall(
                        callee=CIdent(name="zc_fam_mmap", span=st.span),
                        args=(
                            CUnaryOp(op="&", operand=CIdent(name=fam_name, span=st.span), span=st.span),
                            st.init.args[1],
                            CCast(
                                target_type=CType.prim("void", ptr_depth=2),
                                expr=CUnaryOp(op="&", operand=CIdent(name=st.name, span=st.span), span=st.span),
                                span=st.span,
                            ),
                        ),
                        span=st.span,
                    ),
                    span=st.span,
                )
            )
            continue
        if (
            isinstance(st, CExprStmt)
            and isinstance(st.expr, CAssign)
            and st.expr.op == "="
            and isinstance(st.expr.target, CIdent)
            and st.expr.target.name in var_to_fam
            and _is_anon_rw_mmap_call(st.expr.value)
        ):
            assert isinstance(st.expr.value, CCall)
            vname = st.expr.target.name
            fam_name = var_to_fam[vname]
            if vname not in emitted_preamble:
                emitted_preamble.add(vname)
                out.extend(_make_anon_mmap_preamble(vname, fam_name, st.span))
            out.append(
                CExprStmt(
                    expr=CCall(
                        callee=CIdent(name="zc_fam_mmap", span=st.span),
                        args=(
                            CUnaryOp(op="&", operand=CIdent(name=fam_name, span=st.span), span=st.span),
                            st.expr.value.args[1],
                            CCast(
                                target_type=CType.prim("void", ptr_depth=2),
                                expr=CUnaryOp(op="&", operand=CIdent(name=vname, span=st.span), span=st.span),
                                span=st.span,
                            ),
                        ),
                        span=st.span,
                    ),
                    span=st.span,
                )
            )
            continue
        if isinstance(st, CBlock):
            out.append(_rewrite_anon_mmap_block(st, var_to_fam, emitted_preamble))
        elif isinstance(st, CIf):
            out.append(
                replace(
                    st,
                    cond=_rewrite_anon_mmap_expr(st.cond, var_to_fam),
                    then_branch=(
                        _rewrite_anon_mmap_block(st.then_branch, var_to_fam, emitted_preamble)
                        if isinstance(st.then_branch, CBlock)
                        else _rewrite_stmt_with_expr_fn(st.then_branch, lambda e: _rewrite_anon_mmap_expr(e, var_to_fam))
                    ),
                    else_branch=(
                        _rewrite_anon_mmap_block(st.else_branch, var_to_fam, emitted_preamble)
                        if isinstance(st.else_branch, CBlock)
                        else (
                            _rewrite_stmt_with_expr_fn(st.else_branch, lambda e: _rewrite_anon_mmap_expr(e, var_to_fam))
                            if st.else_branch is not None
                            else None
                        )
                    ),
                )
            )
        else:
            out.append(_rewrite_stmt_with_expr_fn(st, lambda e: _rewrite_anon_mmap_expr(e, var_to_fam)))
    return replace(block, stmts=tuple(out))


def lower_posix_anon_mmaps_unit(unit: CLiftUnit) -> PosixAnonMmapLoweringResult:
    """Analyze every function in `unit` and lower proved non-escaping anonymous private `mmap()`."""
    lowered: List[PosixAnonMmapDecision] = []
    kept: List[PosixAnonMmapDecision] = []
    new_funcs: List[CFuncDecl] = []

    for fn in unit.functions:
        if fn.body is None:
            new_funcs.append(fn)
            continue
        cands: Dict[str, Tuple[bool, bool]] = {}
        _collect_local_mmap_vars(fn.body, cands)
        if not cands:
            new_funcs.append(fn)
            continue
        var_to_fam: Dict[str, str] = {}
        for vname, (is_anon_rw, _has_any) in cands.items():
            res = _AnonMmapEscapeAnalyzer(vname, is_anon_rw).analyze_func(fn)
            if res is None:
                continue
            if res == "":
                fam_name = f"__zc_fam_{vname}"
                var_to_fam[vname] = fam_name
                lowered.append(
                    PosixAnonMmapDecision(
                        func_name=fn.name,
                        var_name=vname,
                        lowered=True,
                        reason="proved non-escaping anonymous private mmap/munmap",
                        fastmmap_name=fam_name,
                    )
                )
            else:
                kept.append(PosixAnonMmapDecision(func_name=fn.name, var_name=vname, lowered=False, reason=res))
        if var_to_fam:
            new_funcs.append(replace(fn, body=_rewrite_anon_mmap_block(fn.body, var_to_fam, set())))
        else:
            new_funcs.append(fn)

    new_includes, added = (
        _add_include_once(unit.includes, FASTIPC_HEADER) if lowered else (unit.includes, ())
    )
    new_unit = replace(unit, includes=new_includes, functions=tuple(new_funcs)) if lowered else unit
    return PosixAnonMmapLoweringResult(unit=new_unit, lowered=tuple(lowered), kept=tuple(kept), added_includes=added)


# ---------------------------------------------------------------------------
# 5. POSIX single-thread non-escaping `pthread_mutex_t` -> `ZcPosixFastMutex`
# ---------------------------------------------------------------------------

_MUTEX_OP_MAP: Dict[str, str] = {
    "pthread_mutex_lock": "zc_fm_lock",
    "pthread_mutex_trylock": "zc_fm_trylock",
    "pthread_mutex_unlock": "zc_fm_unlock",
    "pthread_mutex_destroy": "zc_fm_destroy",
}


@dataclass(frozen=True)
class PosixMutexDecision:
    func_name: str
    var_name: str
    lowered: bool
    reason: str
    fastmutex_name: str = ""


@dataclass(frozen=True)
class PosixMutexLoweringResult:
    unit: CLiftUnit
    lowered: Tuple[PosixMutexDecision, ...] = ()
    kept: Tuple[PosixMutexDecision, ...] = ()
    added_includes: Tuple[str, ...] = ()

    @property
    def changed(self) -> bool:
        return len(self.lowered) > 0


def _collect_local_mutexes(block: CBlock, counts: Dict[str, int]) -> None:
    for st in block.stmts:
        if isinstance(st, CVarDecl) and _is_pthread_mutex_type(st.type):
            counts[st.name] = counts.get(st.name, 0) + 1
        elif isinstance(st, CBlock):
            _collect_local_mutexes(st, counts)
        elif isinstance(st, CIf):
            if isinstance(st.then_branch, CBlock):
                _collect_local_mutexes(st.then_branch, counts)
            if isinstance(st.else_branch, CBlock):
                _collect_local_mutexes(st.else_branch, counts)


class _MutexEscapeAnalyzer:
    def __init__(self, var_name: str) -> None:
        self.var_name = var_name
        self.init_calls = 0
        self.escape_reason: Optional[str] = None
        self.shadowed_or_static = False

    def _record_escape(self, reason: str) -> None:
        if self.escape_reason is None:
            self.escape_reason = reason

    def analyze_func(self, fn: CFuncDecl) -> Optional[str]:
        if fn.body is None:
            return "function has no body"
        self._scan_block(fn.body)
        if self.init_calls == 0:
            return None
        if self.shadowed_or_static:
            return f"mutex `{self.var_name}` is static or initialized"
        if self.escape_reason is not None:
            return self.escape_reason
        if self.init_calls > 1:
            return f"multiple pthread_mutex_init(&{self.var_name}, ...) calls"
        return ""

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
                self._record_escape(f"mutex `{self.var_name}` escaped to return")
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
        elif isinstance(stmt, (CWhile, CDoWhile)):
            self._scan_expr(stmt.cond)
            self._scan_stmt(stmt.body)
        elif isinstance(stmt, CSwitch):
            self._scan_expr(stmt.expr)
            for c in stmt.cases:
                self._scan_expr(c.value)
                for s in c.stmts:
                    self._scan_stmt(s)
            self._scan_stmt(stmt.body)
        elif isinstance(stmt, CLabel):
            self._scan_stmt(stmt.stmt)
        elif isinstance(stmt, CCase):
            self._scan_expr(stmt.value)
            for s in stmt.stmts:
                self._scan_stmt(s)

    def _scan_expr(self, expr: Optional[CExpr]) -> None:
        if expr is None:
            return
        if isinstance(expr, CIdent):
            if expr.name == self.var_name:
                self._record_escape(f"bare reference to mutex `{self.var_name}`")
            return
        if isinstance(expr, CUnaryOp):
            if expr.op == "&" and isinstance(expr.operand, CIdent) and expr.operand.name == self.var_name:
                self._record_escape(f"address of mutex `&{self.var_name}` escaped outside pthread_mutex_*")
                return
            self._scan_expr(expr.operand)
            return
        if isinstance(expr, CCall):
            cname = _callee_name(expr.callee)
            if cname == "pthread_mutex_init" and len(expr.args) == 2 and _is_addr_of_var(expr.args[0], self.var_name):
                self.init_calls += 1
                if not _is_null_like_expr(expr.args[1]):
                    self._record_escape(f"non-NULL attr in pthread_mutex_init(&{self.var_name}, ...)")
                return
            if cname in _MUTEX_OP_MAP and len(expr.args) == 1 and _is_addr_of_var(expr.args[0], self.var_name):
                return
            for arg in expr.args:
                if _expr_mentions_var(arg, self.var_name):
                    if cname == "pthread_create":
                        self._record_escape(f"mutex `{self.var_name}` escaped to pthread_create()")
                    elif cname is not None:
                        self._record_escape(f"mutex `{self.var_name}` escaped to {cname}()")
                    else:
                        self._record_escape(f"mutex `{self.var_name}` escaped to indirect call")
                    return
            self._scan_expr(expr.callee)
            for arg in expr.args:
                self._scan_expr(arg)
            return
        if isinstance(expr, CAssign):
            if _expr_mentions_var(expr.target, self.var_name) or _expr_mentions_var(expr.value, self.var_name):
                self._record_escape(f"mutex `{self.var_name}` assigned or stored")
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
        elif isinstance(expr, CTernary):
            self._scan_expr(expr.cond)
            self._scan_expr(expr.then_expr)
            self._scan_expr(expr.else_expr)


def _rewrite_mutex_expr(expr: CExpr, var_to_fm: Dict[str, str]) -> CExpr:
    if isinstance(expr, CCall):
        cname = _callee_name(expr.callee)
        if cname == "pthread_mutex_init" and len(expr.args) == 2:
            for vname, fm_name in var_to_fm.items():
                if _is_addr_of_var(expr.args[0], vname):
                    return CCall(
                        callee=CIdent(name="zc_fm_init", span=expr.span),
                        args=(
                            CUnaryOp(op="&", operand=CIdent(name=fm_name, span=expr.span), span=expr.span),
                            CIdent(name="true", span=expr.span),
                        ),
                        span=expr.span,
                    )
        if cname in _MUTEX_OP_MAP and len(expr.args) == 1:
            for vname, fm_name in var_to_fm.items():
                if _is_addr_of_var(expr.args[0], vname):
                    return CCall(
                        callee=CIdent(name=_MUTEX_OP_MAP[cname], span=expr.span),
                        args=(CUnaryOp(op="&", operand=CIdent(name=fm_name, span=expr.span), span=expr.span),),
                        span=expr.span,
                    )
        return replace(
            expr,
            callee=_rewrite_mutex_expr(expr.callee, var_to_fm),
            args=tuple(_rewrite_mutex_expr(a, var_to_fm) for a in expr.args),
        )
    if isinstance(expr, CUnaryOp):
        return replace(expr, operand=_rewrite_mutex_expr(expr.operand, var_to_fm))
    if isinstance(expr, CBinOp):
        return replace(expr, left=_rewrite_mutex_expr(expr.left, var_to_fm), right=_rewrite_mutex_expr(expr.right, var_to_fm))
    if isinstance(expr, CAssign):
        return replace(expr, target=_rewrite_mutex_expr(expr.target, var_to_fm), value=_rewrite_mutex_expr(expr.value, var_to_fm))
    if isinstance(expr, CCast):
        return replace(expr, expr=_rewrite_mutex_expr(expr.expr, var_to_fm))
    if isinstance(expr, CTernary):
        return replace(
            expr,
            cond=_rewrite_mutex_expr(expr.cond, var_to_fm),
            then_expr=_rewrite_mutex_expr(expr.then_expr, var_to_fm),
            else_expr=_rewrite_mutex_expr(expr.else_expr, var_to_fm),
        )
    return expr


def _rewrite_mutex_stmt(stmt: CStmt, var_to_fm: Dict[str, str]) -> CStmt:
    if isinstance(stmt, CVarDecl) and stmt.name in var_to_fm:
        return CVarDecl(
            name=var_to_fm[stmt.name],
            type=CType.struct("ZcPosixFastMutex"),
            init=None,
            is_static=False,
            is_const=False,
            span=stmt.span,
        )
    if isinstance(stmt, CBlock):
        return replace(stmt, stmts=tuple(_rewrite_mutex_stmt(s, var_to_fm) for s in stmt.stmts))
    if isinstance(stmt, CIf):
        return replace(
            stmt,
            cond=_rewrite_mutex_expr(stmt.cond, var_to_fm),
            then_branch=_rewrite_mutex_stmt(stmt.then_branch, var_to_fm),
            else_branch=_rewrite_mutex_stmt(stmt.else_branch, var_to_fm) if stmt.else_branch is not None else None,
        )
    if isinstance(stmt, CFor):
        new_init = (
            _rewrite_mutex_stmt(stmt.init, var_to_fm)
            if isinstance(stmt.init, CStmt)
            else (_rewrite_mutex_expr(stmt.init, var_to_fm) if stmt.init is not None else None)
        )
        return replace(
            stmt,
            init=new_init,
            cond=_rewrite_mutex_expr(stmt.cond, var_to_fm) if stmt.cond is not None else None,
            step=_rewrite_mutex_expr(stmt.step, var_to_fm) if stmt.step is not None else None,
            body=_rewrite_mutex_stmt(stmt.body, var_to_fm),
        )
    if isinstance(stmt, CWhile):
        return replace(stmt, cond=_rewrite_mutex_expr(stmt.cond, var_to_fm), body=_rewrite_mutex_stmt(stmt.body, var_to_fm))
    if isinstance(stmt, CDoWhile):
        return replace(stmt, body=_rewrite_mutex_stmt(stmt.body, var_to_fm), cond=_rewrite_mutex_expr(stmt.cond, var_to_fm))
    return _rewrite_stmt_with_expr_fn(stmt, lambda e: _rewrite_mutex_expr(e, var_to_fm))


def lower_posix_local_mutexes_unit(unit: CLiftUnit) -> PosixMutexLoweringResult:
    """Analyze every function in `unit` and lower proved single-thread non-escaping `pthread_mutex_t`."""
    lowered: List[PosixMutexDecision] = []
    kept: List[PosixMutexDecision] = []
    new_funcs: List[CFuncDecl] = []

    for fn in unit.functions:
        if fn.body is None:
            new_funcs.append(fn)
            continue
        counts: Dict[str, int] = {}
        _collect_local_mutexes(fn.body, counts)
        if not counts:
            new_funcs.append(fn)
            continue
        var_to_fm: Dict[str, str] = {}
        for vname, cnt in counts.items():
            res = _MutexEscapeAnalyzer(vname).analyze_func(fn)
            if res is None:
                continue
            if cnt > 1:
                kept.append(
                    PosixMutexDecision(
                        func_name=fn.name,
                        var_name=vname,
                        lowered=False,
                        reason=f"multiple declarations of mutex `{vname}`",
                    )
                )
                continue
            if res == "":
                fm_name = f"__zc_fm_{vname}"
                var_to_fm[vname] = fm_name
                lowered.append(
                    PosixMutexDecision(
                        func_name=fn.name,
                        var_name=vname,
                        lowered=True,
                        reason="proved single-thread non-escaping mutex (elided mode)",
                        fastmutex_name=fm_name,
                    )
                )
            else:
                kept.append(PosixMutexDecision(func_name=fn.name, var_name=vname, lowered=False, reason=res))
        if var_to_fm:
            new_funcs.append(replace(fn, body=_rewrite_mutex_stmt(fn.body, var_to_fm)))
        else:
            new_funcs.append(fn)

    new_includes, added = (
        _add_include_once(unit.includes, FASTSYNC_HEADER) if lowered else (unit.includes, ())
    )
    new_unit = replace(unit, includes=new_includes, functions=tuple(new_funcs)) if lowered else unit
    return PosixMutexLoweringResult(unit=new_unit, lowered=tuple(lowered), kept=tuple(kept), added_includes=added)


# ---------------------------------------------------------------------------
# 6. POSIX `getpid()`/`getuid()`/`getgid()` hoisting -> `ZcPosixFastIdCache`
# ---------------------------------------------------------------------------

_ID_CACHE_CALLS: Dict[str, str] = {
    "getpid": "zc_fic_getpid",
    "getuid": "zc_fic_getuid",
    "getgid": "zc_fic_getgid",
}

_ID_INVALIDATING_CALLS: frozenset[str] = frozenset({
    "fork",
    "vfork",
    "clone",
    "posix_spawn",
    "posix_spawnp",
    "setuid",
    "setgid",
    "seteuid",
    "setegid",
    "setreuid",
    "setregid",
})


@dataclass(frozen=True)
class PosixIdCacheDecision:
    func_name: str
    call_count: int
    in_loop: bool
    lowered: bool
    reason: str
    cache_name: str = ""


@dataclass(frozen=True)
class PosixIdCacheLoweringResult:
    unit: CLiftUnit
    lowered: Tuple[PosixIdCacheDecision, ...] = ()
    kept: Tuple[PosixIdCacheDecision, ...] = ()
    added_includes: Tuple[str, ...] = ()

    @property
    def changed(self) -> bool:
        return len(self.lowered) > 0


class _IdCacheAnalyzer:
    def __init__(self) -> None:
        self.call_count = 0
        self.in_loop = False
        self.invalidator: Optional[str] = None

    def scan(self, stmt: Optional[CStmt], loop_depth: int = 0) -> None:
        if stmt is None:
            return
        if isinstance(stmt, CBlock):
            for s in stmt.stmts:
                self.scan(s, loop_depth)
        elif isinstance(stmt, CVarDecl):
            self._scan_expr(stmt.init, loop_depth)
        elif isinstance(stmt, CExprStmt):
            self._scan_expr(stmt.expr, loop_depth)
        elif isinstance(stmt, CReturn):
            self._scan_expr(stmt.value, loop_depth)
        elif isinstance(stmt, CIf):
            self._scan_expr(stmt.cond, loop_depth)
            self.scan(stmt.then_branch, loop_depth)
            self.scan(stmt.else_branch, loop_depth)
        elif isinstance(stmt, CFor):
            if isinstance(stmt.init, CStmt):
                self.scan(stmt.init, loop_depth)
            else:
                self._scan_expr(stmt.init, loop_depth)
            self._scan_expr(stmt.cond, loop_depth + 1)
            self._scan_expr(stmt.step, loop_depth + 1)
            self.scan(stmt.body, loop_depth + 1)
        elif isinstance(stmt, (CWhile, CDoWhile)):
            self._scan_expr(stmt.cond, loop_depth + 1)
            self.scan(stmt.body, loop_depth + 1)
        elif isinstance(stmt, CSwitch):
            self._scan_expr(stmt.expr, loop_depth)
            for c in stmt.cases:
                for s in c.stmts:
                    self.scan(s, loop_depth)
            self.scan(stmt.body, loop_depth)
        elif isinstance(stmt, CLabel):
            self.scan(stmt.stmt, loop_depth)
        elif isinstance(stmt, CCase):
            self._scan_expr(stmt.value, loop_depth)
            for s in stmt.stmts:
                self.scan(s, loop_depth)

    def _scan_expr(self, expr: Optional[CExpr], loop_depth: int) -> None:
        if expr is None:
            return
        if isinstance(expr, CCall):
            cname = _callee_name(expr.callee)
            if cname in _ID_CACHE_CALLS and len(expr.args) == 0:
                self.call_count += 1
                if loop_depth > 0:
                    self.in_loop = True
            elif cname is not None and (cname in _ID_INVALIDATING_CALLS or cname.startswith("exec")):
                if self.invalidator is None:
                    self.invalidator = cname
            self._scan_expr(expr.callee, loop_depth)
            for a in expr.args:
                self._scan_expr(a, loop_depth)
        elif isinstance(expr, CUnaryOp):
            self._scan_expr(expr.operand, loop_depth)
        elif isinstance(expr, CBinOp):
            self._scan_expr(expr.left, loop_depth)
            self._scan_expr(expr.right, loop_depth)
        elif isinstance(expr, CAssign):
            self._scan_expr(expr.target, loop_depth)
            self._scan_expr(expr.value, loop_depth)
        elif isinstance(expr, CCast):
            self._scan_expr(expr.expr, loop_depth)
        elif isinstance(expr, CIndex):
            self._scan_expr(expr.base, loop_depth)
            self._scan_expr(expr.index, loop_depth)
        elif isinstance(expr, CTernary):
            self._scan_expr(expr.cond, loop_depth)
            self._scan_expr(expr.then_expr, loop_depth)
            self._scan_expr(expr.else_expr, loop_depth)
        elif isinstance(expr, CComma):
            for e in expr.exprs:
                self._scan_expr(e, loop_depth)


def _rewrite_id_cache_expr(expr: CExpr, cache_name: str) -> CExpr:
    if isinstance(expr, CCall):
        cname = _callee_name(expr.callee)
        if cname in _ID_CACHE_CALLS and len(expr.args) == 0:
            return CCall(
                callee=CIdent(name=_ID_CACHE_CALLS[cname], span=expr.span),
                args=(CUnaryOp(op="&", operand=CIdent(name=cache_name, span=expr.span), span=expr.span),),
                span=expr.span,
            )
        return replace(
            expr,
            callee=_rewrite_id_cache_expr(expr.callee, cache_name),
            args=tuple(_rewrite_id_cache_expr(a, cache_name) for a in expr.args),
        )
    if isinstance(expr, CUnaryOp):
        return replace(expr, operand=_rewrite_id_cache_expr(expr.operand, cache_name))
    if isinstance(expr, CBinOp):
        return replace(
            expr,
            left=_rewrite_id_cache_expr(expr.left, cache_name),
            right=_rewrite_id_cache_expr(expr.right, cache_name),
        )
    if isinstance(expr, CAssign):
        return replace(
            expr,
            target=_rewrite_id_cache_expr(expr.target, cache_name),
            value=_rewrite_id_cache_expr(expr.value, cache_name),
        )
    if isinstance(expr, CCast):
        return replace(expr, expr=_rewrite_id_cache_expr(expr.expr, cache_name))
    if isinstance(expr, CIndex):
        return replace(
            expr,
            base=_rewrite_id_cache_expr(expr.base, cache_name),
            index=_rewrite_id_cache_expr(expr.index, cache_name),
        )
    if isinstance(expr, CTernary):
        return replace(
            expr,
            cond=_rewrite_id_cache_expr(expr.cond, cache_name),
            then_expr=_rewrite_id_cache_expr(expr.then_expr, cache_name),
            else_expr=_rewrite_id_cache_expr(expr.else_expr, cache_name),
        )
    if isinstance(expr, CComma):
        return replace(expr, exprs=tuple(_rewrite_id_cache_expr(e, cache_name) for e in expr.exprs))
    return expr


def lower_posix_pid_cache_unit(unit: CLiftUnit) -> PosixIdCacheLoweringResult:
    """Hoist repeated or in-loop `getpid()`/`getuid()`/`getgid()` calls into `ZcPosixFastIdCache`."""
    lowered: List[PosixIdCacheDecision] = []
    kept: List[PosixIdCacheDecision] = []
    new_funcs: List[CFuncDecl] = []

    for fn in unit.functions:
        if fn.body is None:
            new_funcs.append(fn)
            continue
        analyzer = _IdCacheAnalyzer()
        analyzer.scan(fn.body)
        if analyzer.call_count == 0:
            new_funcs.append(fn)
            continue
        if analyzer.call_count < 2 and not analyzer.in_loop:
            new_funcs.append(fn)
            continue
        if analyzer.invalidator is not None:
            kept.append(
                PosixIdCacheDecision(
                    func_name=fn.name,
                    call_count=analyzer.call_count,
                    in_loop=analyzer.in_loop,
                    lowered=False,
                    reason=f"invalidating call `{analyzer.invalidator}()` present in `{fn.name}`",
                )
            )
            new_funcs.append(fn)
            continue
        cache_name = "__zc_fic"
        rewritten_body = _rewrite_stmt_with_expr_fn(fn.body, lambda e: _rewrite_id_cache_expr(e, cache_name))
        assert isinstance(rewritten_body, CBlock)
        sp = fn.span
        cache_decl = CVarDecl(name=cache_name, type=CType.struct("ZcPosixFastIdCache"), span=sp)
        cache_init = CExprStmt(
            expr=CCall(
                callee=CIdent(name="zc_fic_init", span=sp),
                args=(
                    CUnaryOp(op="&", operand=CIdent(name=cache_name, span=sp), span=sp),
                    CCall(callee=CIdent(name="getpid", span=sp), args=(), span=sp),
                    CCall(callee=CIdent(name="getuid", span=sp), args=(), span=sp),
                    CCall(callee=CIdent(name="getgid", span=sp), args=(), span=sp),
                ),
                span=sp,
            ),
            span=sp,
        )
        new_body = replace(rewritten_body, stmts=(cache_decl, cache_init) + rewritten_body.stmts)
        new_funcs.append(replace(fn, body=new_body))
        lowered.append(
            PosixIdCacheDecision(
                func_name=fn.name,
                call_count=analyzer.call_count,
                in_loop=analyzer.in_loop,
                lowered=True,
                reason="hoisted into ZcPosixFastIdCache (no fork/setuid/setgid/exec)",
                cache_name=cache_name,
            )
        )

    new_includes, added = (
        _add_include_once(unit.includes, FASTSYNC_HEADER) if lowered else (unit.includes, ())
    )
    new_unit = replace(unit, includes=new_includes, functions=tuple(new_funcs)) if lowered else unit
    return PosixIdCacheLoweringResult(unit=new_unit, lowered=tuple(lowered), kept=tuple(kept), added_includes=added)


# ---------------------------------------------------------------------------
# 7. POSIX non-escaping `mkstemp()` -> `ZcPosixFastTmpFileBuf`
# ---------------------------------------------------------------------------

_TMPFILE_OPS: Dict[str, Tuple[int, str]] = {
    "write": (3, "zc_ftf_write"),
    "read": (3, "zc_ftf_read"),
    "pwrite": (4, "zc_ftf_pwrite"),
    "pread": (4, "zc_ftf_pread"),
    "lseek": (3, "zc_ftf_lseek"),
    "ftruncate": (2, "zc_ftf_ftruncate"),
    "close": (1, "zc_ftf_close"),
}


@dataclass(frozen=True)
class PosixTmpFileDecision:
    func_name: str
    var_name: str
    lowered: bool
    reason: str
    fasttmp_name: str = ""


@dataclass(frozen=True)
class PosixTmpFileLoweringResult:
    unit: CLiftUnit
    lowered: Tuple[PosixTmpFileDecision, ...] = ()
    kept: Tuple[PosixTmpFileDecision, ...] = ()
    added_includes: Tuple[str, ...] = ()

    @property
    def changed(self) -> bool:
        return len(self.lowered) > 0


def _is_mkstemp_call(expr: Optional[CExpr]) -> bool:
    return isinstance(expr, CCall) and _callee_name(expr.callee) == "mkstemp" and len(expr.args) == 1


def _collect_local_tmpfile_fds(block: CBlock, found: Dict[str, Optional[str]]) -> None:
    """Map `fd_var -> tmpl_var_name` for local `fd = mkstemp(tmpl);`."""
    for st in block.stmts:
        if isinstance(st, CVarDecl) and not st.is_static and _is_mkstemp_call(st.init):
            assert isinstance(st.init, CCall)
            tmpl = st.init.args[0].name if isinstance(st.init.args[0], CIdent) else None
            found[st.name] = tmpl
        elif (
            isinstance(st, CExprStmt)
            and isinstance(st.expr, CAssign)
            and st.expr.op == "="
            and isinstance(st.expr.target, CIdent)
            and _is_mkstemp_call(st.expr.value)
        ):
            assert isinstance(st.expr.value, CCall)
            tmpl = st.expr.value.args[0].name if isinstance(st.expr.value.args[0], CIdent) else None
            found[st.expr.target.name] = tmpl
        elif isinstance(st, CBlock):
            _collect_local_tmpfile_fds(st, found)
        elif isinstance(st, CIf):
            if isinstance(st.then_branch, CBlock):
                _collect_local_tmpfile_fds(st.then_branch, found)
            if isinstance(st.else_branch, CBlock):
                _collect_local_tmpfile_fds(st.else_branch, found)


class _TmpFileEscapeAnalyzer:
    def __init__(self, var_name: str) -> None:
        self.var_name = var_name
        self.mkstemp_calls = 0
        self.has_fork = False
        self.escape_reason: Optional[str] = None

    def _record_escape(self, reason: str) -> None:
        if self.escape_reason is None:
            self.escape_reason = reason

    def analyze_func(self, fn: CFuncDecl) -> Optional[str]:
        if fn.body is None:
            return "function has no body"
        self._scan_block(fn.body)
        if self.mkstemp_calls == 0:
            return None
        if self.escape_reason is not None:
            return self.escape_reason
        if self.has_fork:
            return f"fork/spawn call in function `{fn.name}` with live mkstemp fd `{self.var_name}`"
        if self.mkstemp_calls > 1:
            return f"multiple mkstemp() calls assigned to `{self.var_name}`"
        return ""

    def _scan_block(self, block: CBlock) -> None:
        for st in block.stmts:
            self._scan_stmt(st)

    def _scan_stmt(self, stmt: Optional[CStmt]) -> None:
        if stmt is None:
            return
        if isinstance(stmt, CBlock):
            self._scan_block(stmt)
        elif isinstance(stmt, CVarDecl):
            if stmt.name == self.var_name and _is_mkstemp_call(stmt.init):
                self.mkstemp_calls += 1
                return
            if stmt.init is not None and _expr_mentions_var(stmt.init, self.var_name):
                self._record_escape(f"fd `{self.var_name}` aliased into `{stmt.name}`")
            self._scan_expr(stmt.init)
        elif isinstance(stmt, CExprStmt):
            self._scan_expr(stmt.expr)
        elif isinstance(stmt, CReturn):
            if _expr_mentions_var(stmt.value, self.var_name):
                self._record_escape(f"fd `{self.var_name}` escaped to return")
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
        elif isinstance(stmt, (CWhile, CDoWhile)):
            self._scan_expr(stmt.cond)
            self._scan_stmt(stmt.body)
        elif isinstance(stmt, CSwitch):
            self._scan_expr(stmt.expr)
            for c in stmt.cases:
                self._scan_expr(c.value)
                for s in c.stmts:
                    self._scan_stmt(s)
            self._scan_stmt(stmt.body)
        elif isinstance(stmt, CLabel):
            self._scan_stmt(stmt.stmt)
        elif isinstance(stmt, CCase):
            self._scan_expr(stmt.value)
            for s in stmt.stmts:
                self._scan_stmt(s)

    def _scan_expr(self, expr: Optional[CExpr]) -> None:
        if expr is None:
            return
        if isinstance(expr, CUnaryOp):
            if expr.op == "&" and _expr_mentions_var(expr.operand, self.var_name):
                self._record_escape(f"address taken (`&{self.var_name}`)")
                return
            self._scan_expr(expr.operand)
            return
        if isinstance(expr, CAssign):
            if (
                expr.op == "="
                and isinstance(expr.target, CIdent)
                and expr.target.name == self.var_name
                and _is_mkstemp_call(expr.value)
            ):
                self.mkstemp_calls += 1
                return
            if _expr_mentions_var(expr.target, self.var_name) or _expr_mentions_var(expr.value, self.var_name):
                self._record_escape(f"fd `{self.var_name}` copied or reassigned")
                return
            self._scan_expr(expr.target)
            self._scan_expr(expr.value)
            return
        if isinstance(expr, CCall):
            cname = _callee_name(expr.callee)
            if cname in _FORK_CALLS:
                self.has_fork = True
            if cname in _TMPFILE_OPS:
                expected_argc, _target = _TMPFILE_OPS[cname]
                if len(expr.args) == expected_argc and isinstance(expr.args[0], CIdent) and expr.args[0].name == self.var_name:
                    for a in expr.args[1:]:
                        self._scan_expr(a)
                    return
            for arg in expr.args:
                if _expr_mentions_var(arg, self.var_name):
                    if cname is not None:
                        self._record_escape(f"fd `{self.var_name}` escaped to {cname}()")
                    else:
                        self._record_escape(f"fd `{self.var_name}` escaped to indirect call")
                    return
            self._scan_expr(expr.callee)
            for arg in expr.args:
                self._scan_expr(arg)
            return
        if isinstance(expr, CBinOp):
            self._scan_expr(expr.left)
            self._scan_expr(expr.right)
        elif isinstance(expr, CCast):
            self._scan_expr(expr.expr)
        elif isinstance(expr, CTernary):
            self._scan_expr(expr.cond)
            self._scan_expr(expr.then_expr)
            self._scan_expr(expr.else_expr)
        elif isinstance(expr, CComma):
            for e in expr.exprs:
                self._scan_expr(e)


def _rewrite_tmpfile_expr(
    expr: CExpr,
    var_to_ftf: Dict[str, str],
    unlink_tmpls: Set[str],
) -> CExpr:
    if isinstance(expr, CCall):
        cname = _callee_name(expr.callee)
        if cname == "mkstemp" and len(expr.args) == 1:
            # Handled specifically at assignment/decl sites too.
            pass
        if cname == "unlink" and len(expr.args) == 1 and isinstance(expr.args[0], CIdent) and expr.args[0].name in unlink_tmpls:
            return CIntLit(value=0, raw="0", span=expr.span)
        if cname in _TMPFILE_OPS:
            expected_argc, target_fn = _TMPFILE_OPS[cname]
            if len(expr.args) == expected_argc and isinstance(expr.args[0], CIdent) and expr.args[0].name in var_to_ftf:
                ftf_name = var_to_ftf[expr.args[0].name]
                rest = tuple(_rewrite_tmpfile_expr(a, var_to_ftf, unlink_tmpls) for a in expr.args[1:])
                return CCall(
                    callee=CIdent(name=target_fn, span=expr.span),
                    args=(CUnaryOp(op="&", operand=CIdent(name=ftf_name, span=expr.span), span=expr.span),) + rest,
                    span=expr.span,
                )
        return replace(
            expr,
            callee=_rewrite_tmpfile_expr(expr.callee, var_to_ftf, unlink_tmpls),
            args=tuple(_rewrite_tmpfile_expr(a, var_to_ftf, unlink_tmpls) for a in expr.args),
        )
    if isinstance(expr, CUnaryOp):
        return replace(expr, operand=_rewrite_tmpfile_expr(expr.operand, var_to_ftf, unlink_tmpls))
    if isinstance(expr, CBinOp):
        return replace(
            expr,
            left=_rewrite_tmpfile_expr(expr.left, var_to_ftf, unlink_tmpls),
            right=_rewrite_tmpfile_expr(expr.right, var_to_ftf, unlink_tmpls),
        )
    if isinstance(expr, CAssign):
        return replace(
            expr,
            target=_rewrite_tmpfile_expr(expr.target, var_to_ftf, unlink_tmpls),
            value=_rewrite_tmpfile_expr(expr.value, var_to_ftf, unlink_tmpls),
        )
    if isinstance(expr, CCast):
        return replace(expr, expr=_rewrite_tmpfile_expr(expr.expr, var_to_ftf, unlink_tmpls))
    if isinstance(expr, CTernary):
        return replace(
            expr,
            cond=_rewrite_tmpfile_expr(expr.cond, var_to_ftf, unlink_tmpls),
            then_expr=_rewrite_tmpfile_expr(expr.then_expr, var_to_ftf, unlink_tmpls),
            else_expr=_rewrite_tmpfile_expr(expr.else_expr, var_to_ftf, unlink_tmpls),
        )
    return expr


def _rewrite_tmpfile_block(
    block: CBlock,
    var_to_ftf: Dict[str, str],
    unlink_tmpls: Set[str],
    declared: Set[str],
) -> CBlock:
    out: List[CStmt] = []
    for st in block.stmts:
        if isinstance(st, CVarDecl) and st.name in var_to_ftf and _is_mkstemp_call(st.init):
            ftf_name = var_to_ftf[st.name]
            if ftf_name not in declared:
                declared.add(ftf_name)
                out.append(CVarDecl(name=ftf_name, type=CType.struct("ZcPosixFastTmpFileBuf"), span=st.span))
            init_call = CCall(
                callee=CIdent(name="zc_ftf_buf_init", span=st.span),
                args=(CUnaryOp(op="&", operand=CIdent(name=ftf_name, span=st.span), span=st.span),),
                span=st.span,
            )
            out.append(replace(st, init=init_call))
            continue
        if (
            isinstance(st, CExprStmt)
            and isinstance(st.expr, CAssign)
            and st.expr.op == "="
            and isinstance(st.expr.target, CIdent)
            and st.expr.target.name in var_to_ftf
            and _is_mkstemp_call(st.expr.value)
        ):
            ftf_name = var_to_ftf[st.expr.target.name]
            if ftf_name not in declared:
                declared.add(ftf_name)
                out.append(CVarDecl(name=ftf_name, type=CType.struct("ZcPosixFastTmpFileBuf"), span=st.span))
            init_call = CCall(
                callee=CIdent(name="zc_ftf_buf_init", span=st.span),
                args=(CUnaryOp(op="&", operand=CIdent(name=ftf_name, span=st.span), span=st.span),),
                span=st.span,
            )
            out.append(CExprStmt(expr=replace(st.expr, value=init_call), span=st.span))
            continue
        if isinstance(st, CBlock):
            out.append(_rewrite_tmpfile_block(st, var_to_ftf, unlink_tmpls, declared))
        elif isinstance(st, CIf):
            out.append(
                replace(
                    st,
                    cond=_rewrite_tmpfile_expr(st.cond, var_to_ftf, unlink_tmpls),
                    then_branch=(
                        _rewrite_tmpfile_block(st.then_branch, var_to_ftf, unlink_tmpls, declared)
                        if isinstance(st.then_branch, CBlock)
                        else _rewrite_stmt_with_expr_fn(st.then_branch, lambda e: _rewrite_tmpfile_expr(e, var_to_ftf, unlink_tmpls))
                    ),
                    else_branch=(
                        _rewrite_tmpfile_block(st.else_branch, var_to_ftf, unlink_tmpls, declared)
                        if isinstance(st.else_branch, CBlock)
                        else (
                            _rewrite_stmt_with_expr_fn(st.else_branch, lambda e: _rewrite_tmpfile_expr(e, var_to_ftf, unlink_tmpls))
                            if st.else_branch is not None
                            else None
                        )
                    ),
                )
            )
        else:
            out.append(_rewrite_stmt_with_expr_fn(st, lambda e: _rewrite_tmpfile_expr(e, var_to_ftf, unlink_tmpls)))
    return replace(block, stmts=tuple(out))


def lower_posix_tmpfiles_unit(unit: CLiftUnit) -> PosixTmpFileLoweringResult:
    """Analyze every function in `unit` and lower proved non-escaping `mkstemp()` tmpfiles."""
    lowered: List[PosixTmpFileDecision] = []
    kept: List[PosixTmpFileDecision] = []
    new_funcs: List[CFuncDecl] = []

    for fn in unit.functions:
        if fn.body is None:
            new_funcs.append(fn)
            continue
        cands: Dict[str, Optional[str]] = {}
        _collect_local_tmpfile_fds(fn.body, cands)
        if not cands:
            new_funcs.append(fn)
            continue
        var_to_ftf: Dict[str, str] = {}
        unlink_tmpls: Set[str] = set()
        for vname, tmpl_name in cands.items():
            res = _TmpFileEscapeAnalyzer(vname).analyze_func(fn)
            if res is None:
                continue
            if res == "":
                ftf_name = f"__zc_ftf_{vname}"
                var_to_ftf[vname] = ftf_name
                if tmpl_name:
                    unlink_tmpls.add(tmpl_name)
                lowered.append(
                    PosixTmpFileDecision(
                        func_name=fn.name,
                        var_name=vname,
                        lowered=True,
                        reason="proved non-escaping mkstemp() tmpfile",
                        fasttmp_name=ftf_name,
                    )
                )
            else:
                kept.append(PosixTmpFileDecision(func_name=fn.name, var_name=vname, lowered=False, reason=res))
        if var_to_ftf:
            new_funcs.append(replace(fn, body=_rewrite_tmpfile_block(fn.body, var_to_ftf, unlink_tmpls, set())))
        else:
            new_funcs.append(fn)

    new_includes, added = (
        _add_include_once(unit.includes, FASTTMP_HEADER) if lowered else (unit.includes, ())
    )
    new_unit = replace(unit, includes=new_includes, functions=tuple(new_funcs)) if lowered else unit
    return PosixTmpFileLoweringResult(unit=new_unit, lowered=tuple(lowered), kept=tuple(kept), added_includes=added)


# ---------------------------------------------------------------------------
# Combined driver: `lower_posix_all_unit`
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PosixAllLoweringResult:
    unit: CLiftUnit
    pipes: PosixLoweringResult
    forks: PosixForkLoweringResult
    socketpairs: PosixSocketPairLoweringResult
    anon_mmaps: PosixAnonMmapLoweringResult
    local_mutexes: PosixMutexLoweringResult
    pid_caches: PosixIdCacheLoweringResult
    tmpfiles: PosixTmpFileLoweringResult
    added_includes: Tuple[str, ...] = ()

    @property
    def changed(self) -> bool:
        return (
            self.pipes.changed
            or self.forks.changed
            or self.socketpairs.changed
            or self.anon_mmaps.changed
            or self.local_mutexes.changed
            or self.pid_caches.changed
            or self.tmpfiles.changed
        )

    def to_stats_dict(self) -> Dict[str, object]:
        return {
            "posix_pipes": {
                "lowered": [
                    {"func": d.func_name, "var": d.var_name, "fastpipe": d.fastpipe_name, "reason": d.reason}
                    for d in self.pipes.lowered
                ],
                "kept": [
                    {"func": d.func_name, "var": d.var_name, "reason": d.reason}
                    for d in self.pipes.kept
                ],
            },
            "posix_forks": {
                "lowered": [
                    {"func": d.func_name, "pid_var": d.pid_var, "fastfork": d.fastfork_name, "reason": d.reason}
                    for d in self.forks.lowered
                ],
                "kept": [
                    {"func": d.func_name, "pid_var": d.pid_var, "reason": d.reason}
                    for d in self.forks.kept
                ],
            },
            "posix_socketpairs": {
                "lowered": [
                    {"func": d.func_name, "var": d.var_name, "fastsockpair": d.fastsockpair_name, "reason": d.reason}
                    for d in self.socketpairs.lowered
                ],
                "kept": [
                    {"func": d.func_name, "var": d.var_name, "reason": d.reason}
                    for d in self.socketpairs.kept
                ],
            },
            "posix_anon_mmaps": {
                "lowered": [
                    {"func": d.func_name, "var": d.var_name, "fastmmap": d.fastmmap_name, "reason": d.reason}
                    for d in self.anon_mmaps.lowered
                ],
                "kept": [
                    {"func": d.func_name, "var": d.var_name, "reason": d.reason}
                    for d in self.anon_mmaps.kept
                ],
            },
            "posix_local_mutexes": {
                "lowered": [
                    {"func": d.func_name, "var": d.var_name, "fastmutex": d.fastmutex_name, "reason": d.reason}
                    for d in self.local_mutexes.lowered
                ],
                "kept": [
                    {"func": d.func_name, "var": d.var_name, "reason": d.reason}
                    for d in self.local_mutexes.kept
                ],
            },
            "posix_pid_caches": {
                "lowered": [
                    {
                        "func": d.func_name,
                        "call_count": d.call_count,
                        "in_loop": d.in_loop,
                        "cache": d.cache_name,
                        "reason": d.reason,
                    }
                    for d in self.pid_caches.lowered
                ],
                "kept": [
                    {
                        "func": d.func_name,
                        "call_count": d.call_count,
                        "in_loop": d.in_loop,
                        "reason": d.reason,
                    }
                    for d in self.pid_caches.kept
                ],
            },
            "posix_tmpfiles": {
                "lowered": [
                    {"func": d.func_name, "var": d.var_name, "fasttmp": d.fasttmp_name, "reason": d.reason}
                    for d in self.tmpfiles.lowered
                ],
                "kept": [
                    {"func": d.func_name, "var": d.var_name, "reason": d.reason}
                    for d in self.tmpfiles.kept
                ],
            },
            "posix_catalog_summary": posix_catalog_summary(),
        }


def lower_posix_all_unit(unit: CLiftUnit) -> PosixAllLoweringResult:
    """Run all 7 conservative POSIX zero-syscall lowering passes and combine telemetry."""
    r_pipes = lower_posix_pipes_unit(unit)
    # fork() is left to the kernel. Running the child in-process is not what POSIX
    # says: the pid is made up (1, i.e. init, for a later kill), wait() finds no
    # child, and a fault in the child kills the parent.
    r_forks = PosixForkLoweringResult(unit=r_pipes.unit)
    r_sp = lower_posix_socketpairs_unit(r_pipes.unit)
    r_mmap = lower_posix_anon_mmaps_unit(r_sp.unit)
    r_mutex = lower_posix_local_mutexes_unit(r_mmap.unit)
    r_pid = lower_posix_pid_cache_unit(r_mutex.unit)
    r_tmp = lower_posix_tmpfiles_unit(r_pid.unit)

    added: List[str] = []
    for inc_t in (
        r_pipes.added_includes,
        r_forks.added_includes,
        r_sp.added_includes,
        r_mmap.added_includes,
        r_mutex.added_includes,
        r_pid.added_includes,
        r_tmp.added_includes,
    ):
        for inc in inc_t:
            if inc not in added:
                added.append(inc)

    return PosixAllLoweringResult(
        unit=r_tmp.unit,
        pipes=r_pipes,
        forks=r_forks,
        socketpairs=r_sp,
        anon_mmaps=r_mmap,
        local_mutexes=r_mutex,
        pid_caches=r_pid,
        tmpfiles=r_tmp,
        added_includes=tuple(added),
    )
