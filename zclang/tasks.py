"""`#[task]`: a function that waits becomes rows of a table.

    #[task(cap = 64)]
    fn blink(id: i64, times: i64) {
        for i in 0..times {
            task_sleep(10)
            report(id, i)
        }
    }

turns into a table with one row per started task (its parameters, its locals and
`zc_pc`, the place to resume) and these functions:

    blink_spawn(id, times)   add a row
    blink_run()              run until no row is left; one blocking call for all
    blink_run_virtual()      the same on a clock that jumps to the next deadline
    blink_pending() -> i64   rows left

Nothing else changes: the generated code is ordinary ZC and is checked as such.
Waits are `task_sleep(ms)` and `task_readable(fd)`, written in the task itself.

A task may instead receive values, with `task_recv()`. It is then accepted only
when it can run with no row at all: each value is counted where the total would
have gone, as soon as it arrives, and the only wall left is the end. Sums,
counts, `max`, `min`, filters on the value, direct additions into a table by a
key taken from the value, and a second stage using the same operation qualify.

    for _ in 0..n {                   blink_send(id, value) adds the value
        v: i64 := task_recv()    =>   straight into `Out.One.total`;
        sum += v                      blink_pending() is the number of values
    }                                 still expected.
    for r in Out.One { r.total += sum }

`walls(program)` says which waits are walls and which are not.

// shortcut: one wait per statement, not inside `switch`, `for x in table` or
// `defer`, and not in a called function; a receiving task must have the shape
// above. Keep a row per task for the other shapes when a program needs it.
"""

from __future__ import annotations

import hashlib
from dataclasses import fields, is_dataclass, replace
from typing import Any, Dict, List, Optional, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    BreakStmt,
    CallExpr,
    CastExpr,
    ContinueStmt,
    ExprStmt,
    ExternBlock,
    FieldExpr,
    FnDef,
    ForEachStmt,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    Program,
    ReturnStmt,
    TableDef,
    UnaryExpr,
    WhileStmt,
)
from zclang.errors import SourceSpan, ZcError
from zclang.parser import parse_source

_WAITS = ("task_sleep", "task_readable")
_ROW = "zc_t"
_DEFAULT_CAP = 1024
_FOREVER = 1_000_000_000  # loop bound the termination check can see
_LOOPS = (ForStmt, WhileStmt, ForEachStmt)


def _fail(message: str, span: SourceSpan, hint: str = "") -> ZcError:
    return ZcError.single(code="E2001", message=message, span=span, hint=hint or None)


def _children(node: Any) -> List[Any]:
    if isinstance(node, (list, tuple)):
        return list(node)
    if is_dataclass(node) and not isinstance(node, SourceSpan):
        return [getattr(node, f.name) for f in fields(node) if f.name != "span"]
    return []


def _wait_of(expr: Any) -> Optional[str]:
    if isinstance(expr, CallExpr) and isinstance(expr.callee, IdentExpr) and expr.callee.name in _WAITS:
        return expr.callee.name
    return None


def _leaves(node: Any, loops: Tuple[Optional[str], ...] = ()) -> bool:
    """Does `node` wait, return, or jump out of itself? Then it must be split."""
    if _wait_of(node) or isinstance(node, ReturnStmt):
        return True
    if isinstance(node, (BreakStmt, ContinueStmt)):
        return not loops if node.label is None else node.label not in loops
    if isinstance(node, _LOOPS):
        loops = (*loops, node.label)
    return any(_leaves(c, loops) for c in _children(node))


def _on_row(node: Any, cols: Dict[str, Any]) -> Any:
    """Read and write the task's variables in its row."""
    if isinstance(node, IdentExpr) and node.name in cols:
        return FieldExpr(target=IdentExpr(name=_ROW, span=node.span), field=node.name, span=node.span)
    if isinstance(node, tuple):
        return tuple(_on_row(c, cols) for c in node)
    if is_dataclass(node) and not isinstance(node, SourceSpan):
        changed = {}
        for f in fields(node):
            if f.name == "span" or (f.name == "callee" and isinstance(getattr(node, "callee", None), IdentExpr)):
                continue
            old = getattr(node, f.name)
            new = _on_row(old, cols)
            if new is not old and new != old:
                changed[f.name] = new
        return replace(node, **changed) if changed else node
    return node


class _Splitter:
    """Cut a task body into numbered blocks that each end by moving `zc_pc`."""

    def __init__(self, fn: FnDef) -> None:
        self.fn = fn
        self.cols: Dict[str, str] = {}  # column -> zero literal
        self.types: Dict[str, Any] = {}  # column -> TypeExpr, None for i64
        self.blocks: List[Tuple[List[Any], Tuple[Any, ...]]] = []
        self.parts: List[List[Any]] = []
        self.ends: List[Optional[Tuple[Any, ...]]] = []
        self.loops: List[Tuple[Optional[str], int, int]] = []  # label, `next` block, `stop` block
        self.loop_vars: List[str] = []  # of the loops being split
        self.counters: set = set()  # columns made by a `for`; a later `for` may reuse one
        self.kept_names: Dict[str, SourceSpan] = {}
        self.waits_on_fd = False
        self.temps = 0

    def column(self, name: str, type_expr: Any, span: SourceSpan, *, loop_var: bool = False) -> None:
        if name.startswith("zc_"):
            raise _fail(f"`{name}`: names starting with `zc_` are reserved in a `#[task]`", span)
        if name in self.cols and not (loop_var and name in self.counters and name not in self.loop_vars):
            raise _fail(f"`{name}` is declared twice in this `#[task]`", span, "give each variable its own name")
        spelled = getattr(type_expr, "name", None) if type_expr is not None else "i64"
        zero = (
            "false" if spelled == "bool"
            else "0.0" if spelled in ("f32", "f64")
            else "0" if spelled and spelled[0] in "iu"
            else None
        )
        if zero is None:
            raise _fail(
                f"`{name}` lives across a wait, so it must be a number or a bool", span,
                "keep arrays, structs and slices outside the task and index them with a number",
            )
        self.cols[name], self.types[name] = zero, type_expr

    def new_block(self) -> int:
        self.parts.append([])
        self.ends.append(None)
        return len(self.parts) - 1

    def end(self, *how: Any) -> None:
        """Close the current block; whatever follows goes in a fresh one."""
        if self.ends[self.cur] is None:
            self.ends[self.cur] = how

    def split(self) -> None:
        for p in self.fn.params:
            self.column(p.name, p.type_expr, p.span)
        self.cur = self.new_block()
        self.body(self.fn.body)
        self.end("done")
        clash = sorted(set(self.cols) & set(self.kept_names) - {"_"})  # `_` is never read
        if clash:
            raise _fail(f"`{clash[0]}` is declared twice in this `#[task]`", self.kept_names[clash[0]])

    def body(self, block: Block) -> None:
        for st in block.stmts:
            self.stmt(st)
        if block.tail_expr is not None:
            self.stmt(ExprStmt(expr=block.tail_expr, span=block.tail_expr.span))

    def note_kept(self, node: Any) -> None:
        if isinstance(node, IdentBind):
            self.kept_names[node.name] = node.span
        elif isinstance(node, (ForStmt, ForEachStmt)):
            self.kept_names[node.var] = node.span
        for c in _children(node):
            self.note_kept(c)

    def stmt(self, st: Any) -> None:
        if isinstance(st, LetStmt):
            if _leaves(st):
                raise _fail("a wait has no value to bind: write it on its own line", st.span)
            if isinstance(st.bind, IdentBind) and st.bind.name == "_":
                self.parts[self.cur].append(st)  # discarded: nothing lives across a wait
                return
            if not isinstance(st.bind, IdentBind) or st.type_expr is None or st.init is None:
                raise _fail(
                    "a variable that lives across waits needs a name, a type and a value", st.span,
                    "write `x: i64 := ...`",
                )
            self.column(st.bind.name, st.type_expr, st.span)
            self.parts[self.cur].append(AssignStmt(
                target=FieldExpr(target=IdentExpr(name=_ROW, span=st.span), field=st.bind.name, span=st.span),
                value=st.init, span=st.span,
            ))
            return
        if isinstance(st, ExprStmt) and _wait_of(st.expr):
            call = st.expr
            if len(call.args) != 1:
                raise _fail(f"`{call.callee.name}` takes one argument", st.span)
            after = self.new_block()
            self.waits_on_fd |= call.callee.name == "task_readable"
            self.end(call.callee.name, call.args[0], after)
            self.cur = after
            return
        if not _leaves(st):
            self.note_kept(st)
            self.parts[self.cur].append(st)
            return
        if isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr):
            self.branch(st.expr)
        elif isinstance(st, ForStmt):
            self.for_loop(st)
        elif isinstance(st, WhileStmt):
            if st.cond_inits:
                raise _fail("`while` with a binding cannot hold a wait", st.span)
            head, inside, out = self.new_block(), self.new_block(), self.new_block()
            self.end("goto", head)
            self.cur = head
            self.end("branch", st.cond, inside, out)
            self.loop(st.label, head, out, inside, st.body)
        elif isinstance(st, (BreakStmt, ContinueStmt)):
            target = next((lp for lp in reversed(self.loops) if st.label in (None, lp[0])), None)
            if target is None:
                raise _fail("no loop to leave here", st.span)
            self.end("goto", target[2] if isinstance(st, BreakStmt) else target[1])
            self.cur = self.new_block()
        elif isinstance(st, ReturnStmt):
            if st.value is not None:
                raise _fail("a `#[task]` returns no value", st.span)
            self.end("done")
            self.cur = self.new_block()
        else:
            raise _fail("a wait cannot be inside this statement", st.span, "use `if`, `for` or `while`")

    def branch(self, node: IfExpr) -> None:
        if node.cond_inits:
            raise _fail("`if` with a binding cannot hold a wait", node.span)
        yes, no, after = self.new_block(), self.new_block(), self.new_block()
        self.end("branch", node.cond, yes, no)
        for start, arm in ((yes, node.then_block), (no, node.else_branch)):
            self.cur = start
            if isinstance(arm, IfExpr):
                self.branch(arm)
            elif arm is not None:
                self.body(arm)
            self.end("goto", after)
        self.cur = after

    def for_loop(self, st: ForStmt) -> None:
        self.column(st.var, None, st.span, loop_var=True)
        self.counters.add(st.var)
        self.temps += 1
        limit = f"zc_end_{self.temps}"
        self.cols[limit], self.types[limit] = "0", None

        def at(name: str) -> FieldExpr:
            return FieldExpr(target=IdentExpr(name=_ROW, span=st.span), field=name, span=st.span)

        self.parts[self.cur] += [
            AssignStmt(target=at(st.var), value=st.start, span=st.span),
            AssignStmt(target=at(limit), value=st.end, span=st.span),
        ]
        head, inside, step, out = (self.new_block() for _ in range(4))
        self.end("goto", head)
        self.cur = head
        self.end("for", st.var, limit, st.inclusive, inside, out)
        self.parts[step].append(AssignStmt(
            target=at(st.var), value=LitExpr(kind="int", value=1, suffix=None, span=st.span), op="+", span=st.span,
        ))
        self.ends[step] = ("goto", head)
        self.loop_vars.append(st.var)
        self.loop(st.label, step, out, inside, st.body)
        self.loop_vars.pop()

    def loop(self, label: Optional[str], again: int, out: int, inside: int, body: Block) -> None:
        self.loops.append((label, again, out))
        self.cur = inside
        self.body(body)
        self.end("goto", again)
        self.loops.pop()
        self.cur = out


class _Writer:
    """The generated program, as ZC text with holes for the user's own nodes."""

    def __init__(self, fn: FnDef, sp: _Splitter, cap: int, waiters: int) -> None:
        self.fn, self.sp, self.cap = fn, sp, cap
        self.set = waiters  # this task's own group of descriptor waiters
        self.holes: List[Any] = []
        name = fn.name
        self.table, self.view = f"{name}__tasks", f"{name}__next"

    def hole(self, node: Any, kind: str = "expr") -> str:
        self.holes.append(node)
        return f"zc__{kind}({len(self.holes) - 1})"

    def steps(self, now: str) -> str:
        """The dispatch loop for one woken row."""
        cols = self.sp.cols
        out = [f"for _ in 0..{_FOREVER} {{"]
        for k, (part, how) in enumerate(zip(self.sp.parts, self.sp.ends)):
            out.append(f"if {_ROW}.zc_pc == {k} {{")
            if part:
                out.append(self.hole(tuple(_on_row(s, cols) for s in part), "stmts"))
            kind = how[0]
            if kind == "goto":
                out.append(f"{_ROW}.zc_pc = {how[1]}\nnext")
            elif kind == "branch":
                cond = self.hole(_on_row(how[1], cols))
                out.append(f"if {cond} {{\n{_ROW}.zc_pc = {how[2]}\n}} else {{\n{_ROW}.zc_pc = {how[3]}\n}}\nnext")
            elif kind == "for":
                _, var, limit, inclusive, inside, after = how
                test = "<=" if inclusive else "<"
                out.append(
                    f"if {_ROW}.{var} {test} {_ROW}.{limit} {{\n{_ROW}.zc_pc = {inside}\n}} "
                    f"else {{\n{_ROW}.zc_pc = {after}\n}}\nnext"
                )
            elif kind == "task_sleep":
                ms = self.hole(_on_row(how[1], cols))
                out.append(f"{_ROW}.zc_due = {now} + {ms}\n{_ROW}.zc_pc = {how[2]}\nstop")
            elif kind == "task_readable":
                fd = self.hole(_on_row(how[1], cols))
                out.append(
                    f"{_ROW}.zc_fd = {fd}\n{_ROW}.zc_due = 9223372036854775807\n{_ROW}.zc_pc = {how[2]}\n"
                    f"{self.await_(_ROW)}\nstop"
                )
            else:
                out.append(f"{self.table}.delete({_ROW}.handle())\nstop")
            out.append("}")
        out.append("}")
        return "\n".join(out)

    def await_(self, row: str) -> str:
        return f"zc_task_await({self.set}, {row}.zc_fd, {self.table}.zc_key({row}.handle()))"

    def driver(self, name: str, *, virtual: bool) -> str:
        t, v = self.table, self.view
        fd = self.sp.waits_on_fd
        lines = [f"fn {name}() {{", "zc_now: i64 := 0"]
        if fd and not virtual:
            # Rows already waiting (a run that follows another, or new code after a reload).
            lines.append(
                f"zc_task_clear({self.set})\nfor zc_w in {t}.Run {{\nif zc_w.zc_fd >= 0 {{\n"
                f"{self.await_('zc_w')}\n}}\n}}"
            )
        lines += [f"for _ in 0..{_FOREVER} {{", f"if {t}.Run.count() == 0 {{\nstop\n}}", f"{v}.sync()"]
        if virtual:
            lines.append(f"zc_now = max(zc_now, {v}.min())")
        else:
            lines.append(f"zc_task_idle({self.set}, {v}.min())\nzc_now = zc_task_now_ms()")
            if fd:
                # From each event straight to its row: rows still waiting are not looked at.
                lines.append(
                    f"for _ in 0..{_FOREVER} {{\nzc_key := zc_task_next({self.set})\nif zc_key < 0 {{\nstop\n}}\n"
                    f"{t}.zc_wake(zc_key, zc_now)\n}}\n{v}.sync()"
                )
        park_clock = "zc_now" if virtual else "zc_task_now_ms()"
        lines += [f"for {_ROW} in {v}.upto(zc_now) {{", self.steps(park_clock), "}", "}",
                  f"assert({t}.Run.count() == 0, \"task run limit reached\")", "}"]
        return "\n".join(lines)

    def scheduled(self) -> List[str]:
        """The pieces `run_until_idle` drives: one non-blocking pass over the
        rows that are due, the next deadline, and what to wait on."""
        name, t, v, fd = self.fn.name, self.table, self.view, self.sp.waits_on_fd
        step = [f"fn {name}__step() -> bool {{", f"if {t}.Run.count() == 0 {{\nreturn false\n}}", f"{v}.sync()",
                "zc_now: i64 := zc_task_now_ms()"]
        if fd:
            step.append(
                f"zc_task_idle({self.set}, zc_now)\nfor _ in 0..{_FOREVER} {{\nzc_key := zc_task_next({self.set})\n"
                f"if zc_key < 0 {{\nstop\n}}\n{t}.zc_wake(zc_key, zc_now)\n}}\n{v}.sync()"
            )
        step += ["zc_ran: bool := false", f"for {_ROW} in {v}.upto(zc_now) {{", "zc_ran = true",
                 self.steps("zc_task_now_ms()"), "}", "zc_ran", "}"]
        rearm = [f"fn {name}__rearm() {{"]
        if fd:
            rearm.append(
                f"zc_task_clear({self.set})\nfor zc_w in {t}.Run {{\nif zc_w.zc_fd >= 0 {{\n"
                f"{self.await_('zc_w')}\n}}\n}}"
            )
        rearm.append("}")
        return [
            "\n".join(step),
            f"fn {name}__due() -> i64 {{\nif {t}.Run.count() == 0 {{\nreturn -1\n}}\n{v}.sync()\n{v}.min()\n}}",
            "\n".join(rearm),
            f"fn {name}__watch() -> i64 {{\n{1 << self.set if fd else 0}\n}}",
        ]

    def source(self) -> str:
        t, v = self.table, self.view
        # A resume point is a number: a reload may only hand rows to code whose
        # waits are cut the same way, so the cut is part of the table's layout.
        cut = repr([tuple(x for x in how if isinstance(x, (str, int))) for how in self.sp.ends])
        shape = "zc_cut_" + hashlib.sha1(cut.encode()).hexdigest()[:8]
        cols = ["zc_pc", "zc_due", "zc_fd", *self.sp.cols, shape]
        decl = "\n".join(f"{c}: i64" for c in cols)
        zeros = {"zc_pc": "0", "zc_due": "0", "zc_fd": "-1", **self.sp.cols, shape: "0"}
        args = ", ".join(
            self.hole(IdentExpr(name=c, span=self.fn.span)) if c in {p.name for p in self.fn.params} else zeros[c]
            for c in cols
        )
        out = [
            f"table {t} [cap {self.cap}] {{\nstate Run {{\n{decl}\n}}\n}}",
            f"incremental view {v} := from {t}.Run min(zc_due)",
            f"fn {self.fn.name}_spawn() {{\n_ := {t}.spawn_Run({args})\n}}",
            f"fn {self.fn.name}_pending() -> i64 {{\n{t}.Run.count()\n}}",
            self.driver(f"{self.fn.name}_run", virtual=False),
            *self.scheduled(),
        ]
        if not self.sp.waits_on_fd:
            out.append(self.driver(f"{self.fn.name}_run_virtual", virtual=True))
        return "\n\n".join(out) + "\n"


def _fill(node: Any, holes: List[Any]) -> Any:
    """Put the user's nodes back into the parsed skeleton."""

    def hole_of(expr: Any, kind: str) -> Optional[int]:
        if isinstance(expr, CallExpr) and isinstance(expr.callee, IdentExpr) and expr.callee.name == f"zc__{kind}":
            return expr.args[0].value
        return None

    k = hole_of(node, "expr")
    if k is not None:
        return holes[k]
    if isinstance(node, Block):
        stmts: List[Any] = []
        for st in node.stmts:
            k = hole_of(st.expr, "stmts") if isinstance(st, ExprStmt) else None
            stmts.extend(holes[k] if k is not None else (_fill(st, holes),))
        tail = node.tail_expr
        k = hole_of(tail, "stmts")
        if k is not None:
            stmts.extend(holes[k])
            tail = None
        return replace(node, stmts=tuple(stmts), tail_expr=_fill(tail, holes))
    if isinstance(node, tuple):
        return tuple(_fill(c, holes) for c in node)
    if is_dataclass(node) and not isinstance(node, SourceSpan):
        changed = {}
        for f in fields(node):
            if f.name == "span":
                continue
            old = getattr(node, f.name)
            new = _fill(old, holes)
            if new is not old and new != old:
                changed[f.name] = new
        return replace(node, **changed) if changed else node
    return node


def _capacity(fn: FnDef) -> Optional[int]:
    """The `#[task]` capacity of `fn`, or None if it is not a task."""
    for attr in fn.attrs:
        if attr.name != "task":
            continue
        cap = _DEFAULT_CAP
        for arg in attr.args:
            if arg.key != "cap" or not str(arg.value).isdigit() or int(arg.value) < 1:
                raise _fail("write `#[task]` or `#[task(cap = 64)]`", attr.span)
            cap = int(arg.value)
        return cap
    return None


def _lower(fn: FnDef, cap: int, waiters: int) -> List[Any]:
    if fn.return_type is not None or fn.generic_params or fn.extern_abi or fn.requires or fn.ensures:
        raise _fail("a `#[task]` is a plain function: no return value, generics or contracts", fn.span)
    sp = _Splitter(fn)
    sp.split()
    writer = _Writer(fn, sp, cap, waiters if sp.waits_on_fd else 0)
    items = []
    for item in parse_source(writer.source(), filename=f"<task {fn.name}>").items:
        item = _fill(item, writer.holes)
        if isinstance(item, TableDef):
            state = item.states[0]
            typed = tuple(
                replace(c, type_expr=sp.types[c.name]) if sp.types.get(c.name) is not None else c
                for c in state.columns
            )
            item = replace(item, states=(replace(state, columns=typed),))
        elif isinstance(item, FnDef):
            if item.name == f"{fn.name}_spawn":
                item = replace(item, params=fn.params)
            # Other attributes (`#[caps]`, `#[deterministic]`) hold for all of the task's code.
            item = replace(item, attrs=tuple(a for a in fn.attrs if a.name != "task"), is_pub=fn.is_pub)
        # Errors in generated code, and `[caps]` of zc.toml, belong to the file of the task.
        items.append(replace(item, span=fn.span))
    return items


_CASTS = ("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "usize", "isize")


def _awaits(node: Any) -> bool:
    return _wait_of(node) == "task_readable" or any(_awaits(c) for c in _children(node))


def _receives(node: Any) -> bool:
    if isinstance(node, CallExpr) and isinstance(node.callee, IdentExpr) and node.callee.name == "task_recv":
        return True
    return any(_receives(c) for c in _children(node))


def _pure(expr: Any, names: Tuple[str, ...], why: str) -> Any:
    """`expr` if it is arithmetic on `names` and numbers only: same result in any order."""
    if isinstance(expr, LitExpr) or (isinstance(expr, IdentExpr) and expr.name in names):
        return expr
    if isinstance(expr, BinExpr):
        _pure(expr.left, names, why)
        _pure(expr.right, names, why)
        return expr
    if isinstance(expr, UnaryExpr):
        _pure(expr.operand, names, why)
        return expr
    if isinstance(expr, CastExpr):
        _pure(expr.expr, names, why)
        return expr
    if (isinstance(expr, CallExpr) and isinstance(expr.callee, IdentExpr) and expr.callee.name in _CASTS
            and len(expr.args) == 1):
        _pure(expr.args[0], names, why)
        return expr
    raise _fail(why, expr.span)


def _put(node: Any, values: Dict[str, Any]) -> Any:
    """Replace names by expressions."""
    if isinstance(node, IdentExpr):
        return values.get(node.name, node)
    if isinstance(node, tuple):
        return tuple(_put(c, values) for c in node)
    if is_dataclass(node) and not isinstance(node, SourceSpan):
        changed = {}
        for f in fields(node):
            if f.name == "span" or (f.name == "callee" and isinstance(getattr(node, "callee", None), IdentExpr)):
                continue
            old = getattr(node, f.name)
            new = _put(old, values)
            if new is not old and new != old:
                changed[f.name] = new
        return replace(node, **changed) if changed else node
    return node


def _same(a: Any, b: Any) -> bool:
    """The same expression, wherever it was written."""
    if type(a) is not type(b):
        return False
    if isinstance(a, (list, tuple)):
        return len(a) == len(b) and all(map(_same, a, b))
    if is_dataclass(a) and not isinstance(a, SourceSpan):
        return all(_same(getattr(a, f.name), getattr(b, f.name)) for f in fields(a) if f.name != "span")
    return a == b


def _stmts(block: Block) -> List[Any]:
    tail = block.tail_expr
    return [*block.stmts, *((ExprStmt(expr=tail, span=tail.span),) if tail is not None else ())]


def _literal(expr: Any) -> Optional[int]:
    if isinstance(expr, LitExpr) and expr.kind == "int":
        return expr.value
    if isinstance(expr, UnaryExpr) and expr.op == "-":
        value = _literal(expr.operand)
        return None if value is None else -value
    return None


def _fold(st: Any, is_place: Any) -> Optional[Tuple[str, Any, Any]]:
    """`st` as `place = place OP value` with OP in +, max, min: (op, place, value)."""
    if isinstance(st, AssignStmt) and is_place(st.target):
        if st.op == "+":
            return "+", st.target, st.value
        v = st.value
        if (st.op is None and isinstance(v, CallExpr) and getattr(v.callee, "name", None) in ("max", "min")
                and len(v.args) == 2):
            for place, other in (v.args, v.args[::-1]):
                if _same(place, st.target):
                    return v.callee.name, st.target, other
        return None
    # `if value > place { place = value }` and its mirror images
    if isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr):
        node = st.expr
        cond, body = node.cond, _stmts(node.then_block)
        if node.else_branch is None and not node.cond_inits and isinstance(cond, BinExpr) \
                and cond.op in ("<", "<=", ">", ">=") and len(body) == 1:
            set_ = body[0]
            if isinstance(set_, AssignStmt) and set_.op is None and is_place(set_.target):
                bigger = cond.op in (">", ">=")
                if _same(cond.left, set_.value) and _same(cond.right, set_.target):
                    return "max" if bigger else "min", set_.target, set_.value
                if _same(cond.left, set_.target) and _same(cond.right, set_.value):
                    return "min" if bigger else "max", set_.target, set_.value
    return None


def _apply(op: str, place: Any, value: Any, span: SourceSpan) -> AssignStmt:
    if op == "+":
        return AssignStmt(target=place, value=value, op="+", span=span)
    call = CallExpr(callee=IdentExpr(name=op, span=span), args=(place, value), span=span)
    return AssignStmt(target=place, value=call, span=span)


class _Output:
    """One place a total ends up: a column, or (second stage) another task."""

    def __init__(self, total: str, op: str, loop: ForEachStmt, place: Any) -> None:
        self.total, self.op, self.loop, self.place = total, op, loop, place

    def statement(self, value: Any, key: Dict[str, Any]) -> ForEachStmt:
        """`for x in T.S { x.column[..] OP= value }`, with the address replaced."""
        place = self.place
        if isinstance(place, IndexExpr):
            place = replace(place, index=_put(place.index, key))
        new = _apply(self.op, place, value, self.loop.span)
        return replace(self.loop, body=replace(self.loop.body, stmts=(new,), tail_expr=None))

    def where(self) -> str:
        return f"{self.loop.iterable.target.name}.{self.loop.iterable.field}"


def _row_place(st: ForEachStmt) -> Any:
    def is_place(target: Any) -> bool:
        if isinstance(target, IndexExpr):
            target = target.target
        return isinstance(target, FieldExpr) and getattr(target.target, "name", None) == st.var

    return is_place


class _Received:
    """The shape of a task that can be replaced by deltas, or the reason it cannot."""

    def __init__(self, fn: FnDef, senders: Tuple[str, ...] = ()) -> None:
        if not fn.params or getattr(fn.params[0].type_expr, "name", None) != "i64":
            raise _fail("a receiving `#[task]` takes its address first: `(id: i64, ...)`", fn.span)
        self.fn = fn
        self.address = fn.params[0].name
        params = tuple(p.name for p in fn.params)
        stmts = _stmts(fn.body)
        self.inits: Dict[str, int] = {}
        while stmts and isinstance(stmts[0], LetStmt):
            st = stmts.pop(0)
            value = _literal(st.init)
            if not (isinstance(st.bind, IdentBind) and getattr(st.type_expr, "name", None) == "i64"
                    and value is not None):
                raise _fail("wall: a total must start as `name: i64 := number`", st.span)
            self.inits[st.bind.name] = value
        if not stmts or not isinstance(stmts[0], ForStmt):
            raise _fail("wall: a receiving task is its totals, one `for` that receives, then the totals' use", fn.span)
        loop = stmts.pop(0)
        if not (_literal(loop.start) == 0 and not loop.inclusive):
            raise _fail("wall: write the receiving loop as `for _ in 0..n`", loop.span)
        self.count = _pure(loop.end, params, "wall: the number of values must come from the parameters")
        body = _stmts(loop.body)
        first = body.pop(0) if body else None
        if not (isinstance(first, LetStmt) and isinstance(first.bind, IdentBind)
                and getattr(first.type_expr, "name", None) == "i64" and isinstance(first.init, CallExpr)
                and getattr(first.init.callee, "name", None) == "task_recv" and not first.init.args):
            raise _fail("wall: the loop must start with `v: i64 := task_recv()`", loop.span)
        self.value = first.bind.name
        self.ops: Dict[str, str] = {}  # total -> the one operation that fills it
        # Per value: (conditions, total or None, op, value, the `for` of a direct update)
        self.steps: List[Tuple[Tuple[Any, ...], Optional[str], str, Any, Optional[_Output]]] = []
        self.plain = True  # every value goes into one total, unchanged and unfiltered
        self._take(body, ())

        self.outputs: List[_Output] = []
        self.sends: List[Tuple[str, Any, str, SourceSpan]] = []  # second stage: task, key, total
        for st in stmts:
            self._use(st, senders)
        used = {o.total for o in self.outputs} | {total for _, _, total, _ in self.sends}
        if set(self.inits) - used:
            raise _fail("wall: a total is never put anywhere", fn.span)

    def _take(self, body: List[Any], conds: Tuple[Any, ...]) -> None:
        names = (self.value, self.address)
        why = "wall: what is counted must come from the value and the address alone"
        for st in body:
            fold = _fold(st, lambda t: isinstance(t, IdentExpr) and t.name in self.inits)
            if fold is not None:
                op, place, value = fold
                if self.ops.setdefault(place.name, op) != op:
                    raise _fail(f"wall: `{place.name}` is filled by two different operations", st.span)
                _pure(value, names, why)
                self.plain &= not conds and getattr(value, "name", None) == self.value
                self.steps.append((conds, place.name, op, value, None))
                continue
            self.plain = False
            if isinstance(st, ForEachStmt):
                inner = _stmts(st.body)
                fold = _fold(inner[0], _row_place(st)) if len(inner) == 1 else None
                if fold is not None:
                    op, place, value = fold
                    if isinstance(place, IndexExpr):
                        _pure(place.index, names, why)
                    _pure(value, names, why)
                    self.steps.append((conds, None, op, value, _Output("", op, st, place)))
                    continue
            elif isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr):
                node = st.expr
                if node.else_branch is None and not node.cond_inits:
                    cond = _pure(node.cond, names, "wall: the choice depends on more than this value")
                    self._take(_stmts(node.then_block), (*conds, cond))
                    continue
            raise _fail(
                "wall: something happens to a value that depends on the order, or on values not yet "
                "arrived", st.span,
            )

    def _use(self, st: Any, senders: Tuple[str, ...]) -> None:
        """A statement after the loop: where a total goes."""
        if isinstance(st, ForEachStmt):
            inner = _stmts(st.body)
            fold = _fold(inner[0], _row_place(st)) if len(inner) == 1 else None
            if fold is not None and isinstance(fold[2], IdentExpr) and fold[2].name in self.inits:
                op, place, value = fold
                if self.ops.setdefault(value.name, op) != op:
                    raise _fail(f"wall: `{value.name}` is filled with one operation and used with another", st.span)
                if isinstance(place, IndexExpr):
                    _pure(place.index, (self.address,), "wall: where a total goes must come from the address alone")
                self.outputs.append(_Output(value.name, op, st, place))
                return
        call = st.expr if isinstance(st, ExprStmt) else None
        name = getattr(getattr(call, "callee", None), "name", "") if isinstance(call, CallExpr) else ""
        if name.endswith("_send") and name[: -len("_send")] in senders and len(call.args) == 2:
            key, total = call.args
            if isinstance(total, IdentExpr) and total.name in self.inits:
                _pure(key, (self.address,), "wall: where a total goes must come from the address alone")
                self.sends.append((name[: -len("_send")], key, total.name, st.span))
                return
        raise _fail(
            "wall: a total is used for something else than `x.column += total` (or max, min), "
            "so it must be complete first", st.span,
        )

    def check_inits(self) -> None:
        for total, value in self.inits.items():
            if self.ops.get(total, "+") == "+" and value != 0:
                raise _fail(f"wall: the sum `{total}` must start at 0", self.fn.span)


def _calls(node: Any, name: str) -> int:
    own = int(isinstance(node, CallExpr) and getattr(node.callee, "name", None) == name)
    return own + sum(_calls(c, name) for c in _children(node))


def _shapes(prog: Program) -> Dict[str, Any]:
    """Every receiving task: its shape, or the `ZcError` that says why it has none."""
    tasks = {it.name: it for it in prog.items
             if isinstance(it, FnDef) and _capacity(it) is not None and _receives(it.body)}
    out: Dict[str, Any] = {}
    for name, fn in tasks.items():
        try:
            out[name] = _Received(fn, tuple(n for n in tasks if n != name))
            out[name].check_inits()
        except ZcError as err:
            out[name] = err
    # A second stage is folded into the first one: same operation, nothing else done to a
    # subtotal, and nobody else sends to it.
    for name, shape in list(out.items()):
        if isinstance(shape, ZcError):
            continue
        for stage, key, total, span in shape.sends:
            next_ = out[stage]
            try:
                if isinstance(next_, ZcError):
                    raise next_
                if next_.sends or not next_.plain or len(next_.steps) != 1:
                    raise _fail(f"wall: `{stage}` does more than add up what it receives, so each "
                                f"`{name}` must be complete first", span)
                if next_.steps[0][2] != shape.ops.get(total, "+"):
                    raise _fail(f"wall: `{name}` and `{stage}` use different operations, so each "
                                f"`{name}` must be complete first", span)
                if _calls(prog.items, f"{stage}_send") != 1:
                    raise _fail(f"wall: `{stage}` must receive from `{name}` only", span)
            except ZcError as err:
                out[name] = err
    return out


def _lower_received(fn: FnDef, shapes: Dict[str, Any]) -> List[Any]:
    shape = shapes[fn.name]
    if isinstance(shape, ZcError):
        raise shape
    holes: List[Any] = []

    def hole(node: Any, kind: str = "expr") -> str:
        holes.append(node)
        return f"zc__{kind}({len(holes) - 1})"

    n = fn.name
    span = fn.span
    source = next(((name, s) for name, s in shapes.items()
                   if not isinstance(s, ZcError) and any(t == n for t, *_ in s.sends)), None)
    address = IdentExpr(name="zc_id", span=span)
    rename = {shape.address: address, shape.value: IdentExpr(name="zc_value", span=span)}

    def number(value: int) -> LitExpr:
        return LitExpr(kind="int", value=value, suffix=None, span=span)

    def ends(total: str, op: str, value: Any, key: Dict[str, Any]) -> List[Any]:
        """Put `value` where the total `total` of this task ends up."""
        out = [o.statement(value, key) for o in shape.outputs if o.total == total]
        for stage, where, sent, _ in shape.sends:
            if sent == total:
                then = shapes[stage]
                there = {then.address: _put(where, key)}
                out += [o.statement(value, there) for o in then.outputs]
        return out

    deltas: List[Any] = []
    for conds, total, op, value, direct in shape.steps:
        value = _put(value, rename)
        if direct is not None:
            done = [direct.statement(value, rename)]
        else:
            if op != "+":  # the starting number takes part, and taking part twice changes nothing
                value = CallExpr(callee=IdentExpr(name=op, span=span), args=(number(shape.inits[total]), value), span=span)
            done = ends(total, op, value, {shape.address: address})
        for cond in reversed(conds):
            block = Block(stmts=tuple(done), tail_expr=None, span=span)
            done = [ExprStmt(expr=IfExpr(cond=_put(cond, rename), then_block=block, else_branch=None, span=span), span=span)]
        deltas += done
    # A max or a min of nothing is its starting number. A second stage has its own.
    starts = [s for total, value in shape.inits.items() if shape.ops.get(total, "+") != "+"
              for s in ends(total, shape.ops[total], number(value), {})]
    count = hole(shape.count)
    if source is None:
        empty = f"if {count} == 0 {{\n{hole(tuple(starts), 'stmts')}\n}}" if starts else ""
        parts = f"""
table {n}__wall [cap 1] {{
state One {{
left: i64
}}
}}

fn {n}_spawn() {{
if {n}__wall.One.count() == 0 {{
_ := {n}__wall.spawn_One(0)
}}
for zc_w in {n}__wall.One {{
zc_w.left += {count}
}}
{empty}
}}

fn {n}_send(zc_id: i64, zc_value: i64) {{
for zc_w in {n}__wall.One {{
assert(zc_w.left > 0, "a value nobody waits for")
zc_w.left -= 1
}}
{hole(tuple(deltas), "stmts")}
}}

fn {n}_pending() -> i64 {{
zc_left: i64 := 0
for zc_w in {n}__wall.One {{
zc_left = zc_w.left
}}
zc_left
}}
"""
    else:
        # Folded into its source: nothing to receive, and complete when the source is.
        parts = f"""
fn {n}_spawn() {{
{hole(tuple(starts), "stmts")}
}}

fn {n}_pending() -> i64 {{
{source[0]}_pending()
}}
"""
    items = []
    for item in parse_source(parts, filename=f"<task {n}>").items:
        item = _fill(item, holes)
        if isinstance(item, FnDef):
            if item.name == f"{n}_spawn":
                item = replace(item, params=fn.params)
            item = replace(item, attrs=tuple(a for a in fn.attrs if a.name != "task"), is_pub=fn.is_pub)
        items.append(replace(item, span=fn.span))
    return items


def walls(prog: Program) -> List[str]:
    """One line per wait of each `#[task]`: is it a wall, and why. Doubt means wall."""
    out: List[str] = []
    waits = found = 0
    shapes = _shapes(prog)
    for fn in prog.items:
        if not isinstance(fn, FnDef) or _capacity(fn) is None:
            continue

        def at(span: SourceSpan) -> str:
            return f"{span.file}:{span.start_line}: {fn.name}:"

        if fn.name in shapes:
            waits += 1
            found += 1
            shape = shapes[fn.name]
            if isinstance(shape, ZcError):
                d = shape.diagnostics[0]
                out.append(f"{at(d.span)} {d.message}")
                continue
            out.append(f"{at(fn.span)} not a wall: `task_recv` values are counted as they arrive, in any order")
            stage_of = [n for n, sh in shapes.items()
                        if not isinstance(sh, ZcError) and any(t == fn.name for t, *_ in sh.sends)]
            if stage_of:
                found -= 1
                out.append(f"{at(fn.span)} no wall of its own: second stage, counted straight from `{stage_of[0]}`")
                continue
            ends = [o for o in shape.outputs]
            for stage, *_ in shape.sends:
                ends += shapes[stage].outputs
            ends += [step[4] for step in shape.steps if step[4] is not None]
            where = ", ".join(dict.fromkeys(o.where() for o in ends))
            out.append(f"{at(fn.span)} wall: the end. {where} is complete only when {fn.name}_pending() == 0")
            continue

        def visit(node: Any) -> None:
            nonlocal waits, found
            kind = _wait_of(node)
            if kind:
                waits, found = waits + 1, found + 1
                what = "time" if kind == "task_sleep" else "a descriptor"
                out.append(f"{at(node.span)} wall: the task stops here for {what}")
            for c in _children(node):
                visit(c)

        visit(fn.body)
    out.append(f"{waits} wait(s) written, {found} wall(s); waits outside `#[task]` are not examined")
    return out


def lower_tasks(prog: Program) -> Program:
    """Replace every `#[task]` function by its table, view and driver functions."""
    tasks = [(it, _capacity(it)) for it in prog.items if isinstance(it, FnDef)]
    if all(cap is None for _, cap in tasks):
        return prog
    caps = {id(it): cap for it, cap in tasks if cap is not None}
    clock = parse_source(
        'extern "C" {\n'
        "fn zc_task_now_ms() -> i64\nfn zc_task_clear(set: i64)\nfn zc_task_await(set: i64, fd: i64, key: i64)\n"
        "fn zc_task_idle(set: i64, until_ms: i64)\nfn zc_task_next(set: i64) -> i64\n}\n",
        filename="<task clock>",
    ).items[0]
    assert isinstance(clock, ExternBlock)
    items: List[Any] = [replace(clock, cimport_header="zc_task.h")]
    shapes = _shapes(prog)
    waiters = 0
    for it in prog.items:
        cap = caps.get(id(it))
        if cap is None:
            items.append(it)
        else:
            if it.name in shapes:
                items.extend(_lower_received(it, shapes))
            else:
                items.extend(_lower(it, cap, waiters))
                waiters += _awaits(it.body)
    return replace(prog, items=tuple(items), cimport_headers=(*prog.cimport_headers, "zc_task.h"))
