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

// shortcut: one wait per statement, not inside `switch`, `for x in table` or
// `defer`, and not in a called function; lift those when a program needs them.
"""

from __future__ import annotations

from dataclasses import fields, is_dataclass, replace
from typing import Any, Dict, List, Optional, Tuple

from zclang.ast import (
    AssignStmt,
    Block,
    BreakStmt,
    CallExpr,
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
    LetStmt,
    LitExpr,
    Program,
    ReturnStmt,
    TableDef,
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
        clash = sorted(set(self.cols) & set(self.kept_names))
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

    def __init__(self, fn: FnDef, sp: _Splitter, cap: int) -> None:
        self.fn, self.sp, self.cap = fn, sp, cap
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
                    f"{_ROW}.zc_fd = {fd}\n{_ROW}.zc_due = 9223372036854775807\n{_ROW}.zc_pc = {how[2]}\nstop"
                )
            else:
                out.append(f"{self.table}.delete({_ROW}.handle())\nstop")
            out.append("}")
        out.append("}")
        return "\n".join(out)

    def driver(self, name: str, *, virtual: bool) -> str:
        t, v = self.table, self.view
        fd = self.sp.waits_on_fd
        lines = [f"fn {name}() {{", "zc_now: i64 := 0", f"for _ in 0..{_FOREVER} {{",
                 f"if {t}.Run.count() == 0 {{\nstop\n}}", f"{v}.sync()"]
        if virtual:
            lines.append(f"zc_now = max(zc_now, {v}.min())")
        else:
            if fd:
                lines.append(
                    f"zc_task_clear()\nfor zc_w in {t}.Run {{\nif zc_w.zc_fd >= 0 {{\nzc_task_watch(zc_w.zc_fd)\n}}\n}}"
                )
            lines.append(f"zc_task_idle({v}.min())\nzc_now = zc_task_now_ms()")
            if fd:
                lines.append(
                    f"for zc_w in {t}.Run {{\nif zc_w.zc_fd >= 0 && zc_task_ready(zc_w.zc_fd) != 0 {{\n"
                    f"zc_w.zc_fd = -1\nzc_w.zc_due = zc_now\n}}\n}}\n{v}.sync()"
                )
        park_clock = "zc_now" if virtual else "zc_task_now_ms()"
        lines += [f"for {_ROW} in {v}.upto(zc_now) {{", self.steps(park_clock), "}", "}",
                  f"assert({t}.Run.count() == 0, \"task run limit reached\")", "}"]
        return "\n".join(lines)

    def source(self) -> str:
        t, v = self.table, self.view
        cols = ["zc_pc", "zc_due", "zc_fd", *self.sp.cols]
        decl = "\n".join(f"{c}: i64" for c in cols)
        zeros = {"zc_pc": "0", "zc_due": "0", "zc_fd": "-1", **self.sp.cols}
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


def _lower(fn: FnDef, cap: int) -> List[Any]:
    if fn.return_type is not None or fn.generic_params or fn.extern_abi or fn.requires or fn.ensures:
        raise _fail("a `#[task]` is a plain function: no return value, generics or contracts", fn.span)
    sp = _Splitter(fn)
    sp.split()
    writer = _Writer(fn, sp, cap)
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


def lower_tasks(prog: Program) -> Program:
    """Replace every `#[task]` function by its table, view and driver functions."""
    tasks = [(it, _capacity(it)) for it in prog.items if isinstance(it, FnDef)]
    if all(cap is None for _, cap in tasks):
        return prog
    caps = {id(it): cap for it, cap in tasks if cap is not None}
    clock = parse_source(
        'extern "C" {\n'
        "fn zc_task_now_ms() -> i64\nfn zc_task_clear()\nfn zc_task_watch(fd: i64)\n"
        "fn zc_task_idle(until_ms: i64)\nfn zc_task_ready(fd: i64) -> i64\n}\n",
        filename="<task clock>",
    ).items[0]
    assert isinstance(clock, ExternBlock)
    items: List[Any] = [replace(clock, cimport_header="zc_task.h")]
    for it in prog.items:
        cap = caps.get(id(it))
        items.extend(_lower(it, cap) if cap is not None else (it,))
    return replace(prog, items=tuple(items), cimport_headers=(*prog.cimport_headers, "zc_task.h"))
