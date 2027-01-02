"""A `flow_read` loop that only adds up is run by the threads that read (std/flow).

    for _k in 0..1000000 {
        n := flow_read(f, buf)?
        if n == 0i64 => stop
        total += count(buf[0..n])          // any body that adds into u64 locals
    }

The body becomes a `#[caps()]` function of the lines, and `flow_sum` runs it in each
reader on the lines that reader has just brought, then adds the results. What proves it
is what already holds for such a function: it sees the lines and nothing else (a local
from outside the loop is refused), and it can do nothing but compute. On top, the
accumulators are only added to, so the order and the places the text is cut do not show.
(`flow_read` never promised where it cuts between two lines.) A loop that does not fit
keeps running as written, and a warning says why.
"""
from __future__ import annotations

import dataclasses
from typing import Iterator, List, Optional, Tuple

from zclang import ast as A
from zclang.parser import parse_source

LEAST_TURNS = 1000000  # a smaller bound could be what ends the loop, not the file


class _Refused(Exception):
    pass


def _nodes(node) -> Iterator[object]:
    if isinstance(node, tuple):
        for x in node:
            yield from _nodes(x)
    elif dataclasses.is_dataclass(node) and not isinstance(node, type):
        yield node
        for f in dataclasses.fields(node):
            if f.name != "span":
                yield from _nodes(getattr(node, f.name))


def _names(node) -> List[str]:
    return [x.name for x in _nodes(node) if isinstance(x, A.IdentExpr)]


def _declared(node) -> List[str]:
    out = [x.name for x in _nodes(node) if isinstance(x, A.IdentBind)]
    return out + [x.var for x in _nodes(node) if isinstance(x, A.ForStmt)]


def _reaches_table(prog: A.Program, rest) -> Optional[str]:
    """A table named by the body or by a function it calls. Every thread would write the
    same one, and neither `#[caps()]` nor the check of `par` refuses that yet."""
    tables = {i.name for i in prog.items if isinstance(i, A.TableDef)}
    if not tables:
        return None
    fns = {i.name: i for i in prog.items if isinstance(i, A.FnDef)}
    seen: set = set()
    todo = [rest]
    while todo:
        for x in _nodes(todo.pop()):
            for name in (getattr(x, "name", None), getattr(x, "field", None)):
                if name in tables:
                    return name
                if name in fns and name not in seen:
                    seen.add(name)
                    todo.append(fns[name].body)
    return None


def _read_call(stmt) -> Optional[Tuple[str, str, str]]:
    """(n, f, buf) for `n := flow_read(f, buf)?`."""
    if not (isinstance(stmt, A.LetStmt) and isinstance(stmt.bind, A.IdentBind) and isinstance(stmt.init, A.TryExpr)):
        return None
    call = stmt.init.expr
    if not (isinstance(call, A.CallExpr) and isinstance(call.callee, A.IdentExpr) and call.callee.name == "flow_read"):
        return None
    if len(call.args) != 2 or not all(isinstance(a, A.IdentExpr) for a in call.args):
        return None
    return stmt.bind.name, call.args[0].name, call.args[1].name


def _stops_at_zero(stmt, n: str) -> bool:
    if not (isinstance(stmt, A.ExprStmt) and isinstance(stmt.expr, A.IfExpr)):
        return False
    e = stmt.expr
    c = e.cond
    return (
        not e.cond_inits
        and e.else_branch is None
        and isinstance(c, A.BinExpr)
        and c.op == "=="
        and isinstance(c.left, A.IdentExpr)
        and c.left.name == n
        and isinstance(c.right, A.LitExpr)
        and c.right.value == 0
        and len(e.then_block.stmts) == 1
        and e.then_block.tail_expr is None
        and isinstance(e.then_block.stmts[0], A.BreakStmt)
        and e.then_block.stmts[0].label is None
    )


def _leaves_the_loop(node, inside: bool = False) -> bool:
    """A `stop`, `next`, `return`, `?` or `defer` that a function cannot take along."""
    if isinstance(node, tuple):
        return any(_leaves_the_loop(x, inside) for x in node)
    if not dataclasses.is_dataclass(node):
        return False
    if isinstance(node, (A.ReturnStmt, A.TryExpr, A.DeferStmt, A.BlockYieldStmt)):
        return True
    if isinstance(node, (A.BreakStmt, A.ContinueStmt)):
        return node.label is not None or not inside
    inside = inside or isinstance(node, (A.ForStmt, A.WhileStmt))
    return any(_leaves_the_loop(getattr(node, f.name), inside) for f in dataclasses.fields(node) if f.name != "span")


def _is_u64(let: A.LetStmt) -> bool:
    if let.type_expr is not None:
        return isinstance(let.type_expr, A.PrimType) and let.type_expr.name == "u64"
    return isinstance(let.init, A.LitExpr) and let.init.suffix == "u64"


def _analyse(fn: A.FnDef, loop: A.ForStmt, rest, f: str, buf: str, n: str) -> List[str]:
    """The accumulators of a loop body that may run in the readers, or why it may not."""
    if not (isinstance(loop.start, A.LitExpr) and loop.start.value == 0 and isinstance(loop.end, A.LitExpr)
            and isinstance(loop.end.value, int) and loop.end.value >= LEAST_TURNS):
        raise _Refused(f"its bound could end it before the file does (write `0..{LEAST_TURNS}` or more)")
    if loop.label or loop.attrs or loop.invariants or loop.decreases or loop.var in _names(rest):
        raise _Refused("the loop counter, a label or an annotation is used")
    if not rest:
        raise _Refused("it does nothing with the lines")
    if _leaves_the_loop(rest):
        raise _Refused("it can leave the loop (`stop`, `next`, `return`, `?` or `defer`)")

    inner = set(_declared(rest))
    accs: List[str] = []
    own_reads = 0  # the `x` on the right of `x = x + e`
    for a in (x for x in _nodes(rest) if isinstance(x, A.AssignStmt)):
        root = a.target
        while not isinstance(root, A.IdentExpr):
            root = getattr(root, "target", None) or getattr(root, "obj", None)
            if root is None:
                raise _Refused("it assigns to something that is not a local variable")
        if root.name in inner:
            continue
        if root is not a.target:
            raise _Refused(f"it writes into `{root.name}`, which lives outside the loop")
        v = a.value
        own = (a.op is None and isinstance(v, A.BinExpr) and v.op in ("+", "+%")
               and isinstance(v.left, A.IdentExpr) and v.left.name == root.name)
        if not (a.op in ("+", "+%") or own):
            raise _Refused(f"`{root.name}` is not only added to")
        own_reads += 1 if own else 0
        if root.name not in accs:
            accs.append(root.name)
    if not accs:
        # totals filled by a function are the usual case: say what to write instead
        outside = set(_declared(fn.body)) - inner | {p.name for p in fn.params}
        given = [x for c in _nodes(rest) if isinstance(c, A.CallExpr) for a in c.args for x in _names(a)
                 if x in outside and x not in (buf, n)]
        if given:
            raise _Refused(f"it hands `{given[0]}` to a function, which the compiler does not see as adding: "
                           "add into a `u64` of this function (`total = total +% ...`)")
        raise _Refused("it adds nothing up")
    if len(accs) > 8:
        raise _Refused("more than 8 totals")

    used = _names(rest)
    targets = [a.target.name for a in _nodes(rest)
               if isinstance(a, A.AssignStmt) and isinstance(a.target, A.IdentExpr) and a.target.name in accs]
    if sum(used.count(x) for x in accs) != len(targets) + own_reads:
        raise _Refused("a total is read inside the loop")
    lets = [x for x in _nodes(fn.body) if isinstance(x, A.LetStmt) and isinstance(x.bind, A.IdentBind)]
    for x in accs:
        decls = [d for d in lets if d.bind.name == x]
        if len(decls) != 1 or not _is_u64(decls[0]):
            raise _Refused(f"`{x}` must be declared in this function as `u64` (`{x} := 0u64`)")

    # every use of the buffer is a look at a part of it, and there is none outside the loop
    looks = sum(1 for x in _nodes(rest) if isinstance(x, (A.IndexExpr, A.SubSliceExpr))
                and isinstance(x.target, A.IdentExpr) and x.target.name == buf)
    if used.count(buf) != looks:
        raise _Refused(f"`{buf}` is used whole (only `{buf}[i]` and `{buf}[a..b]` go along)")
    if _names(fn.body).count(buf) != used.count(buf) + 1:
        raise _Refused(f"`{buf}` is also used outside the loop")
    if f in used:
        raise _Refused(f"it uses `{f}` itself")
    outside = set(_declared(fn.body)) | {p.name for p in fn.params}
    for x in used:
        if x in outside and x not in inner and x not in accs and x not in (buf, n):
            raise _Refused(f"it uses `{x}`, from outside the loop")
    return accs


def _synthesise(k: int, f: str, buf: str, n: str, accs: List[str], rest) -> Tuple[A.FnDef, Tuple[A.Stmt, ...]]:
    """The function made of the body, and what replaces the loop."""
    head = f"    {n} := i64(len({buf}))\n" + "".join(f"    {x} := 0u64\n" for x in accs)
    tail = "".join(f"    zc_acc[{i}] = zc_acc[{i}] +% {x}\n" for i, x in enumerate(accs))
    back = "".join(f"    {x} = {x} +% zc_totals{k}[{i}]\n" for i, x in enumerate(accs))
    made = parse_source(
        f"#[caps()]\nfn zc_flow_body_{k}({buf}: const u8[], zc_acc: u64[]) {{\n{head}{tail}}}\n"
        f"fn zc_flow_site() -> u32 ! i32 {{\n    zc_acc{k} := [0u64; 8]\n"
        f"    zc_totals{k}: u64[] := zc_acc{k}[0..8]\n"
        f"    zc_room{k} := {buf}[0..len({buf})]\n"
        f"    zc_code{k} := flow_sum({f}, zc_flow_body_{k}, zc_totals{k}, zc_room{k})\n"
        f"    if zc_code{k} != 0i64 => return Err(i32(zc_code{k}))\n{back}    Ok(0u32)\n}}\n",
        filename="<flow loop>",
    )
    body_fn, site = made.items
    stmts = body_fn.body.stmts
    cut = 1 + len(accs)
    body = dataclasses.replace(body_fn.body, stmts=stmts[:cut] + tuple(rest) + stmts[cut:])
    return dataclasses.replace(body_fn, body=body), site.body.stmts


def rewrite_flow_loops(prog: A.Program) -> Tuple[A.Program, List[Tuple[object, str]], List[object]]:
    """(program, [(span, why not)], spans of the loops moved into the readers)."""
    if not any(getattr(i, "name", None) == "zc_flow_open" for x in prog.items for i in _nodes(x)):
        return prog, [], []
    made: List[A.FnDef] = []
    moved: List[object] = []
    why: List[Tuple[object, str]] = []

    def walk(node, fn):
        if isinstance(node, tuple):
            out = []
            for x in node:
                swapped = attempt(x, fn) if isinstance(x, A.ForStmt) else None
                out.extend(swapped if swapped is not None else [walk(x, fn)])
            return tuple(out) if any(a is not b for a, b in zip(out, node)) or len(out) != len(node) else node
        if not dataclasses.is_dataclass(node):
            return node
        changed = {}
        for f in dataclasses.fields(node):
            if f.name != "span":
                old = getattr(node, f.name)
                new = walk(old, fn)
                if new is not old:
                    changed[f.name] = new
        return dataclasses.replace(node, **changed) if changed else node

    def attempt(loop: A.ForStmt, fn: A.FnDef):
        stmts = loop.body.stmts
        read = _read_call(stmts[0]) if stmts else None
        if read is None:
            return None
        n, f, buf = read
        tail = loop.body.tail_expr
        rest = stmts[2:] + ((A.ExprStmt(tail, tail.span),) if tail is not None else ())
        try:
            if len(stmts) < 2 or not _stops_at_zero(stmts[1], n):
                raise _Refused(f"the line after the read is not `if {n} == 0i64 => stop`")
            accs = _analyse(fn, loop, rest, f, buf, n)
            table = _reaches_table(prog, rest)
            if table is not None:
                raise _Refused(f"it reaches the table `{table}`, which every thread would write")
        except _Refused as no:
            why.append((loop.span, str(no)))
            return None
        body_fn, swapped = _synthesise(len(made) + 1, f, buf, n, accs, rest)
        made.append(body_fn)
        moved.append(loop.span)
        return list(swapped)

    items = []
    for item in prog.items:
        if isinstance(item, A.FnDef):
            body = walk(item.body, item)
            item = item if body is item.body else dataclasses.replace(item, body=body)
        items.append(item)
    if not made:
        return prog, why, []
    return dataclasses.replace(prog, items=tuple(items) + tuple(made)), why, moved
