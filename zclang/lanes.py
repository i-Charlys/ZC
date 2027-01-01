"""Run the rows of a parallel loop several at a time on the CPU.

A body that works on one row at a time waits for each operation before the next
one can start. The same body written with vector values of `ZC_LANES` rows keeps
the core busy with independent rows, with no change to the source program.

A multiply takes several cycles, so a long chain needs many registers of rows in
flight to fill them: a body that holds few values at once runs 128 rows at a time
(64 on ARM, 32 registers of 4), one that holds more runs 64 or 32 so that they
stay in registers. The rows a wide group leaves over run 32 at a time.

Only the loops `gpu_vulkan.plan_vulkan_loop` accepts are rewritten: they cannot
trap and their rows are independent. Bounds and overlap are checked at run time
before the first group; when the check fails, and for the last rows that do not
fill a group, the ordinary row-by-row code runs.
"""

from __future__ import annotations

import re
from types import SimpleNamespace
from typing import Any, Callable, List, Optional, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    ExprStmt,
    ForStmt,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    UnaryExpr,
)
from zclang.gpu_vulkan import plan_vulkan_loop, reach_c
from zclang.typesys import BOOL_TY, I32_TY, I64_TY, U32_TY, U64_TY, SliceTy

# Bodies longer than this are compiled at -O1 and cut into blocks: gcc's time grows
# with the square of a long chain of vector operations, and the code is explicit
# enough already.
LONG_BODY = 96
# Values held between two cuts of a long body.
CUT_EVERY = 16

PREAMBLE = """#if (defined(__GNUC__) || defined(__clang__)) && !defined(ZC_NO_LANES) && !defined(ZC_RT_FORCE_SCALAR_SIMD)
#if defined(__AVX2__) || defined(__aarch64__)
#define ZC_LANES 32
#define ZC_LANES_OK 1
#elif defined(__x86_64__)
/* Built for any x86-64: the grouped loops are AVX2 and run where the machine has it. */
#define ZC_LANES 32
#define ZC_LANES_AVX2_ONLY 1
#define ZC_LANES_OK __builtin_cpu_supports("avx2")
#endif
#endif
#ifdef ZC_LANES
/* Group widths for a body that holds at most 2 values at once, and at most 4. */
#if defined(__aarch64__)
#define ZC_LANES_2 64
#else
#define ZC_LANES_2 128
#endif
#define ZC_LANES_4 64
typedef uint32_t zc_vu_2 __attribute__((vector_size(4 * ZC_LANES_2)));
typedef int32_t zc_vi_2 __attribute__((vector_size(4 * ZC_LANES_2)));
typedef uint32_t zc_vu_4 __attribute__((vector_size(4 * ZC_LANES_4)));
typedef int32_t zc_vi_4 __attribute__((vector_size(4 * ZC_LANES_4)));
typedef uint32_t zc_vu_32 __attribute__((vector_size(4 * 32)));
typedef int32_t zc_vi_32 __attribute__((vector_size(4 * 32)));
/* gcc's time grows with the square of a basic block's length, so a long body is
 * cut into several: an `asm goto` with nothing in it ends one at no run cost. */
#if defined(__clang__)
#define ZC_LANES_CUT(n)
#else
#define ZC_LANES_CUT(n) __asm__ __volatile__ goto("" : : : : zl_cut_##n); zl_cut_##n:;
#endif
#define ZC_LANES_U(x) ((zc_vu){0} + (uint32_t)(x))
#define ZC_LANES_I(x) ((zc_vi){0} + (int32_t)(x))
/* gcc takes the target from a pragma: an `optimize` attribute would undo a `target` one. */
#if defined(ZC_LANES_AVX2_ONLY) && defined(__clang__)
#define ZC_LANES_TARGET __attribute__((target("avx2")))
#else
#define ZC_LANES_TARGET
#endif
#endif"""


def function(signature: str, body: List[str], long_body: bool) -> str:
    """One grouped loop as a function of its own, built apart from the rest."""
    head = ["#ifdef ZC_LANES", "#if !defined(__clang__)", "#pragma GCC push_options"]
    if long_body:
        head.append('#pragma GCC optimize("O1")')
    head += ["#ifdef ZC_LANES_AVX2_ONLY", '#pragma GCC target("avx2")', "#endif", "#endif"]
    tail = ["}", "#if !defined(__clang__)", "#pragma GCC pop_options", "#endif", "#endif"]
    return "\n".join(head + [f"static ZC_LANES_TARGET {signature} {{"] + body + tail)


class _Unsupported(Exception):
    pass


def _row_step(tree: Any) -> str:
    """How an index moves from one row to the next: "none", "one" or "other"."""
    if tree[0] == "row":
        return "one"
    if tree[0] in ("lit", "val", "inner"):
        return "none"
    a, b = _row_step(tree[1]), _row_step(tree[2])
    if a == b == "none":
        return "none"
    if tree[0] == "+" and {a, b} == {"one", "none"}:
        return "one"
    return "other"


def _written_names(blk: Any, out: set) -> None:
    if blk is None:
        return
    if isinstance(blk, IfExpr):
        _written_names(blk.then_block, out)
        _written_names(blk.else_branch, out)
        return
    for st in blk.stmts:
        if isinstance(st, AssignStmt) and isinstance(st.target, IndexExpr):
            if isinstance(st.target.target, IdentExpr):
                out.add(st.target.target.name)
        elif isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr):
            _written_names(st.expr, out)
        elif isinstance(st, ForStmt):
            _written_names(st.body, out)
    if isinstance(blk.tail_expr, IfExpr):
        _written_names(blk.tail_expr, out)


def _live_values(lines: List[str]) -> int:
    """How many vector values the emitted group body holds at once, at most."""
    first: dict = {}
    last: dict = {}
    loops: List[int] = []
    spans: List[Tuple[int, int]] = []  # the lines of each inner loop
    for i, text in enumerate(lines):
        code = text.strip()
        if code.startswith("for (uint32_t zl_j"):
            loops.append(i)
        elif code == "}" and loops and text.index("}") <= lines[loops[-1]].index("f"):
            spans.append((loops.pop(), i))
        if code.startswith("(void)"):
            continue
        for name in re.findall(r"\bzl_[rv]\d+\b", code):
            first.setdefault(name, i)
            last[name] = i
    for start, end in spans:  # a value from before a loop lasts to its end
        for name in first:
            if first[name] < start <= last[name] <= end:
                last[name] = end
    held = [0] * (len(lines) + 1)
    for name in first:
        for i in range(first[name], last[name]):
            held[i] += 1
    return max(held)


class _Writer:
    def __init__(self, tc: Any, loop_var: str, cname: Callable[[str], str], plan: Any) -> None:
        self.tc = tc
        self.plan = plan
        self.inner: dict = {}  # inner loop number -> its C counter
        self.loop_var = loop_var
        self.cname = cname
        self.lines: List[str] = []
        self.locals: dict = {}
        self.n = 0
        self.uses_index = False

    def fresh(self, kind: str) -> str:
        self.n += 1
        return f"zl_{kind}{self.n}"

    def line(self, text: str) -> None:
        self.lines.append("        " + text)

    # A value is (C expression, kind): "u" and "i" are vectors of u32 and i32,
    # "b" is a vector of masks (all bits set or none) held as i32.
    def kind_of(self, ty: Any) -> str:
        if ty == U32_TY:
            return "u"
        if ty == I32_TY:
            return "i"
        if ty == BOOL_TY:
            return "b"
        raise _Unsupported(f"type {ty}")

    @staticmethod
    def as_kind(value: Tuple[str, str], kind: str) -> str:
        code, have = value
        if have == kind:
            return code
        return f"({'zc_vu' if kind == 'u' else 'zc_vi'})({code})"

    def slot(self, e: IndexExpr) -> str:
        """Address of the first row of the group in the indexed slice."""
        off = 0
        if isinstance(e.index, BinExpr):
            off = int(e.index.right.value) * (1 if e.index.op in ("+", "+%") else -1)
        return f"(uint8_t *){self.cname(e.target.name)}.data + 4u * (size_t)(zc_lo + INT64_C({off}))"

    def index_c(self, tree: Any, row: str) -> str:
        if tree[0] == "lit":
            return f"{tree[1]}u"
        if tree[0] == "val":
            return f"(uint32_t){self.cname(tree[1])}"
        if tree[0] == "inner":
            return self.inner[tree[1]]
        if tree[0] == "row":
            return row
        return f"({self.index_c(tree[1], row)} {tree[0]} {self.index_c(tree[2], row)})"

    def element(self, e: IndexExpr, index: str) -> str:
        return f"(uint8_t *){self.cname(e.target.name)}.data + 4u * (size_t){index}"

    def general_load(self, e: IndexExpr, tree: Any, kind: str) -> Tuple[str, str]:
        tmp = self.fresh("r")
        vec = "zc_vu" if kind == "u" else "zc_vi"
        word = "uint32_t" if kind == "u" else "int32_t"
        step = _row_step(tree)
        if step == "none":  # every row reads the same element
            one = self.fresh("s")
            self.line(f"{word} {one};")
            self.line(f"memcpy(&{one}, {self.element(e, self.index_c(tree, ''))}, 4u);")
            self.line(f"{vec} {tmp} = {'ZC_LANES_U' if kind == 'u' else 'ZC_LANES_I'}({one});")
        elif step == "one":  # neighbouring rows read neighbouring elements
            self.line(f"{vec} {tmp};")
            self.line(f"memcpy(&{tmp}, {self.element(e, self.index_c(tree, '(uint32_t)zc_lo'))}, sizeof({tmp}));")
        else:
            at = self.index_c(tree, "((uint32_t)zc_lo + (uint32_t)zl_l)")
            self.line(f"{vec} {tmp};")
            self.line("for (int zl_l = 0; zl_l < ZC_LANES; ++zl_l) {")
            self.line(f"    {word} zl_one;")
            self.line(f"    memcpy(&zl_one, {self.element(e, at)}, 4u);")
            self.line(f"    {tmp}[zl_l] = zl_one;")
            self.line("}")
        return tmp, kind

    def load(self, e: IndexExpr) -> Tuple[str, str]:
        kind = self.kind_of(self.tc.expr_types[id(e.target)].elem)
        tree = self.plan.trees.get(id(e))
        if tree is not None:
            return self.general_load(e, tree, kind)
        tmp = self.fresh("r")
        self.line(f"{'zc_vu' if kind == 'u' else 'zc_vi'} {tmp};")
        self.line(f"memcpy(&{tmp}, {self.slot(e)}, sizeof({tmp}));")
        return tmp, kind

    def expr(self, e: Any) -> Tuple[str, str]:
        ty = self.tc.expr_types.get(id(e))
        if isinstance(e, LitExpr):
            kind = self.kind_of(ty)
            return (f"ZC_LANES_U({int(e.value)}u)", "u") if kind == "u" else (f"ZC_LANES_I({int(e.value)})", "i")
        if isinstance(e, IdentExpr):
            if e.name in self.locals:
                return self.locals[e.name]
            kind = self.kind_of(ty)
            if e.name == self.loop_var:
                self.uses_index = True
                return self.as_kind(("zl_index", "u"), kind), kind
            if kind == "u":
                return f"ZC_LANES_U({self.cname(e.name)})", "u"
            if kind == "i":
                return f"ZC_LANES_I({self.cname(e.name)})", "i"
            raise _Unsupported("captured bool")
        if isinstance(e, IndexExpr):
            return self.load(e)
        if isinstance(e, BinExpr):
            return self.binary(e, ty)
        if isinstance(e, UnaryExpr):
            value = self.expr(e.operand)
            if e.op == "~" or (e.op == "!" and value[1] == "b"):
                return f"(~({value[0]}))", value[1]
            raise _Unsupported(f"unary {e.op}")
        # What is left of the accepted expressions is the ternary.
        cond = self.expr(e.cond)
        if cond[1] != "b":
            raise _Unsupported("condition that is not a comparison")
        kind = self.kind_of(ty)
        a = self.as_kind(self.expr(e.then_expr), "i")
        b = self.as_kind(self.expr(e.else_expr), "i")
        code = f"(({cond[0]}) & ({a})) | (~({cond[0]}) & ({b}))"
        return self.as_kind((code, "i"), kind), kind

    def binary(self, e: BinExpr, ty: Any) -> Tuple[str, str]:
        op = e.op
        left = self.expr(e.left)
        if op in ("<<", ">>"):
            k = int(e.right.value)
            if op == "<<":
                return self.as_kind((f"(({self.as_kind(left, 'u')}) << {k})", "u"), left[1]), left[1]
            return f"(({left[0]}) >> {k})", left[1]
        right = self.expr(e.right)
        if op in ("==", "!=", "<", "<=", ">", ">="):
            rhs = self.as_kind(right, left[1])
            return f"(zc_vi)(({left[0]}) {op} ({rhs}))", "b"
        if op in ("&&", "and", "||", "or"):
            if left[1] != "b" or right[1] != "b":
                raise _Unsupported("logic on values that are not comparisons")
            return f"(({left[0]}) {'&' if op in ('&&', 'and') else '|'} ({right[0]}))", "b"
        kind = self.kind_of(ty)
        if op in ("&", "|", "^"):
            return f"(({self.as_kind(left, kind)}) {op} ({self.as_kind(right, kind)}))", kind
        # Arithmetic is done on unsigned lanes, which wrap.
        code = f"(({self.as_kind(left, 'u')}) {op[0]} ({self.as_kind(right, 'u')}))"
        return self.as_kind((code, "u"), kind), kind

    def hold(self, value: Tuple[str, str]) -> Tuple[str, str]:
        tmp = self.fresh("v")
        self.line(f"{'zc_vu' if value[1] == 'u' else 'zc_vi'} {tmp} = {value[0]};")
        self.line(f"(void){tmp};")  # a local the program never reads
        return tmp, value[1]

    def assign(self, st: AssignStmt, mask: Optional[str]) -> None:
        local = self.locals[st.target.name] if isinstance(st.target, IdentExpr) else None
        kind = local[1] if local else self.kind_of(self.tc.expr_types[id(st.target.target)].elem)
        value = self.as_kind(self.expr(st.value), kind)
        old = None
        if st.op is not None or mask is not None:
            old = local[0] if local else self.load(st.target)[0]
        if st.op is not None:
            if st.op in ("&", "|", "^"):
                value = f"({old} {st.op} ({value}))"
            else:
                arith = f"(({self.as_kind((old, kind), 'u')}) {st.op[0]} ({self.as_kind((value, kind), 'u')}))"
                value = self.as_kind((arith, "u"), kind)
        if mask is not None:
            chosen = f"(({mask}) & ({self.as_kind((value, kind), 'i')})) | (~({mask}) & ({self.as_kind((old, kind), 'i')}))"
            value = self.as_kind((chosen, "i"), kind)
        if local:
            self.line(f"{local[0]} = {value};")
            return
        tmp = self.hold((value, kind))[0]
        self.line(f"memcpy({self.slot(st.target)}, &{tmp}, sizeof({tmp}));")

    # Rows that do not take a branch still compute it: nothing in it can trap, and
    # only the stores look at the mask.
    def branch(self, e: IfExpr, mask: Optional[str]) -> None:
        cond = self.expr(e.cond)
        if cond[1] != "b":
            raise _Unsupported("condition that is not a comparison")
        held = self.hold(cond)[0]
        then_mask = self.hold((held if mask is None else f"({mask}) & {held}", "b"))[0]
        self.block(e.then_block, then_mask)
        if e.else_branch is None:
            return
        else_mask = self.hold((f"~{held}" if mask is None else f"({mask}) & ~{held}", "b"))[0]
        if isinstance(e.else_branch, IfExpr):
            self.branch(e.else_branch, else_mask)
        else:
            self.block(e.else_branch, else_mask)

    def for_loop(self, st: ForStmt, mask: Optional[str]) -> None:
        """An inner loop turns the same number of times for every row."""
        number = self.plan.loop_ids[id(st)]
        bounds = self.plan.loops[number]
        start, end = (
            f"{t[1]}u" if t[0] == "lit" else f"(uint32_t){self.cname(t[1])}" for t in (bounds.start, bounds.end)
        )
        counter = self.fresh("j")
        self.inner[number] = counter
        self.line(f"for (uint32_t {counter} = {start}; {counter} < {end}; ++{counter}) {{")
        outer = dict(self.locals)
        self.locals[st.var] = (f"ZC_LANES_U({counter})", "u")
        self.block(st.body, mask)
        self.locals = outer
        self.line("}")

    def block(self, blk: Block, mask: Optional[str]) -> None:
        outer = dict(self.locals)
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                self.locals[st.bind.name] = self.hold(self.expr(st.init))
            elif isinstance(st, AssignStmt):
                self.assign(st, mask)
            elif isinstance(st, ForStmt):
                self.for_loop(st, mask)
            else:
                self.branch(st.expr, mask)
        if isinstance(blk.tail_expr, IfExpr):
            self.branch(blk.tail_expr, mask)
        self.locals = outer


def lanes_prefix(
    stmt: Any, tc: Any, idx_ty: Any, captures: List[Tuple[str, Any]]
) -> Optional[Tuple[List[str], bool]]:
    """C lines that run whole groups of rows of `[zc_lo, zc_hi)` and move `zc_lo`
    past them (the body of a function of its own), and whether the loop body is
    long. `None` when the loop does not fit."""
    written: set = set()
    _written_names(stmt.body, written)
    bindings = dict(captures)
    arrays = [
        (name, vb.ty.elem, name in written, True, None, None)
        for name, vb in captures
        if isinstance(vb.ty, SliceTy)
    ]
    scalars = [(name, vb.ty) for name, vb in captures if not isinstance(vb.ty, SliceTy)]
    # A 64-bit index is fine while it only indexes: as a value it has no 32-bit group.
    plan, _why = plan_vulkan_loop(
        stmt, tc, SimpleNamespace(arrays=arrays, scalars=scalars), idx_ty, (U32_TY, I32_TY, I64_TY, U64_TY)
    )
    if plan is None:
        return None

    writer = _Writer(tc, stmt.var, lambda name: bindings[name].c_name, plan)
    try:
        writer.block(stmt.body, None)
    except _Unsupported:
        return None

    checks = []
    for name, (low, high, _w) in plan.arrays.items():
        c = bindings[name].c_name
        checks.append(f"{c}.data != NULL")
        if name not in plan.rowless:
            checks.append(f"zc_lo + INT64_C({low}) >= 0 && zc_hi + INT64_C({high}) <= (int64_t){c}.len")
        reach = reach_c(plan, name, "zc_hi - 1", writer.cname)
        if reach is not None:
            checks.append(f"zc_lo >= 0 && {reach} <= (uint64_t){c}.len")
    for name, (_low, _high, is_written) in plan.arrays.items():
        if not is_written:
            continue
        for other, (_l, _h, other_written) in plan.arrays.items():
            if other == name or (other_written and other < name):
                continue
            a, b = bindings[name].c_name, bindings[other].c_name
            checks.append(f"zc_rt_disjoint_ranges({a}.data, (size_t){a}.len * 4u, {b}.data, (size_t){b}.len * 4u)")

    long_body = len(writer.lines) > 2 * LONG_BODY
    cuts = 0

    def body() -> List[str]:
        nonlocal cuts
        out, held = [], 0
        for text in writer.lines:
            out.append("    " + text)
            if long_body and text.lstrip().startswith("(void)"):
                held += 1
                if held % CUT_EVERY == 0:
                    cuts += 1
                    out.append(f"            ZC_LANES_CUT({cuts})")
        return out

    def groups(width: str, suffix: str) -> List[str]:
        out = [
            "#undef ZC_LANES", f"#define ZC_LANES {width}",
            f"#define zc_vu zc_vu_{suffix}", f"#define zc_vi zc_vi_{suffix}", "        {",
        ]
        if writer.uses_index:
            out.append("        zc_vu zl_iota = {0};")
            out.append("        for (int zl_l = 0; zl_l < ZC_LANES; ++zl_l) zl_iota[zl_l] = (uint32_t)zl_l;")
        out.append("        for (; zc_hi - zc_lo >= ZC_LANES; zc_lo += ZC_LANES) {")
        if writer.uses_index:
            out.append("            zc_vu zl_index = ZC_LANES_U(zc_lo) + zl_iota;")
        out += body()
        return out + ["        }", "        }", "#undef zc_vu", "#undef zc_vi"]

    live = _live_values(writer.lines)
    lines = [f"    if (zc_hi - zc_lo >= 32 && {' && '.join(checks)}) {{"]
    if live <= 4:
        width = "2" if live <= 2 else "4"
        lines += groups(f"ZC_LANES_{width}", width)
    lines += groups("32", "32")
    lines += ["    }", "    return zc_lo;"]
    return lines, long_body
