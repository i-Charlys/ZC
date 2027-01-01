#!/usr/bin/env python3
"""Prove that two ZC functions agree by running a finite number of inputs.

Two classes, both established from the typed AST (never assumed):

* ``affine``: every output bit is an XOR of input bits plus a constant.
  ``n`` input bits need ``n + 1`` points (zero and each single bit).
* ``poly``: every output is an integer polynomial of the inputs, exact where the
  source traps on overflow, modulo ``2**w`` where it wraps. Total degree ``d`` in
  ``n`` variables needs the points ``{x in N**n : sum(x) <= d}``. These points are
  consecutive, which is what makes the argument hold modulo ``2**w``: by Newton's
  formula ``f(x) = sum_a D^a f(0) * C(x, a)`` with integer ``C(x, a)``.

Anything the evaluator does not model exactly is rejected with a reason.
"""
from __future__ import annotations

import copy
import itertools
import json
import pathlib
import sys
from math import comb

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from zclang import driver  # noqa: E402
from zclang import ast as A  # noqa: E402
from zclang.typesys import FixedArrayTy, PrimTy, StructTy, int_type_info  # noqa: E402

MAX_STEPS = 400_000
MAX_INPUT_BITS = 2048
MAX_TERMS = 4000
MAX_DEGREE = 8
MAX_POINTS = 20_000


class Reject(Exception):
    """The function is not provably in the class."""


class _Return(Exception):
    def __init__(self, value):
        self.value = value


class _Break(Exception):
    pass


class _Continue(Exception):
    pass


# ---------------------------------------------------------------------------
# Frontend
# ---------------------------------------------------------------------------


class Module:
    def __init__(self, path: str):
        driver._load_compiler_imports()
        self.path = str(path)
        src = pathlib.Path(path).read_text(encoding="utf-8")
        prog = driver.parse_source(src, filename=self.path)
        target = driver.resolve_target_info(target_os="linux", target_arch="x86_64", target_endian="auto")
        prog, _ = driver.expand_imports_cimports_and_comptime(
            prog, filename=self.path, include_dirs=(), stdlib_dir=driver._repo_stdlib_dir(),
            csrc_dir=driver._repo_csrc_dir(), target=target, cimport_preprocess=False,
            cimport_cc=None, cimport_defines=())
        self.prog = driver.monomorphize_program(prog)
        self.tc = driver.check_program(self.prog)
        self.fns, self.consts = {}, {}
        for item in self.prog.items:
            if isinstance(item, A.FnDef):
                self.fns[item.name] = item
            elif isinstance(item, A.ConstDef):
                self.consts[item.name] = item


# ---------------------------------------------------------------------------
# Domains
# ---------------------------------------------------------------------------


def _signed(v: int, w: int, signed: bool) -> int:
    v &= (1 << w) - 1
    return v - (1 << w) if signed and v >> (w - 1) else v


class Bits:
    """An integer of width ``w`` whose bits are affine forms over the input bits.

    A form is an int: bit 0 is the constant term, bit ``i+1`` input bit ``i``.
    """

    __slots__ = ("b", "signed")

    def __init__(self, bits, signed):
        self.b, self.signed = list(bits), signed

    @property
    def w(self):
        return len(self.b)

    def const(self):
        if any(f > 1 for f in self.b):
            return None
        return _signed(sum(f << i for i, f in enumerate(self.b)), self.w, self.signed)


class GF2:
    name = "affine"

    def lit(self, v, w, signed):
        return Bits([(v >> i) & 1 for i in range(w)], signed)

    def cast(self, a, w, signed):
        ext = a.b[-1] if a.signed else 0
        return Bits((a.b + [ext] * w)[:w], signed)

    def binop(self, op, a, b, w, signed):
        ca, cb = a.const(), b.const()
        if op in ("<<", ">>"):
            if cb is None or not 0 <= cb < w:
                raise Reject("shift by a data-dependent or out-of-range amount")
            if op == "<<":
                if signed:
                    raise Reject("left shift of a signed integer")
                return Bits([0] * cb + a.b[: w - cb], signed)
            fill = a.b[-1] if a.signed else 0
            return Bits(a.b[cb:] + [fill] * cb, signed)
        a, b = self.cast(a, w, signed), self.cast(b, w, signed)
        ca, cb = a.const(), b.const()
        pairs = list(zip(a.b, b.b))
        if op == "^":
            return Bits([x ^ y for x, y in pairs], signed)
        if op in ("&", "|"):
            out = []
            for x, y in pairs:
                if x > 1 and y > 1 and x != y:
                    raise Reject(f"`{op}` of two data-dependent bits")
                if x == y:
                    out.append(x)
                elif x <= 1:
                    out.append((y if x else 0) if op == "&" else (1 if x else y))
                else:
                    out.append((x if y else 0) if op == "&" else (1 if y else x))
            return Bits(out, signed)
        if ca is not None and cb is not None:
            return self.lit(_const_arith(op, ca, cb, w, signed), w, signed)
        plain = op.rstrip("%")
        wrapping = op.endswith("%") or not signed
        if plain == "+":
            if all(x == 0 or y == 0 for x, y in pairs):  # no carry is possible
                return Bits([x ^ y for x, y in pairs], signed)
            raise Reject("addition with carries")
        if plain == "-":
            if cb == 0:
                return a
            if ca == 0 and wrapping and all(f == 0 for f in b.b[1:]):
                return Bits([b.b[0]] * w, signed)  # 0 - bit: all-zeros or all-ones mask
            raise Reject("subtraction with borrows")
        if plain == "*":
            if ca is not None:
                a, b, ca, cb = b, a, cb, ca
            if cb is not None:
                if cb == 0:
                    return self.lit(0, w, signed)
                if cb == 1:
                    return a
                if wrapping and all(f == 0 for f in a.b[1:]):
                    return Bits([a.b[0] if (cb >> i) & 1 else 0 for i in range(w)], signed)
                if wrapping and cb > 0 and cb & (cb - 1) == 0:
                    k = cb.bit_length() - 1
                    return Bits([0] * k + a.b[: w - k], signed)
            raise Reject("multiplication that is not a shift or a bit mask")
        if plain in ("/", "%") and not signed and cb is not None and cb > 0 and cb & (cb - 1) == 0:
            k = cb.bit_length() - 1
            if op == "/":
                return Bits(a.b[k:] + [0] * k, signed)
            return Bits(a.b[:k] + [0] * (w - k), signed)
        raise Reject(f"non-affine operator `{op}`")

    def unop(self, op, a):
        if op == "~":
            return Bits([f ^ 1 for f in a.b], a.signed)
        if op in ("!", "not"):
            return Bits([a.b[0] ^ 1], a.signed) if a.w == 1 else Bits([f ^ 1 for f in a.b], a.signed)
        c = a.const()
        if op == "-" and c is not None:
            return self.lit(-c, a.w, a.signed)
        raise Reject(f"unary `{op}` on data")

    def compare(self, op, a, b):
        ca, cb = a.const(), b.const()
        if ca is not None and cb is not None:
            return self.lit(int(_cmp(op, ca, cb)), 1, False)
        w = max(a.w, b.w)
        x, y = self.cast(a, w, a.signed), self.cast(b, w, b.signed)
        if op in ("==", "!="):
            diff = [p ^ q for p, q in zip(x.b, y.b)]
            if 1 in diff:
                ne = 1
            else:
                forms = {f for f in diff if f}
                if len(forms) > 1:
                    raise Reject("comparison that depends on several data bits")
                ne = forms.pop() if forms else 0
            return Bits([ne ^ (op == "==")], False)
        if cb == 0 and a.signed and op in ("<", ">="):
            return Bits([x.b[-1] ^ (op == ">=")], False)
        if not a.signed and not b.signed and cb == 1 << (w - 1) and op in ("<", ">="):
            return Bits([x.b[-1] ^ (op == "<")], False)
        raise Reject(f"ordered comparison `{op}` on data")

    def select(self, cond, t, e):
        """``cond ? t : e`` for a one-bit affine ``cond``."""
        c = cond.b[0]
        if c <= 1:
            return t if c else e
        out = []
        for x, y in zip(t.b, e.b):
            d = x ^ y
            if d > 1:
                raise Reject("branch on data whose two sides do not differ by a constant")
            out.append(y ^ (c if d else 0))
        return Bits(out, t.signed)

    def table(self, elems, idx):
        """``elems[idx]`` for a constant table, if the table is affine on the reachable indices."""
        base = sum(1 << i for i, f in enumerate(idx.b) if f == 1)
        free = [i for i, f in enumerate(idx.b) if f > 1]
        if len(free) > 16:
            raise Reject("index with too many data bits")
        if idx.signed and idx.w - 1 in free:
            raise Reject("signed data index")
        if base + sum(1 << i for i in free) >= len(elems):
            raise Reject("data index not bounded by its bits")
        vals = []
        for e in elems:
            if not isinstance(e, Bits) or e.const() is None:
                raise Reject("data index into a non-constant array")
            vals.append(e.const() & ((1 << e.w) - 1))
        w, signed = elems[0].w, elems[0].signed
        deltas = [vals[base | (1 << i)] ^ vals[base] for i in free]
        for m in range(1 << len(free)):
            i, want = base, vals[base]
            for k, bit in enumerate(free):
                if m >> k & 1:
                    i |= 1 << bit
                    want ^= deltas[k]
            if vals[i] != want:
                raise Reject(f"lookup table is not affine (entry {i} is {vals[i]:#x}, affinity needs {want:#x})")
        out = []
        for j in range(w):
            f = vals[base] >> j & 1
            for k, bit in enumerate(free):
                if deltas[k] >> j & 1:
                    f ^= idx.b[bit]
            out.append(f)
        return Bits(out, signed)


class Poly:
    """A polynomial known exactly (``k is None``) or modulo ``2**k``."""

    __slots__ = ("t", "k", "w", "signed")

    def __init__(self, terms, k, w, signed):
        if k is not None:
            m = (1 << k) - 1
            terms = {mo: c & m for mo, c in terms.items()}
        self.t = {mo: c for mo, c in terms.items() if c}
        if len(self.t) > MAX_TERMS or self.degree() > MAX_DEGREE:
            raise Reject("polynomial too large or degree too high")
        self.k, self.w, self.signed = k, w, signed

    def degree(self):
        return max((sum(e for _, e in mo) for mo in self.t), default=0)

    def const(self):
        if any(mo for mo in self.t):
            return None
        c = self.t.get((), 0)
        return c if self.k is None else _signed(c, self.w, self.signed)


def _kmin(*ks):
    ks = [k for k in ks if k is not None]
    return min(ks) if ks else None


class PolyDom:
    name = "poly"

    def __init__(self):
        self.may_trap = False

    def lit(self, v, w, signed):
        return Poly({(): v}, None, w, signed)

    def cast(self, a, w, signed):
        c = a.const()
        if c is not None:
            return self.lit(_signed(c, w, signed), w, signed)
        src_lo = -(1 << (a.w - 1)) if a.signed else 0
        src_hi = (1 << (a.w - 1)) - 1 if a.signed else (1 << a.w) - 1
        lo = -(1 << (w - 1)) if signed else 0
        hi = (1 << (w - 1)) - 1 if signed else (1 << w) - 1
        if lo <= src_lo and src_hi <= hi:  # value preserved
            if a.k is not None and w > a.k:
                raise Reject("widening a wrapped value")
            return Poly(a.t, a.k, w, signed)
        return Poly(a.t, _kmin(a.k, w), w, signed)

    def binop(self, op, a, b, w, signed):
        ca, cb = a.const(), b.const()
        if op == "<<":
            if cb is None or not 0 <= cb < w or signed:
                raise Reject("shift that is not an unsigned constant shift")
            a = self.cast(a, w, signed)
            return Poly({mo: c << cb for mo, c in a.t.items()}, _kmin(w, a.k), w, signed)
        a, b = self.cast(a, w, signed), self.cast(b, w, signed)
        ca, cb = a.const(), b.const()
        if ca is not None and cb is not None:
            return self.lit(_const_arith(op, ca, cb, w, signed), w, signed)
        plain = op.rstrip("%")
        if plain not in ("+", "-", "*"):
            raise Reject(f"non-polynomial operator `{op}`")
        if op.endswith("%") or not signed:
            k = _kmin(w, a.k, b.k)
        else:
            k = _kmin(a.k, b.k)
            self.may_trap = True
        out = {}
        if plain == "*":
            for m1, c1 in a.t.items():
                for m2, c2 in b.t.items():
                    exp = dict(m1)
                    for v, e in m2:
                        exp[v] = exp.get(v, 0) + e
                    mo = tuple(sorted(exp.items()))
                    out[mo] = out.get(mo, 0) + c1 * c2
        else:
            out = dict(a.t)
            for mo, c in b.t.items():
                out[mo] = out.get(mo, 0) + (c if plain == "+" else -c)
        return Poly(out, k, w, signed)

    def unop(self, op, a):
        if op == "-":
            return self.binop("-", self.lit(0, a.w, a.signed), a, a.w, a.signed)
        c = a.const()
        if c is not None:
            return self.lit(_signed((c ^ 1) if a.w == 1 else ~c, a.w, a.signed), a.w, a.signed)
        raise Reject(f"unary `{op}` on data")

    def compare(self, op, a, b):
        ca, cb = a.const(), b.const()
        if ca is None or cb is None:
            raise Reject("comparison on data (piecewise function)")
        return self.lit(int(_cmp(op, ca, cb)), 1, False)

    def select(self, cond, t, e):
        return t if cond.const() else e

    def table(self, elems, idx):
        raise Reject("data index")


def _cmp(op, a, b):
    return {"==": a == b, "!=": a != b, "<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[op]


def _const_arith(op, a, b, w, signed):
    plain = op.rstrip("%")
    if plain in ("+", "-", "*"):
        r = a + b if plain == "+" else a - b if plain == "-" else a * b
    elif plain in ("/", "%") and b != 0:
        q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
        r = q if op == "/" else a - b * q
    elif op in ("&", "|", "^"):
        r = a & b if op == "&" else a | b if op == "|" else a ^ b
    elif op in ("<<", ">>") and 0 <= b < w:
        r = a << b if op == "<<" else a >> b
    else:
        raise Reject(f"constant `{op}` not modelled")
    if signed and not op.endswith("%") and plain in ("+", "-", "*", "/") and _signed(r, w, True) != r:
        raise Reject("constant arithmetic that traps")
    return _signed(r, w, signed)


# ---------------------------------------------------------------------------
# Symbolic evaluator
# ---------------------------------------------------------------------------


def _type_shape(mod, ty, what):
    info = int_type_info(ty)
    if info:
        return ("int", info[1], info[0])
    if isinstance(ty, PrimTy) and ty.name in ("usize", "isize"):
        return ("int", 64, ty.name == "isize")
    if isinstance(ty, PrimTy) and ty.name == "bool":
        return ("int", 1, False)
    if isinstance(ty, PrimTy) and ty.name in ("unit", "void"):
        return ("unit",)
    if isinstance(ty, FixedArrayTy):
        if ty.size > 4096:
            raise Reject("array too large")
        return ("array", ty.size, _type_shape(mod, ty.elem, what))
    if isinstance(ty, StructTy) and ty.name in mod.tc.structs:
        fields = mod.tc.structs[ty.name].fields
        items = fields.items() if isinstance(fields, dict) else [(f.name, f) for f in fields]
        return ("struct", tuple((n, _type_shape(mod, getattr(f, "ty", f), what)) for n, f in items))
    if hasattr(ty, "inner") or hasattr(ty, "elem"):
        inner = getattr(ty, "inner", getattr(ty, "elem", None))
        if type(ty).__name__ in ("RefTy", "RefMutTy"):
            return _type_shape(mod, inner, what)
    raise Reject(f"unsupported {what} type `{ty.pretty()}`")


def _leaves(shape, prefix):
    """Flatten a value shape into ``(path, width, signed)`` leaves."""
    if shape[0] == "int":
        yield prefix, shape[1], shape[2]
    elif shape[0] == "array":
        for i in range(shape[1]):
            yield from _leaves(shape[2], prefix + (i,))
    elif shape[0] == "struct":
        for name, sub in shape[1]:
            yield from _leaves(sub, prefix + (name,))


def _build(shape, prefix, make):
    if shape[0] == "int":
        return make(prefix, shape[1], shape[2])
    if shape[0] == "array":
        return [_build(shape[2], prefix + (i,), make) for i in range(shape[1])]
    return {name: _build(sub, prefix + (name,), make) for name, sub in shape[1]}


def _get(value, path):
    for p in path:
        value = value[p]
    return value


class Evaluator:
    def __init__(self, mod: Module, dom):
        self.mod, self.dom, self.steps, self.depth = mod, dom, 0, 0
        self.const_cache = {}

    def tick(self):
        self.steps += 1
        if self.steps > MAX_STEPS:
            raise Reject("too large to unroll")

    def shape_of(self, e):
        ty = self.mod.tc.expr_types.get(id(e))
        if ty is None:
            raise Reject("expression without a type")
        return _type_shape(self.mod, ty, "value")

    def int_shape(self, e):
        s = self.shape_of(e)
        if s[0] != "int":
            raise Reject("non-integer operand")
        return s[1], s[2]

    def const_value(self, name):
        if name in self.const_cache:
            return self.const_cache[name]
        info = self.mod.tc.consts.get(name)
        node = self.mod.consts.get(name)
        if info is None or node is None:
            raise Reject(f"unknown name `{name}`")
        shape = _type_shape(self.mod, info.ty, "constant")
        if shape[0] == "int" and info.const_int is not None:
            v = self.dom.lit(info.const_int, shape[1], shape[2])
        elif shape[0] == "array" and shape[2][0] == "int" and isinstance(node.init, A.ArrayLitExpr):
            elems = node.init.elems
            if len(elems) != shape[1] or not all(isinstance(x, A.LitExpr) for x in elems):
                raise Reject(f"constant table `{name}` is not a literal list")
            v = [self.dom.lit(int(x.value), shape[2][1], shape[2][2]) for x in elems]
        else:
            raise Reject(f"constant `{name}` is not an integer or integer table")
        self.const_cache[name] = v
        return v

    # -- expressions ---------------------------------------------------------

    def expr(self, e, env):
        self.tick()
        d = self.dom
        if isinstance(e, A.LitExpr):
            if e.kind not in ("int", "byte", "bool"):
                raise Reject(f"{e.kind} literal")
            w, s = self.int_shape(e)
            return d.lit(int(e.value), w, s)
        if isinstance(e, A.IdentExpr):
            for scope in reversed(env):
                if e.name in scope:
                    return scope[e.name]
            return self.const_value(e.name)
        if isinstance(e, A.BinExpr):
            if e.op in ("and", "&&", "or", "||"):
                a, b = self.expr(e.left, env), self.expr(e.right, env)
                is_and = e.op in ("and", "&&")
                if a.const() is not None:
                    return b if bool(a.const()) == is_and else a
                return d.binop("&" if is_and else "|", a, b, 1, False)
            a, b = self.expr(e.left, env), self.expr(e.right, env)
            if e.op in ("==", "!=", "<", "<=", ">", ">="):
                return d.compare(e.op, a, b)
            w, s = self.int_shape(e)
            return d.binop(e.op, a, b, w, s)
        if isinstance(e, A.UnaryExpr):
            if e.op == "&":
                return self.expr(e.operand, env)
            return d.unop(e.op, self.expr(e.operand, env))
        if isinstance(e, A.CastExpr):
            w, s = self.int_shape(e)
            return d.cast(self.expr(e.expr, env), w, s)
        if isinstance(e, A.IndexExpr):
            arr, idx = self.expr(e.target, env), self.expr(e.index, env)
            if not isinstance(arr, list):
                raise Reject("index into a slice or unknown-length value")
            c = idx.const()
            if c is None:
                return d.table(arr, idx)
            if not 0 <= c < len(arr):
                raise Reject("constant index out of bounds")
            return arr[c]
        if isinstance(e, A.FieldExpr):
            v = self.expr(e.target, env)
            if isinstance(v, dict) and e.field in v:
                return v[e.field]
            raise Reject(f"field `.{e.field}`")
        if isinstance(e, A.StructLitExpr):
            out = {}
            for f in e.fields:
                name, value = (f[0], f[1]) if isinstance(f, tuple) else (f.name, f.value)
                out[name] = copy.deepcopy(self.expr(value, env))
            return out
        if isinstance(e, A.ArrayLitExpr):
            return [self.expr(x, env) for x in e.elems]
        if isinstance(e, A.ArrayRepeatExpr):
            v = self.expr(e.value, env)
            shape = self.shape_of(e)
            return [copy.deepcopy(v) for _ in range(shape[1])]
        if isinstance(e, A.TernaryExpr):
            c = self.expr(e.cond, env)
            if c.const() is not None:
                return self.expr(e.then_expr if c.const() else e.else_expr, env)
            return d.select(c, self.expr(e.then_expr, env), self.expr(e.else_expr, env))
        if isinstance(e, A.IfExpr):
            return self.if_expr(e, env)
        if isinstance(e, A.Block):
            return self.block(e, env)
        if isinstance(e, A.CallExpr):
            return self.call(e, env)
        raise Reject(f"unsupported construct `{type(e).__name__}`")

    def call(self, e, env):
        d = self.dom
        name = getattr(e.callee, "name", None)
        if name in self.mod.fns:
            fn = self.mod.fns[name]
            args = [self.expr(a, env) for a in e.args]
            params = self.mod.tc.fns[name].params
            if len(args) != len(params):
                raise Reject(f"call to `{name}`")
            args = [a if p.by_ref or _is_ref(p.ty) else copy.deepcopy(a) for a, p in zip(args, params)]
            return self.run(fn, args)
        if name and name.startswith("wrap_") and len(e.args) == 1:
            w, s = self.int_shape(e)
            return d.cast(self.expr(e.args[0], env), w, s)
        if name == "select" and len(e.args) == 3:
            c, t, f = (self.expr(a, env) for a in e.args)
            return d.select(c, t, f)
        if len(e.args) == 1 and name and (name[:1] in "ui" and name[1:].isdigit()):
            w, s = self.int_shape(e)
            return d.cast(self.expr(e.args[0], env), w, s)
        raise Reject(f"call to `{name or 'method'}` (extern, builtin or method)")

    # -- statements ------------------------------------------------------------

    def if_expr(self, e, env):
        if e.cond_inits:
            raise Reject("declaring condition")
        c = self.expr(e.cond, env)
        if c.const() is not None:
            if c.const():
                return self.block(e.then_block, env)
            return self.expr(e.else_branch, env) if e.else_branch is not None else None
        before = copy.deepcopy(env)
        try:
            tv = self.block(e.then_block, env)
            then_env = copy.deepcopy(env)
            _restore(env, before)
            ev = self.expr(e.else_branch, env) if e.else_branch is not None else None
        except (_Return, _Break, _Continue):
            raise Reject("early exit inside a branch on data") from None
        for i, scope in enumerate(env):
            for k in scope:
                scope[k] = self.merge(c, then_env[i][k], scope[k])
        if tv is None or ev is None:
            return None
        return self.merge(c, tv, ev)

    def merge(self, c, t, f):
        if isinstance(t, list):
            return [self.merge(c, x, y) for x, y in zip(t, f)]
        if isinstance(t, dict):
            return {k: self.merge(c, t[k], f[k]) for k in t}
        return self.dom.select(c, t, f)

    def block(self, b, env):
        env.append({})
        try:
            for s in b.stmts:
                self.stmt(s, env)
            return self.expr(b.tail_expr, env) if b.tail_expr is not None else None
        finally:
            env.pop()

    def stmt(self, s, env):
        self.tick()
        if isinstance(s, A.LetStmt):
            if not isinstance(s.bind, A.IdentBind) or s.init is None:
                raise Reject("destructuring or uninitialised binding")
            v = self.expr(s.init, env)
            ty = self.mod.tc.bind_types.get(id(s.bind))
            if ty is not None and int_type_info(ty) and not isinstance(v, (list, dict)):
                signed, w = int_type_info(ty)
                v = self.dom.cast(v, w, signed)
            env[-1][s.bind.name] = copy.deepcopy(v)
        elif isinstance(s, A.AssignStmt):
            self.assign(s, env)
        elif isinstance(s, A.ExprStmt):
            self.expr(s.expr, env)
        elif isinstance(s, A.ForStmt):
            lo, hi = self.expr(s.start, env).const(), self.expr(s.end, env).const()
            if lo is None or hi is None:
                raise Reject("loop bound depends on data")
            w, sg = self.int_shape(s.start)
            if self.shape_of(s.end)[1] > w:
                w, sg = self.int_shape(s.end)
            for i in range(lo, hi + bool(s.inclusive)):
                self.tick()
                env.append({s.var: self.dom.lit(i, w, sg)})
                try:
                    self.block(s.body, env)
                except _Break:
                    break
                except _Continue:
                    continue
                finally:
                    env.pop()
        elif isinstance(s, A.WhileStmt):
            if s.cond_inits:
                raise Reject("declaring condition")
            while True:
                c = self.expr(s.cond, env).const()
                if c is None:
                    raise Reject("loop condition depends on data")
                if not c:
                    break
                try:
                    self.block(s.body, env)
                except _Break:
                    break
                except _Continue:
                    continue
        elif isinstance(s, A.ReturnStmt):
            raise _Return(None if s.value is None else self.expr(s.value, env))
        elif isinstance(s, A.BreakStmt):
            if getattr(s, "label", None):
                raise Reject("labelled exit")
            raise _Break()
        elif isinstance(s, A.ContinueStmt):
            if getattr(s, "label", None):
                raise Reject("labelled exit")
            raise _Continue()
        else:
            raise Reject(f"unsupported statement `{type(s).__name__}`")

    def assign(self, s, env):
        path, node = [], s.target
        while not isinstance(node, A.IdentExpr):
            if isinstance(node, A.IndexExpr):
                c = self.expr(node.index, env).const()
                if c is None:
                    raise Reject("store at a data-dependent index")
                path.append(c)
                node = node.target
            elif isinstance(node, A.FieldExpr):
                path.append(node.field)
                node = node.target
            else:
                raise Reject("unsupported assignment target")
        path.reverse()
        for scope in reversed(env):
            if node.name in scope:
                break
        else:
            raise Reject("assignment to a global")
        holder, key = scope, node.name
        for p in path:
            holder = holder[key]
            if isinstance(holder, list) and not 0 <= p < len(holder):
                raise Reject("constant index out of bounds")
            key = p
        v = self.expr(s.value, env)
        old = holder[key]
        if s.op:
            v = self.dom.binop(s.op.rstrip("=") or s.op, old, v, old.w, old.signed)
        elif not isinstance(old, (list, dict)):
            v = self.dom.cast(v, old.w, old.signed)
        holder[key] = copy.deepcopy(v)

    def run(self, fn, args):
        if fn.extern_abi or fn.generic_params:
            raise Reject("extern or generic function")
        if self.mod.tc.fns[fn.name].ast_node.requires:
            raise Reject("`requires` restricts the domain")
        self.depth += 1
        if self.depth > 24:
            raise Reject("recursion or call chain too deep")
        env = [{p.name: a for p, a in zip(fn.params, args)}]
        try:
            return self.block(fn.body, env)
        except _Return as r:
            return r.value
        finally:
            self.depth -= 1


def _restore(env, saved):
    for scope, old in zip(env, saved):
        for k in scope:
            scope[k] = copy.deepcopy(old[k])


def _is_ref(ty):
    return type(ty).__name__ in ("RefTy", "RefMutTy")


# ---------------------------------------------------------------------------
# Summaries, points, proofs
# ---------------------------------------------------------------------------


class Summary:
    """The function as a mathematical object over its flattened inputs."""

    def __init__(self, mod: Module, name: str, domain: str):
        fn = mod.fns.get(name)
        if fn is None:
            raise Reject(f"no function `{name}`")
        info = mod.tc.fns[name]
        self.domain = domain
        dom = GF2() if domain == "affine" else PolyDom()
        shapes = [_type_shape(mod, p.ty, "parameter") for p in info.params]
        self.in_leaves = [leaf for i, sh in enumerate(shapes) for leaf in _leaves(sh, (i,))]
        nbits = sum(w for _, w, _ in self.in_leaves)
        if not self.in_leaves or nbits > MAX_INPUT_BITS:
            raise Reject("no inputs or too many input bits")
        offset, var = {}, 0
        for path, w, _ in self.in_leaves:
            offset[path] = (var, sum(x[1] for x in self.in_leaves[:var]))
            var += 1

        def make(path, w, signed):
            index, bit = offset[path]
            if domain == "affine":
                return Bits([1 << (bit + j + 1) for j in range(w)], signed)
            return Poly({((index, 1),): 1}, None, w, signed)

        args = [_build(sh, (i,), make) for i, sh in enumerate(shapes)]
        result = Evaluator(mod, dom).run(fn, args)
        ret_shape = _type_shape(mod, info.return_type, "return")
        self.outputs = []  # (label, value)
        if ret_shape[0] != "unit":
            if result is None:
                raise Reject("missing result")
            for path, w, signed in _leaves(ret_shape, ()):
                self.outputs.append((("ret",) + path, dom.cast(_get(result, path), w, signed)))
        for i, (p, sh) in enumerate(zip(info.params, shapes)):
            if p.by_ref or _is_ref(p.ty):
                for path, w, signed in _leaves(sh, (i,)):
                    self.outputs.append((path, _get(args, path)))
        if not self.outputs:
            raise Reject("no observable output")
        self.may_trap = getattr(dom, "may_trap", False)
        self.n_bits = nbits
        self.degree = 1 if domain == "affine" else max(v.degree() for _, v in self.outputs)

    def evaluate(self, point):
        """Value of every output at ``point`` (one integer per input leaf)."""
        if self.domain == "affine":
            assign, bit = 1, 1
            for x, (_, w, _) in zip(point, self.in_leaves):
                assign |= (x & ((1 << w) - 1)) << bit
                bit += w
            return [sum((bin(f & assign).count("1") & 1) << j for j, f in enumerate(v.b)) for _, v in self.outputs]
        out = []
        for _, v in self.outputs:
            total = 0
            for mono, c in v.t.items():
                for var, exp in mono:
                    c *= point[var] ** exp
                total += c
            out.append(total & ((1 << v.w) - 1))
        return out


def summarize(mod, name):
    """Try the affine class, then the polynomial class. Returns ``(summary, reasons)``."""
    reasons = {}
    for domain in ("affine", "poly"):
        try:
            return Summary(mod, name, domain), reasons
        except Reject as r:
            reasons[domain] = str(r)
        except RecursionError:
            reasons[domain] = "too deeply nested"
    return None, reasons


def points_for(domain, leaves, degree):
    """The complete test set of the class."""
    n = len(leaves)
    if domain == "affine":
        pts = [[0] * n]
        for i, (_, w, signed) in enumerate(leaves):
            for j in range(w):
                p = [0] * n
                p[i] = _signed(1 << j, w, signed)
                pts.append(p)
        return pts
    if comb(n + degree, degree) > MAX_POINTS:
        raise Reject("too many points")
    for _, w, signed in leaves:
        if degree > (1 << (w - 1 if signed else w)) - 1:
            raise Reject("input type too small for the degree")
    pts = []
    for total in range(degree + 1):
        for combo in itertools.combinations_with_replacement(range(n), total):
            p = [0] * n
            for i in combo:
                p[i] += 1
            pts.append(p)
    return pts


def prove_equal(mod, impl, spec):
    """Decide ``impl == spec``. Returns a certificate dict."""
    a, ra = summarize(mod, impl)
    b, rb = summarize(mod, spec)
    if a is None or b is None:
        return {"verdict": "not_in_class", "impl": ra, "spec": rb}
    domain = "affine" if a.domain == b.domain == "affine" else "poly"
    try:
        if domain == "poly":
            a, b = Summary(mod, impl, "poly"), Summary(mod, spec, "poly")
        if [x[1:] for x in a.in_leaves] != [x[1:] for x in b.in_leaves] or \
                [(p, v.w) for p, v in a.outputs] != [(p, v.w) for p, v in b.outputs]:
            return {"verdict": "not_in_class", "impl": "signatures differ"}
        degree = max(a.degree, b.degree)
        pts = points_for(domain, a.in_leaves, degree)
    except Reject as r:
        return {"verdict": "not_in_class", "impl": str(r)}
    cert = {"impl": impl, "spec": spec, "class": domain, "inputs": len(a.in_leaves),
            "input_bits": a.n_bits, "degree": degree, "points": len(pts),
            "partial": bool(a.may_trap or b.may_trap)}
    for p in pts:
        if a.evaluate(p) != b.evaluate(p):
            cert.update(verdict="differs", counterexample=p, got=a.evaluate(p), want=b.evaluate(p))
            return cert
    cert["verdict"] = "proved_equal_where_no_trap" if cert["partial"] else "proved_equal"
    cert["expected"] = [b.evaluate(p) for p in pts]
    return cert


def check_certificate(mod, cert):
    """Re-derive the class and the point set from the source and replay them."""
    fresh = prove_equal(mod, cert["impl"], cert["spec"])
    keys = ("verdict", "class", "degree", "points", "expected", "inputs", "input_bits")
    return all(fresh.get(k) == cert.get(k) for k in keys)


def main(argv):
    if len(argv) < 2:
        print("usage: finite_proof.py FILE.zc IMPL SPEC | FILE.zc --classify")
        return 2
    mod = Module(argv[0])
    if argv[1] == "--classify":
        for name in mod.fns:
            s, why = summarize(mod, name)
            print(name, s.domain if s else why)
        return 0
    cert = prove_equal(mod, argv[1], argv[2])
    expected = cert.pop("expected", None)
    print(json.dumps(cert, indent=2))
    if expected is not None:
        cert["expected"] = expected
    return 0 if cert["verdict"].startswith("proved") else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
