#!/usr/bin/env python3
"""Blind spots that are computed, not sampled. Two engines on the same evaluator.

* ``BDD``: every bit of every value is a decision diagram over the input bits.
  Equality is decided exactly, branches, comparisons and carries included, and the
  number of inputs on which two functions differ is counted.
* ``Ring``: one random evaluation of a wrapping polynomial in the Galois ring
  ``Z/2**64[t]/(t**64+t**4+t**3+t+1)``. Two different polynomials of degree ``d``
  agree there with probability at most ``d / 2**64``.
"""
from __future__ import annotations

import random
import sys
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import finite_proof as fp  # noqa: E402

Reject = fp.Reject


# ---------------------------------------------------------------------------
# Decision diagrams
# ---------------------------------------------------------------------------


class Manager:
    """Reduced ordered BDD. Node 0 is false, node 1 is true."""

    def __init__(self, limit=600_000):
        self.var, self.lo, self.hi = [1 << 30, 1 << 30], [0, 1], [0, 1]
        self.unique, self.cache, self.limit = {}, {}, limit

    def node(self, v, lo, hi):
        if lo == hi:
            return lo
        key = (v, lo, hi)
        n = self.unique.get(key)
        if n is None:
            n = len(self.var)
            if n > self.limit:
                raise Reject("decision diagram too large")
            self.var.append(v)
            self.lo.append(lo)
            self.hi.append(hi)
            self.unique[key] = n
        return n

    def ite(self, f, g, h):
        if f == 1:
            return g
        if f == 0:
            return h
        if g == h:
            return g
        if g == 1 and h == 0:
            return f
        key = (f, g, h)
        r = self.cache.get(key)
        if r is None:
            var, lo, hi = self.var, self.lo, self.hi
            v = min(var[f], var[g], var[h])
            r = self.node(v,
                          self.ite(lo[f] if var[f] == v else f, lo[g] if var[g] == v else g,
                                   lo[h] if var[h] == v else h),
                          self.ite(hi[f] if var[f] == v else f, hi[g] if var[g] == v else g,
                                   hi[h] if var[h] == v else h))
            self.cache[key] = r
        return r

    def AND(self, a, b):
        return self.ite(a, b, 0)

    def OR(self, a, b):
        return self.ite(a, 1, b)

    def NOT(self, a):
        return self.ite(a, 0, 1)

    def XOR(self, a, b):
        return self.ite(a, self.NOT(b), b)

    def count(self, f, nvars):
        """Number of assignments of ``nvars`` variables that satisfy ``f``."""
        memo = {0: 0, 1: 1}

        def level(n):
            return nvars if n < 2 else self.var[n]

        def go(n):
            if n not in memo:
                lo, hi, v = self.lo[n], self.hi[n], self.var[n]
                memo[n] = go(lo) * 2 ** (level(lo) - v - 1) + go(hi) * 2 ** (level(hi) - v - 1)
            return memo[n]

        return go(f) * 2 ** level(f)

    def smallest(self, f):
        """An assignment satisfying ``f`` with variables left at 0 when possible."""
        bits = {}
        while f > 1:
            if self.lo[f]:
                f = self.lo[f]
            else:
                bits[self.var[f]] = 1
                f = self.hi[f]
        return bits


class Word:
    __slots__ = ("b", "signed")

    def __init__(self, bits, signed):
        self.b, self.signed = list(bits), signed

    @property
    def w(self):
        return len(self.b)

    def const(self):
        if any(f > 1 for f in self.b):
            return None
        return fp._signed(sum(f << i for i, f in enumerate(self.b)), self.w, self.signed)


class BDD:
    name = "bdd"

    def __init__(self):
        self.m = Manager()
        self.path = 1   # condition under which the current code runs
        self.trap = 0   # inputs on which the function stops

    def lit(self, v, w, signed):
        return Word([(v >> i) & 1 for i in range(w)], signed)

    def cast(self, a, w, signed):
        ext = a.b[-1] if a.signed else 0
        return Word((a.b + [ext] * w)[:w], signed)

    def add(self, a, b, carry=0):
        m, out = self.m, []
        for x, y in zip(a, b):
            t = m.XOR(x, y)
            out.append(m.XOR(t, carry))
            carry = m.OR(m.AND(x, y), m.AND(t, carry))
        return out, carry

    def traps_if(self, cond):
        self.trap = self.m.OR(self.trap, self.m.AND(self.path, cond))

    def binop(self, op, a, b, w, signed):
        m = self.m
        if op in ("<<", ">>"):
            n = b.const()
            if op == "<<" and signed:
                raise Reject("left shift of a signed integer")
            fill = a.b[-1] if (op == ">>" and a.signed) else 0
            if n is not None:
                if not 0 <= n < w:
                    raise Reject("shift out of range")
                return Word([0] * n + a.b[: w - n] if op == "<<" else a.b[n:] + [fill] * n, signed)
            cur = a.b
            for k, bit in enumerate(b.b):
                s = 1 << k
                if s >= w:
                    self.traps_if(bit)
                    continue
                moved = [0] * s + cur[: w - s] if op == "<<" else cur[s:] + [fill] * s
                cur = [m.ite(bit, x, y) for x, y in zip(moved, cur)]
            return Word(cur, signed)
        a, b = self.cast(a, w, signed), self.cast(b, w, signed)
        x, y = a.b, b.b
        if op in ("^", "&", "|"):
            f = {"^": m.XOR, "&": m.AND, "|": m.OR}[op]
            return Word([f(p, q) for p, q in zip(x, y)], signed)
        plain = op.rstrip("%")
        checked = signed and not op.endswith("%")
        if plain in ("+", "-"):
            sub = plain == "-"
            yy = [m.NOT(q) for q in y] if sub else y
            out, _ = self.add(x, yy, 1 if sub else 0)
            if checked:  # overflow: operands agree in sign and the result does not
                same = m.NOT(m.XOR(x[-1], yy[-1]))
                self.traps_if(m.AND(same, m.XOR(out[-1], x[-1])))
            return Word(out, signed)
        if plain == "*":
            if a.const() is not None:
                x, y = y, x
            width = 2 * w if checked else w
            if checked:
                x = self.cast(Word(x, True), width, True).b
                y = self.cast(Word(y, True), width, True).b
            acc = [0] * width
            for k, bit in enumerate(y):
                if bit == 0:
                    continue
                part = [0] * k + [m.AND(bit, p) for p in x[: width - k]]
                acc, _ = self.add(acc, part)
            if checked:
                top = 0
                for p in acc[w:]:
                    top = m.OR(top, m.XOR(p, acc[w - 1]))
                self.traps_if(top)
            return Word(acc[:w], signed)
        if plain in ("/", "%") and not signed:
            d = b.const()
            if d is not None and d > 0 and d & (d - 1) == 0:
                k = d.bit_length() - 1
                return Word(x[k:] + [0] * k if op == "/" else x[:k] + [0] * (w - k), signed)
            raise Reject("division by a value that is not a power of two")
        raise Reject(f"operator `{op}`")

    def unop(self, op, a):
        m = self.m
        if op in ("~", "!", "not"):
            return Word([m.NOT(f) for f in a.b], a.signed)
        if op == "-":
            return self.binop("-", self.lit(0, a.w, a.signed), a, a.w, a.signed)
        raise Reject(f"unary `{op}`")

    def less(self, x, y, signed):
        m = self.m
        if signed:  # flip the sign bits, then compare as unsigned
            x, y = x[:-1] + [m.NOT(x[-1])], y[:-1] + [m.NOT(y[-1])]
        lt = 0
        for p, q in zip(x, y):
            lt = m.ite(m.XOR(p, q), q, lt)
        return lt

    def compare(self, op, a, b):
        m = self.m
        # exact mathematical comparison, mixed signedness included
        w = max(a.w, b.w) + (1 if a.signed != b.signed else 0)
        signed = a.signed or b.signed
        x, y = self.cast(a, w, signed).b, self.cast(b, w, signed).b
        if op in ("==", "!="):
            ne = 0
            for p, q in zip(x, y):
                ne = m.OR(ne, m.XOR(p, q))
            r = m.NOT(ne) if op == "==" else ne
        elif op == "<":
            r = self.less(x, y, signed)
        elif op == ">":
            r = self.less(y, x, signed)
        elif op == "<=":
            r = m.NOT(self.less(y, x, signed))
        else:
            r = m.NOT(self.less(x, y, signed))
        return Word([r], False)

    def select(self, c, t, e):
        return Word([self.m.ite(c.b[0], x, y) for x, y in zip(t.b, e.b)], t.signed)

    def table(self, elems, idx):
        if any(not isinstance(e, Word) or e.const() is None for e in elems):
            raise Reject("data index into a non-constant array")
        if idx.w > 20 and any(idx.b[20:]):
            hi = 0
            for bit in idx.b[20:]:
                hi = self.m.OR(hi, bit)
            self.traps_if(hi)
        w, signed = elems[0].w, elems[0].signed
        bits = idx.b[:20]

        def pick(k, base):
            if k < 0:
                if base >= len(elems):
                    return None
                return elems[base].b
            low = pick(k - 1, base)
            if bits[k] == 0:
                return low
            high = pick(k - 1, base | (1 << k))
            if high is None:
                return low
            return high if low is None else [self.m.ite(bits[k], h, lo) for h, lo in zip(high, low)]

        if (idx.signed and idx.b[-1] != 0) or len(elems) < 1 << sum(1 for b in bits if b):
            self.traps_if(self.compare(">=", idx, self.lit(len(elems), 32, False)).b[0])
        return Word(pick(len(bits) - 1, 0), signed)


class Guarded(fp.Evaluator):
    """The evaluator, remembering under which condition each branch runs."""

    def if_expr(self, e, env):
        if e.cond_inits:
            raise Reject("declaring condition")
        c = self.expr(e.cond, env)
        if c.const() is not None:
            if c.const():
                return self.block(e.then_block, env)
            return self.expr(e.else_branch, env) if e.else_branch is not None else None
        d, outer = self.dom, self.dom.path
        before = fp.copy.deepcopy(env)
        try:
            d.path = d.m.AND(outer, c.b[0])
            tv = self.block(e.then_block, env)
            then_env = fp.copy.deepcopy(env)
            fp._restore(env, before)
            d.path = d.m.AND(outer, d.m.NOT(c.b[0]))
            ev = self.expr(e.else_branch, env) if e.else_branch is not None else None
        except (fp._Return, fp._Break, fp._Continue):
            raise Reject("early exit inside a branch on data") from None
        finally:
            d.path = outer
        for i, scope in enumerate(env):
            for k in scope:
                scope[k] = self.merge(c, then_env[i][k], scope[k])
        if tv is None or ev is None:
            return None
        return self.merge(c, tv, ev)


class Diagrams:
    """Several functions of one module over the same input variables."""

    def __init__(self, mod, name):
        self.mod, self.dom = mod, BDD()
        info = mod.tc.fns[name]
        self.shapes = [fp._type_shape(mod, p.ty, "parameter") for p in info.params]
        self.leaves = [x for i, sh in enumerate(self.shapes) for x in fp._leaves(sh, (i,))]
        self.nbits = sum(w for _, w, _ in self.leaves)
        if not self.leaves or self.nbits > 640:
            raise Reject("too many input bits for a diagram")
        order = sorted(((bit, i) for i, (_, w, _) in enumerate(self.leaves) for bit in range(w)))
        self.index = {(i, bit): v for v, (bit, i) in enumerate(order)}  # interleaved, low bits first
        self.words = {path: Word([self.dom.m.node(self.index[(i, j)], 0, 1) for j in range(w)], signed)
                      for i, (path, w, signed) in enumerate(self.leaves)}

    def run(self, name):
        """``(output bits, trap condition)``."""
        fn, info = self.mod.fns[name], self.mod.tc.fns[name]
        args = [fp._build(sh, (i,), lambda path, w, s: self.words[path]) for i, sh in enumerate(self.shapes)]
        self.dom.trap, self.dom.path = 0, 1
        result = Guarded(self.mod, self.dom).run(fn, args)
        ret = fp._type_shape(self.mod, info.return_type, "return")
        out = []
        for path, w, signed in fp._leaves(ret, ()) if ret[0] != "unit" else ():
            out += self.dom.cast(fp._get(result, path), w, signed).b
        if not out:
            raise Reject("no result")
        return out, self.dom.trap

    def difference(self, f, g):
        """Inputs on which ``f`` and ``g`` are not interchangeable: other value or only one stops."""
        m = self.dom.m
        (a, ta), (b, tb) = f, g
        d = 0
        for x, y in zip(a, b):
            d = m.OR(d, m.XOR(x, y))
        return m.OR(m.XOR(ta, tb), m.AND(d, m.NOT(m.OR(ta, tb))))

    def values(self, f):
        bits = self.dom.m.smallest(f)
        return [fp._signed(sum(bits.get(self.index[(i, j)], 0) << j for j in range(w)), w, signed)
                for i, (_, w, signed) in enumerate(self.leaves)]


def bdd_compare(mod, impl, spec):
    """``(verdict, differing_inputs, total_inputs, witness)``."""
    try:
        d = Diagrams(mod, spec)
        diff = d.difference(d.run(impl), d.run(spec))
    except Reject as r:
        return ("unknown", str(r))
    except RecursionError:
        return ("unknown", "too deeply nested")
    total = 2 ** d.nbits
    if diff == 0:
        return ("equal", 0, total, None)
    return ("differs", d.dom.m.count(diff, d.nbits), total, d.values(diff))


# ---------------------------------------------------------------------------
# One random point in a Galois ring
# ---------------------------------------------------------------------------

_MOD = 1 << 64


def _ring_mul(a, b):
    r = [0] * 127
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    for i in range(126, 63, -1):  # t^64 = -(t^4 + t^3 + t + 1)
        c = r[i]
        if c:
            for k in (4, 3, 1, 0):
                r[i - 64 + k] -= c
    return [x % _MOD for x in r[:64]]


class Elem:
    __slots__ = ("v", "k", "w", "signed", "deg", "c")

    def __init__(self, v, k, w, signed, deg, c=None):
        self.v, self.k, self.w, self.signed, self.deg, self.c = v, k, w, signed, deg, c
        if deg > 1 << 20:
            raise Reject("degree too high for a useful bound")

    def const(self):
        return self.c


class Ring:
    """Same rules as the polynomial class, but evaluated instead of expanded."""

    name = "ring"

    def lit(self, v, w, signed):
        v = fp._signed(v, w, signed)
        return Elem([v % _MOD] + [0] * 63, None, w, signed, 0, v)

    def cast(self, a, w, signed):
        if a.c is not None:
            return self.lit(a.c, w, signed)
        src = (-(1 << (a.w - 1)), (1 << (a.w - 1)) - 1) if a.signed else (0, (1 << a.w) - 1)
        dst = (-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed else (0, (1 << w) - 1)
        if dst[0] <= src[0] and src[1] <= dst[1]:
            if a.k is not None and w > a.k:
                raise Reject("widening a wrapped value")
            return Elem(a.v, a.k, w, signed, a.deg)
        return Elem(a.v, fp._kmin(a.k, w), w, signed, a.deg)

    def binop(self, op, a, b, w, signed):
        if op == "<<":
            if b.c is None or not 0 <= b.c < w or signed:
                raise Reject("shift that is not an unsigned constant shift")
            a = self.cast(a, w, signed)
            return Elem([(x << b.c) % _MOD for x in a.v], fp._kmin(w, a.k), w, signed, a.deg)
        a, b = self.cast(a, w, signed), self.cast(b, w, signed)
        if a.c is not None and b.c is not None:
            return self.lit(fp._const_arith(op, a.c, b.c, w, signed), w, signed)
        plain = op.rstrip("%")
        if plain not in ("+", "-", "*"):
            raise Reject(f"non-polynomial operator `{op}`")
        k = fp._kmin(w, a.k, b.k) if op.endswith("%") or not signed else fp._kmin(a.k, b.k)
        if plain == "*":
            return Elem(_ring_mul(a.v, b.v), k, w, signed, a.deg + b.deg)
        sign = 1 if plain == "+" else -1
        return Elem([(x + sign * y) % _MOD for x, y in zip(a.v, b.v)], k, w, signed, max(a.deg, b.deg))

    def unop(self, op, a):
        if op == "-":
            return self.binop("-", self.lit(0, a.w, a.signed), a, a.w, a.signed)
        raise Reject(f"unary `{op}` on data")

    def compare(self, op, a, b):
        if a.c is None or b.c is None:
            raise Reject("comparison on data")
        return self.lit(int(fp._cmp(op, a.c, b.c)), 1, False)

    def select(self, cond, t, e):
        return t if cond.c else e

    def table(self, elems, idx):
        raise Reject("data index")


def ring_compare(mod, impl, spec, seed=None):
    """``("equal", degree, error_bound)``, ``("differs",)`` or ``("unknown", why)``."""
    rng = random.Random(seed) if seed is not None else random.SystemRandom()
    info = mod.tc.fns[spec]
    try:
        shapes = [fp._type_shape(mod, p.ty, "parameter") for p in info.params]
        leaves = [x for i, sh in enumerate(shapes) for x in fp._leaves(sh, (i,))]
        point = {path: [rng.getrandbits(64) for _ in range(64)] for path, _, _ in leaves}

        def run(name):
            args = [fp._build(sh, (i,), lambda p, w, s: Elem(point[p], None, w, s, 1))
                    for i, sh in enumerate(shapes)]
            dom = Ring()
            result = fp.Evaluator(mod, dom).run(mod.fns[name], args)
            ret = fp._type_shape(mod, mod.tc.fns[name].return_type, "return")
            return [dom.cast(fp._get(result, path), w, s) for path, w, s in fp._leaves(ret, ())]

        a, b = run(impl), run(spec)
    except Reject as r:
        return ("unknown", str(r))
    degree = max([x.deg for x in a + b] + [1])
    for x, y in zip(a, b):
        if any((p - q) % (1 << x.w) for p, q in zip(x.v, y.v)):
            return ("differs",)
    return ("equal", degree, degree / 2**64)
