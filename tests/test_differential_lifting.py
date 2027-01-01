#!/usr/bin/env python3
"""Recursions and loops the compiler rewrites must do what the source says.

APA turns some recursions and loops into closed forms, and `return x + f(..)` or
`x * f(..)` into an accumulator loop. Random functions of those shapes are compared with an iterative
reference at small arguments, at negative ones and on both sides of the first argument
that overflows: same value, or a trap where the source traps.

CI runs a fixed set of seeds. To hunt for more:

    python3 -B tests/test_differential_lifting.py --start 1000 --count 500
"""
from __future__ import annotations

import argparse
import pathlib
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from test_differential_codegen import EXTERN, ZC_BIN, Trap, check  # noqa: E402

SCAN = 3000  # how far the reference looks for the first argument that traps


class Num:
    """The arithmetic of one integer type, with the trapping or wrapping spelling."""

    def __init__(self, r: random.Random, ty: str) -> None:
        self.r, self.ty = r, ty
        self.signed = ty[0] == "i"
        width = int(ty[1:])
        self.lo, self.hi = (-(1 << (width - 1)), (1 << (width - 1)) - 1) if self.signed else (0, (1 << width) - 1)

    def lit(self, v: int) -> str:
        return str(v) if self.ty == "i64" else f"{v}{self.ty}"

    def const(self, negative: bool = True) -> int:
        k = self.r.random()
        v = self.r.randint(0, 5) if k < 0.6 else (
            self.r.randint(0, 1000) if k < 0.8 else self.r.choice([self.hi // 3, self.hi // 1000000, 1 << 20]))
        v = min(v, self.hi)
        return -v if negative and self.signed and self.r.random() < 0.25 else v

    def op(self, op: str) -> "Op":
        # `+% -% *%` on signed types; unsigned `+ - *` already wrap.
        return Op(self, op, self.signed and self.r.random() < 0.3)


class Op:
    def __init__(self, num: Num, op: str, wraps: bool) -> None:
        self.num, self.op = num, op
        self.text = op + "%" if wraps else op
        self.wraps = wraps or not num.signed

    def __call__(self, a: int, b: int) -> int:
        v = a + b if self.op == "+" else (a - b if self.op == "-" else a * b)
        n = self.num
        if self.wraps:
            v = (v - n.lo) % (n.hi - n.lo + 1) + n.lo
        elif not n.lo <= v <= n.hi:
            raise Trap()
        return v


# Each shape returns (source of `f`, reference, is_tree). `reference(n)` yields the values
# f(0), f(1), ... up to f(n) and raises Trap at the first one the source cannot compute.
def linear2(num: Num):
    """f(n) = c1*f(n-1) + c2*f(n-2) + d, by recursion."""
    a0, a1, c1, c2, d = (num.const() for _ in range(5))
    m1, m2, s1, s2 = num.op("*"), num.op("*"), num.op("+"), num.op("+")
    L, T = num.lit, num.ty
    src = (
        f"fn f(n: {T}) -> {T} {{\n"
        f"    if n <= {L(0)} {{ return {L(a0)} }}\n"
        f"    if n == {L(1)} {{ return {L(a1)} }}\n"
        f"    return {L(c1)} {m1.text} f(n - {L(1)}) {s1.text} {L(c2)} {m2.text} f(n - {L(2)}) {s2.text} {L(d)}\n}}\n"
    )

    def ref():
        x, y = a0, a1
        yield x
        while True:
            yield y
            x, y = y, s2(s1(m1(c1, y), m2(c2, x)), d)

    return src, ref, True


def poly_sum(num: Num):
    """f(n) = p(n) + f(n-1), by recursion (closed form or accumulator loop)."""
    base, k2, k1, k0 = (num.const(negative=False) for _ in range(4))
    mul, add = num.op("*"), num.op("+")
    L, T = num.lit, num.ty
    src = (
        f"fn f(n: {T}) -> {T} {{\n"
        f"    if n <= {L(0)} {{ return {L(base)} }}\n"
        f"    return {L(k2)} {mul.text} n {mul.text} n {add.text} {L(k1)} {mul.text} n {add.text} {L(k0)}"
        f" {add.text} f(n - {L(1)})\n}}\n"
    )

    def ref():
        acc, n = base, 0
        yield acc
        while True:
            n += 1
            term = add(add(mul(mul(k2, n), n), mul(k1, n)), k0)
            acc = add(term, acc)
            yield acc

    return src, ref, False


def loop_pair(num: Num):
    """Two state variables stepped linearly in a `for` or `while` loop."""
    x0, y0, c, d = (num.const() for _ in range(4))
    mul, add, add2 = num.op("*"), num.op("+"), num.op("+")
    L, T = num.lit, num.ty
    body = f"        t := {L(c)} {mul.text} a {add.text} b\n        b = a {add2.text} {L(d)}\n        a = t\n"
    if num.r.random() < 0.5:
        loop = f"    for i in {L(0)}..n {{\n{body}    }}\n"
    else:
        loop = f"    i := {L(0)}\n    while i < n {{\n{body}        i += {L(1)}\n    }}\n"
    src = f"fn f(n: {T}) -> {T} {{\n    a := {L(x0)}\n    b := {L(y0)}\n{loop}    a\n}}\n"

    def ref():
        a, b = x0, y0
        while True:
            yield a
            t = add(mul(c, a), b)
            b = add2(a, d)
            a = t

    return src, ref, False


def loop_sum(num: Num):
    """s += k2*i*i + k1*i + k0, starting anywhere."""
    s0, k2, k1, k0 = (num.const() for _ in range(4))
    if num.r.random() < 0.3:
        s0 = num.hi - num.r.randint(0, 500)
    mul, add = num.op("*"), num.op("+")
    L, T = num.lit, num.ty
    term = f"{L(k2)} {mul.text} i {mul.text} i {add.text} {L(k1)} {mul.text} i {add.text} {L(k0)}"
    step = f"s = s {add.text} ({term})"
    src = f"fn f(n: {T}) -> {T} {{\n    s := {L(s0)}\n    for i in {L(0)}..n {{ {step} }}\n    s\n}}\n"

    def ref():
        s, i = s0, 0
        while True:
            yield s
            s = add(s, add(add(mul(mul(k2, i), i), mul(k1, i)), k0))
            i += 1

    return src, ref, False


def tropical(num: Num):
    """f(n) = min/max(f(n-1) + w1, f(n-2) + w2), i64 only."""
    a0, a1, w1, w2 = (num.const() for _ in range(4))
    pick = num.r.choice([min, max])
    add = Op(num, "+", False)
    src = (
        "fn f(n: i64) -> i64 {\n"
        f"    if n <= 0 {{ return {a0} }}\n    if n == 1 {{ return {a1} }}\n"
        f"    return {pick.__name__}(f(n - 1) + {w1}, f(n - 2) + {w2})\n}}\n"
    )

    def ref():
        x, y = a0, a1
        yield x
        while True:
            yield y
            x, y = y, pick(add(y, w1), add(x, w2))

    return src, ref, True


def tail(num: Num):
    """A tail recursion carrying two accumulators, wrapped in a one-argument `f`."""
    x0, y0, c = (num.const() for _ in range(3))
    mul, add, add2 = num.op("*"), num.op("+"), num.op("+")
    L, T = num.lit, num.ty
    src = (
        f"fn g(n: {T}, x: {T}, y: {T}) -> {T} {{\n"
        f"    if n <= {L(0)} {{ return x }}\n"
        f"    return g(n - {L(1)}, x {add.text} y, {L(c)} {mul.text} x {add2.text} y)\n}}\n"
        f"fn f(n: {T}) -> {T} {{ g(n, {L(x0)}, {L(y0)}) }}\n"
    )

    def ref():
        x, y = x0, y0
        while True:
            yield x
            x, y = add(x, y), add2(mul(c, x), y)

    return src, ref, False


def mixed_sum(num: Num):
    """f(n) = term(n) + f(n-1) where the terms change sign and size from one n to the next."""
    base = num.const()
    k1 = num.r.randint(1, num.hi)
    k0 = num.const()
    shift = num.r.choice([0, 1, 2, 3])
    mul, add, checked = Op(num, "*", True), Op(num, "+", True), Op(num, "+", False)
    L, T = num.lit, num.ty
    term = f"((n *% {L(k1)} +% {L(k0)}) >> {L(shift)})"
    order = f"{term} + f(n - {L(1)})" if num.r.random() < 0.5 else f"f(n - {L(1)}) + {term}"
    src = f"fn f(n: {T}) -> {T} {{\n    if n <= {L(0)} {{ return {L(base)} }}\n    return {order}\n}}\n"

    def ref():
        acc, n = base, 0
        yield acc
        while True:
            n += 1
            acc = checked(add(mul(n, k1), k0) >> shift, acc)
            yield acc

    return src, ref, False


def mixed_product(num: Num):
    """f(n) = term(n) * f(n-1) with terms among 0, 1, -1 and small values."""
    base = num.r.choice([num.const(), 1, -1, num.hi, num.lo + 1, (num.hi + 1) >> 7])
    m = num.r.choice([3, 5, 7, 11])
    c = num.r.randrange(m)
    stride = num.r.choice([1, 13, 97])
    checked = Op(num, "*", False)
    L, T = num.lit, num.ty
    term = f"(if n % {L(stride)} == {L(0)} {{ n % {L(m)} - {L(c)} }} else {{ {L(1)} - {L(2)} * (n % {L(2)}) }})"
    src = (
        f"fn f(n: {T}) -> {T} {{\n    if n <= {L(0)} {{ return {L(base)} }}\n"
        f"    return {term} * f(n - {L(1)})\n}}\n"
    )

    def ref():
        acc, n = base, 0
        yield acc
        while True:
            n += 1
            acc = checked(n % m - c if n % stride == 0 else 1 - 2 * (n % 2), acc)
            yield acc

    return src, ref, False


SHAPES = [(linear2, ("i64", "u64")), (poly_sum, ("i64", "u64", "i32")), (loop_pair, ("i64", "u64")),
          (loop_sum, ("i64", "u64")), (tropical, ("i64",)), (tail, ("i64", "u64")),
          (mixed_sum, ("i64", "i32")), (mixed_product, ("i64", "i32"))]


def scan(ref) -> tuple[list[int], int | None]:
    """The values f(0..k-1) and the first argument that traps, if one is within reach."""
    values: list[int] = []
    try:
        for v in ref():
            values.append(v)
            if len(values) > SCAN:
                return values, None
    except Trap:
        return values, len(values)
    return values, None


def run_seed(seed: int, tmp: pathlib.Path, cc: str, sanitize: bool) -> tuple[str | None, str]:
    r = random.Random(seed)
    shape, types = SHAPES[seed % len(SHAPES)]
    num = Num(r, r.choice(types))
    src, ref, is_tree = shape(num)
    values, first_trap = scan(ref)

    probe = tmp / f"p{seed}.zc"
    probe.write_text(src + f"fn main() -> i32 {{ x := f({num.lit(1)})\n 0i32 }}\n", encoding="utf-8")
    out = tmp / f"p{seed}.c"
    res = subprocess.run([sys.executable, "-B", str(ZC_BIN), str(probe), "--emit-c", str(out)],
                         capture_output=True, text=True, timeout=120)
    if res.returncode != 0:
        # The termination checker refuses some shapes; that is not what is tested here.
        return (None, "refused") if "E500" in res.stderr else (f"seed {seed}: {res.stderr[:600]}\n{src}", "failed")
    lifted = "[ZC APA]" in out.read_text(encoding="utf-8")

    # A tree recursion that stayed a recursion is exponential: keep its arguments small.
    reach = SCAN if lifted or not is_tree else 25
    wanted = {0, 1, 2, 3, r.randint(4, 12), r.randint(13, 25), r.randint(26, max(26, min(reach, len(values) - 1)))}
    if first_trap is not None:
        wanted |= {first_trap - 2, first_trap - 1}
    args = sorted(n for n in wanted if 0 <= n < len(values) and n <= reach)
    cases = [(n, values[n]) for n in args]
    if num.signed:
        cases = [(-3, values[0])] + cases if shape is not tail else cases

    def program(calls) -> str:
        body = "".join(
            f"    x{i} := f(opq({num.lit(n)}))\n    zc_ffi_print_i64(c\"x\", {'x' + str(i) if num.ty == 'i64' else f'i64(x{i} % 1000000007u64)' if num.ty == 'u64' else f'i64(x{i})'})\n"
            for i, n in enumerate(calls))
        return (EXTERN + src + f"fn opq(v: {num.ty}) -> {num.ty} {{ v }}\n"
                + f"fn main() -> i32 {{\n{body}    0i32\n}}\n")

    def shown(v: int) -> str:
        return f"x: {v % 1000000007 if num.ty == 'u64' else v}"

    def verify(name: str, source: str, want_out, want_trap) -> str | None:
        try:
            return check(name, source, want_out, want_trap, tmp, cc, sanitize)
        except subprocess.TimeoutExpired:
            return "the program did not finish within 60 s"

    source = program([n for n, _ in cases])
    err = verify(f"l{seed}", source, [shown(v) for _, v in cases], None)
    if err:
        return f"seed {seed} (n = {[n for n, _ in cases]}): {err}\n{source}", "failed"
    if first_trap is not None and first_trap <= reach:
        source = program([first_trap + r.choice([0, 0, 1, 3])])
        err = verify(f"t{seed}", source, None, "trap")
        if err:
            return f"seed {seed} (first trapping n = {first_trap}): {err}\n{source}", "failed"
        return None, "lifted+trap" if lifted else "trap"
    return None, "lifted" if lifted else "plain"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--count", type=int, default=48)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--cc", default="auto", help="passed to `zc --cc`")
    ns = ap.parse_args()
    sanitize = sys.platform.startswith("linux")
    failures: list[str] = []
    counts: dict[str, int] = {}
    with tempfile.TemporaryDirectory(prefix="zc_lift_") as td, ThreadPoolExecutor(ns.jobs) as pool:
        tmp = pathlib.Path(td)
        seeds = range(ns.start, ns.start + ns.count)
        for err, kind in pool.map(lambda s: run_seed(s, tmp, ns.cc, sanitize), seeds):
            counts[kind] = counts.get(kind, 0) + 1
            if err:
                failures.append(err)
    for f in failures[:5]:
        print(f"--- {f}")
    print(f"seeds {ns.start}..{ns.start + ns.count - 1}: {counts}, sanitizers={'on' if sanitize else 'off'}, "
          f"{len(failures)} failure(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
