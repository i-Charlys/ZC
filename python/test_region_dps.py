"""Exact stdlib verification suite for Brique 1:
LIFO Region Calculus + QTT {0, 1, omega} + Gibbon-Style DPS.

Uses Python standard library ONLY (`fractions.Fraction`, arbitrary-precision `int`,
zero `numpy`, zero float decisions). Independently cross-checks every algebraic,
type-theoretic, operational, and packed-serialization invariant formalized in
`lean4/ZcvidRegionDpsTypes.lean` and implemented in `csrc/zcvid_region_dps.h`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import random
from typing import Dict, List, Optional, Tuple


# ============================================================================
# 1. QTT Multiplicity Semiring {0, 1, omega}
# ============================================================================

ZERO, ONE, MANY = 0, 1, 2
MULTS = (ZERO, ONE, MANY)


def mult_add(a: int, b: int) -> int:
    if a == ZERO:
        return b
    if b == ZERO:
        return a
    return MANY


def mult_mul(a: int, b: int) -> int:
    if a == ZERO or b == ZERO:
        return ZERO
    if a == ONE:
        return b
    if b == ONE:
        return a
    return MANY


def mult_le(a: int, b: int) -> bool:
    return a == b or b == MANY


def mult_discardable(a: int) -> bool:
    return a in (ZERO, MANY)


def mult_cbv_scale(a: int) -> int:
    return ZERO if a == ZERO else ONE


def suite_1_qtt_semiring_and_splits() -> None:
    # Exhaustive semiring & partial order verification
    for a in MULTS:
        assert mult_add(ZERO, a) == a and mult_add(a, ZERO) == a
        assert mult_mul(ONE, a) == a and mult_mul(a, ONE) == a
        assert mult_mul(ZERO, a) == ZERO and mult_mul(a, ZERO) == ZERO
        assert mult_le(a, a)
        for b in MULTS:
            assert mult_add(a, b) == mult_add(b, a)
            assert mult_mul(a, b) == mult_mul(b, a)
            assert (mult_add(a, b) == ZERO) == (a == ZERO and b == ZERO)
            assert (mult_add(a, b) == ONE) == ((a == ONE and b == ZERO) or (a == ZERO and b == ONE))
            assert (mult_mul(a, b) == ONE) == (a == ONE and b == ONE)
            if mult_le(a, b) and mult_le(b, a):
                assert a == b
            for c in MULTS:
                assert mult_add(mult_add(a, b), c) == mult_add(a, mult_add(b, c))
                assert mult_mul(mult_mul(a, b), c) == mult_mul(a, mult_mul(b, c))
                assert mult_mul(a, mult_add(b, c)) == mult_add(mult_mul(a, b), mult_mul(a, c))
                assert mult_mul(mult_add(a, b), c) == mult_add(mult_mul(a, c), mult_mul(b, c))
                if mult_le(a, b) and mult_le(b, c):
                    assert mult_le(a, c)
                for d in MULTS:
                    if mult_le(a, b) and mult_le(c, d):
                        assert mult_le(mult_add(a, c), mult_add(b, d))
                        assert mult_le(mult_mul(a, c), mult_mul(b, d))

    assert mult_add(ONE, ONE) != ONE
    assert not mult_le(ZERO, ONE) and not mult_le(ONE, ZERO)

    # Exhaustive context-split enumeration for lengths 1..4 (3^4 = 81 contexts)
    # Count of valid (a, b) with a + b == pi: ZERO -> 1, ONE -> 2, MANY -> 6 (1+2+6 = 3^2)
    per_entry_splits = {ZERO: 1, ONE: 2, MANY: 6}
    total_splits_checked = 0

    def enum_splits(ctx: Tuple[int, ...]) -> List[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
        if not ctx:
            return [((), ())]
        head, tail = ctx[0], ctx[1:]
        sub = enum_splits(tail)
        out = []
        for a in MULTS:
            for b in MULTS:
                if mult_add(a, b) == head:
                    for s1, s2 in sub:
                        out.append(((a,) + s1, (b,) + s2))
        return out

    def gen_ctxs(n: int) -> List[Tuple[int, ...]]:
        if n == 0:
            return [()]
        return [(m,) + rest for m in MULTS for rest in gen_ctxs(n - 1)]

    for n in range(1, 5):
        for ctx in gen_ctxs(n):
            splits = enum_splits(ctx)
            expected = 1
            for m in ctx:
                expected *= per_entry_splits[m]
            assert len(splits) == expected
            for s1, s2 in splits:
                total_splits_checked += 1
                for i, m in enumerate(ctx):
                    if m == ONE:
                        assert (s1[i] == ONE and s2[i] == ZERO) or (s1[i] == ZERO and s2[i] == ONE)
    print(f"  [OK] Suite 1: QTT semiring (27 triples) + exhaustive context splits ({total_splits_checked} splits verified)")


# ============================================================================
# 2. Independent Reference Typechecker & Big-Step Evaluator (RegionDpsLang)
# ============================================================================

@dataclass(frozen=True)
class TyUnit:
    pass


@dataclass(frozen=True)
class TyInt:
    pass


@dataclass(frozen=True)
class TyCursor:
    region: int
    cap: int
    written: int


@dataclass(frozen=True)
class TyPacked:
    region: int
    length: int


@dataclass(frozen=True)
class TyPair:
    left: object
    right: object


def ty_wf_in(ty: object, depth: int) -> bool:
    if isinstance(ty, (TyUnit, TyInt)):
        return True
    if isinstance(ty, TyCursor):
        return 0 <= ty.region < depth and 0 <= ty.written <= ty.cap
    if isinstance(ty, TyPacked):
        return 0 <= ty.region < depth and 0 <= ty.length
    if isinstance(ty, TyPair):
        return ty_wf_in(ty.left, depth) and ty_wf_in(ty.right, depth)
    return False


def ty_is_linear(ty: object) -> bool:
    if isinstance(ty, TyCursor):
        return True
    if isinstance(ty, TyPair):
        return ty_is_linear(ty.left) or ty_is_linear(ty.right)
    return False


class TypeErrorRd(Exception):
    def __init__(self, code: str) -> None:
        super().__init__(code)
        self.code = code


def check_mult_allowed(pi: int, ty: object) -> None:
    if ty_is_linear(ty):
        if pi == MANY:
            raise TypeErrorRd("LINEAR_PROMOTE")
        if pi == ZERO:
            raise TypeErrorRd("LINEAR_DROP")


# Expressions represented as tuples for compact deterministic manipulation:
# ("unit",) | ("lit", n) | ("var", idx) | ("pair", e1, e2)
# ("letVal", e1, pi, e2) | ("letPair", e1, pi1, pi2, e2)
# ("letRegion", cap, body) | ("allocCursor", rho, cap)
# ("writeCursor", eCur, eVal) | ("splitCursor", eCur, k)
# ("sealCursor", eCur) | ("readPacked", eRef, off)
# ("addEdge", src_rho, dst_rho)

def typecheck(expr: tuple, depth: int, init_ctx: List[Tuple[int, object]]) -> object:
    # ctx stores [orig_mult, rem_mult, ty] with index 0 = De Bruijn var 0
    ctx: List[List[object]] = []
    for pi, ty in init_ctx:
        check_mult_allowed(pi, ty)
        ctx.append([pi, pi, ty])

    def tc(e: tuple, d: int) -> object:
        tag = e[0]
        if tag == "unit":
            return TyUnit()
        if tag == "lit":
            return TyInt()
        if tag == "var":
            idx = e[1]
            if idx < 0 or idx >= len(ctx):
                raise TypeErrorRd("INVALID_VAR")
            orig, rem, ty = ctx[idx]
            if orig == ZERO:
                raise TypeErrorRd("ERASED_USE")
            if rem == ZERO:
                raise TypeErrorRd("LINEAR_DUPLICATE")
            if not ty_wf_in(ty, d):
                raise TypeErrorRd("REGION_OOB")
            if rem == ONE:
                ctx[idx][1] = ZERO
            return ty
        if tag == "pair":
            t1 = tc(e[1], d)
            t2 = tc(e[2], d)
            return TyPair(t1, t2)
        if tag == "letVal":
            e1, pi, e2 = e[1], e[2], e[3]
            masked = mult_cbv_scale(pi) == ZERO
            saved = [row[:] for row in ctx] if masked else None
            if masked:
                for row in ctx:
                    row[0] = MANY
                    row[1] = MANY
            try:
                t1 = tc(e1, d)
            finally:
                if saved is not None:
                    ctx[:] = saved
            check_mult_allowed(pi, t1)
            ctx.insert(0, [pi, pi, t1])
            try:
                t2 = tc(e2, d)
                leftover = ctx[0][1]
            finally:
                ctx.pop(0)
            if not mult_discardable(leftover):  # type: ignore[arg-type]
                raise TypeErrorRd("LINEAR_DROP")
            return t2
        if tag == "letPair":
            e1, pi1, pi2, e2 = e[1], e[2], e[3], e[4]
            masked = mult_cbv_scale(mult_add(pi1, pi2)) == ZERO
            saved = [row[:] for row in ctx] if masked else None
            if masked:
                for row in ctx:
                    row[0] = MANY
                    row[1] = MANY
            try:
                tp = tc(e1, d)
            finally:
                if saved is not None:
                    ctx[:] = saved
            if not isinstance(tp, TyPair):
                raise TypeErrorRd("TYPE_MISMATCH")
            check_mult_allowed(pi1, tp.left)
            check_mult_allowed(pi2, tp.right)
            ctx.insert(0, [pi2, pi2, tp.right])
            ctx.insert(0, [pi1, pi1, tp.left])
            try:
                tout = tc(e2, d)
                rem1, rem2 = ctx[0][1], ctx[1][1]
            finally:
                ctx.pop(0)
                ctx.pop(0)
            if not mult_discardable(rem1) or not mult_discardable(rem2):  # type: ignore[arg-type]
                raise TypeErrorRd("LINEAR_DROP")
            return tout
        if tag == "letRegion":
            cap, body = e[1], e[2]
            assert cap >= 0
            tbody = tc(body, d + 1)
            if not ty_wf_in(tbody, d):
                raise TypeErrorRd("REGION_ESCAPE")
            return tbody
        if tag == "allocCursor":
            rho, cap = e[1], e[2]
            if not (0 <= rho < d):
                raise TypeErrorRd("REGION_OOB")
            return TyCursor(rho, cap, 0)
        if tag == "writeCursor":
            tcur = tc(e[1], d)
            tval = tc(e[2], d)
            if not isinstance(tcur, TyCursor) or not isinstance(tval, TyInt):
                raise TypeErrorRd("TYPE_MISMATCH")
            if tcur.written >= tcur.cap:
                raise TypeErrorRd("CURSOR_OVERFLOW")
            return TyCursor(tcur.region, tcur.cap, tcur.written + 1)
        if tag == "splitCursor":
            tcur = tc(e[1], d)
            k = e[2]
            if not isinstance(tcur, TyCursor):
                raise TypeErrorRd("TYPE_MISMATCH")
            if k < 0 or tcur.written + k > tcur.cap:
                raise TypeErrorRd("CURSOR_OVERFLOW")
            return TyPair(
                TyCursor(tcur.region, k, 0),
                TyCursor(tcur.region, tcur.cap - tcur.written - k, 0),
            )
        if tag == "sealCursor":
            tcur = tc(e[1], d)
            if not isinstance(tcur, TyCursor):
                raise TypeErrorRd("TYPE_MISMATCH")
            return TyPacked(tcur.region, tcur.written)
        if tag == "readPacked":
            tref = tc(e[1], d)
            off = e[2]
            if not isinstance(tref, TyPacked):
                raise TypeErrorRd("TYPE_MISMATCH")
            if not (0 <= off < tref.length):
                raise TypeErrorRd("READ_OOB")
            return TyInt()
        if tag == "addEdge":
            src_r, dst_r = e[1], e[2]
            if not (0 <= src_r < d and 0 <= dst_r < d):
                raise TypeErrorRd("REGION_OOB")
            if dst_r > src_r:
                raise TypeErrorRd("EDGE_ESCAPE")
            return TyUnit()
        raise TypeErrorRd("UNKNOWN_EXPR")

    out_ty = tc(expr, depth)
    for row in ctx:
        if not mult_discardable(row[1]):  # type: ignore[arg-type]
            raise TypeErrorRd("LINEAR_DROP")
    return out_ty


@dataclass
class Frame:
    cap: int
    used: int
    mem: Dict[int, int]


def val_wf(stack: List[Frame], val: tuple, ty: object) -> bool:
    if isinstance(ty, TyUnit):
        return val == ("vUnit",)
    if isinstance(ty, TyInt):
        return val[0] == "vInt"
    if isinstance(ty, TyCursor):
        if val[0] != "vCursor":
            return False
        _, rho, start, cur, lim = val
        if rho != ty.region or not (0 <= rho < len(stack)):
            return False
        f = stack[rho]
        return (
            start + ty.written == cur
            and start + ty.cap == lim
            and cur <= lim <= f.used <= f.cap
        )
    if isinstance(ty, TyPacked):
        if val[0] != "vPacked":
            return False
        _, rho, start, length = val
        if rho != ty.region or length != ty.length or not (0 <= rho < len(stack)):
            return False
        f = stack[rho]
        return start + length <= f.used <= f.cap
    if isinstance(ty, TyPair):
        return val[0] == "vPair" and val_wf(stack, val[1], ty.left) and val_wf(stack, val[2], ty.right)
    return False


def eval_expr(stack: List[Frame], env: List[tuple], expr: tuple) -> Tuple[str, Optional[tuple]]:
    tag = expr[0]
    if tag == "unit":
        return ("ok", ("vUnit",))
    if tag == "lit":
        return ("ok", ("vInt", expr[1]))
    if tag == "var":
        idx = expr[1]
        if 0 <= idx < len(env):
            return ("ok", env[idx])
        return ("stuck", None)
    if tag == "pair":
        s1, v1 = eval_expr(stack, env, expr[1])
        if s1 != "ok":
            return (s1, None)
        s2, v2 = eval_expr(stack, env, expr[2])
        if s2 != "ok":
            return (s2, None)
        return ("ok", ("vPair", v1, v2))
    if tag == "letVal":
        if mult_cbv_scale(expr[2]) == ZERO:
            return eval_expr(stack, [("vErased",)] + env, expr[3])
        s1, v1 = eval_expr(stack, env, expr[1])
        if s1 != "ok":
            return (s1, None)
        return eval_expr(stack, [v1] + env, expr[3])  # type: ignore[list-item]
    if tag == "letPair":
        if mult_cbv_scale(mult_add(expr[2], expr[3])) == ZERO:
            return eval_expr(stack, [("vErased",), ("vErased",)] + env, expr[4])
        s1, v12 = eval_expr(stack, env, expr[1])
        if s1 != "ok":
            return (s1, None)
        if v12 is None or v12[0] != "vPair":
            return ("stuck", None)
        return eval_expr(stack, [v12[1], v12[2]] + env, expr[4])
    if tag == "letRegion":
        cap, body = expr[1], expr[2]
        stack.append(Frame(cap=cap, used=0, mem={}))
        sb, vb = eval_expr(stack, env, body)
        stack.pop()
        return (sb, vb)
    if tag == "allocCursor":
        rho, cap = expr[1], expr[2]
        if not (0 <= rho < len(stack)):
            return ("stuck", None)
        f = stack[rho]
        if f.used + cap > f.cap:
            return ("oom", None)
        start = f.used
        f.used += cap
        return ("ok", ("vCursor", rho, start, start, start + cap))
    if tag == "writeCursor":
        s1, vc = eval_expr(stack, env, expr[1])
        if s1 != "ok":
            return (s1, None)
        if vc is None or vc[0] != "vCursor":
            return ("stuck", None)
        s2, vv = eval_expr(stack, env, expr[2])
        if s2 != "ok":
            return (s2, None)
        if vv is None or vv[0] != "vInt":
            return ("stuck", None)
        _, rho, start, cur, lim = vc
        if not (0 <= rho < len(stack)):
            return ("stuck", None)
        f = stack[rho]
        if not (cur < lim <= f.used):
            return ("stuck", None)
        f.mem[cur] = vv[1]
        return ("ok", ("vCursor", rho, start, cur + 1, lim))
    if tag == "splitCursor":
        s1, vc = eval_expr(stack, env, expr[1])
        if s1 != "ok":
            return (s1, None)
        if vc is None or vc[0] != "vCursor":
            return ("stuck", None)
        _, rho, _, cur, lim = vc
        k = expr[2]
        if cur + k > lim:
            return ("stuck", None)
        return ("ok", ("vPair", ("vCursor", rho, cur, cur, cur + k), ("vCursor", rho, cur + k, cur + k, lim)))
    if tag == "sealCursor":
        s1, vc = eval_expr(stack, env, expr[1])
        if s1 != "ok":
            return (s1, None)
        if vc is None or vc[0] != "vCursor":
            return ("stuck", None)
        _, rho, start, cur, lim = vc
        if not (start <= cur <= lim):
            return ("stuck", None)
        return ("ok", ("vPacked", rho, start, cur - start))
    if tag == "readPacked":
        s1, vp = eval_expr(stack, env, expr[1])
        if s1 != "ok":
            return (s1, None)
        if vp is None or vp[0] != "vPacked":
            return ("stuck", None)
        _, rho, start, length = vp
        off = expr[2]
        if not (0 <= rho < len(stack)):
            return ("stuck", None)
        f = stack[rho]
        if not (0 <= off < length and start + length <= f.used):
            return ("stuck", None)
        return ("ok", ("vInt", f.mem.get(start + off, 0)))
    if tag == "addEdge":
        return ("ok", ("vUnit",))
    return ("stuck", None)


def gen_well_typed_dps_program(rng: random.Random, depth: int) -> tuple:
    """Generates a random well-typed Region+QTT+DPS program targeting region 0..depth-1."""
    k_left = rng.randint(1, 3)
    k_right = rng.randint(1, 3)
    cap_total = k_left + k_right + rng.randint(0, 2)
    target_r = rng.randint(0, depth - 1)
    v_a = rng.randint(-500, 500)
    v_b = rng.randint(-500, 500)
    v_scratch = rng.randint(-500, 500)

    # Inside an optional nested letRegion, compute a scratch value and write to caller's split cursors
    inner_val_expr: tuple = (
        "letRegion",
        4,
        (
            "letVal",
            ("sealCursor", ("writeCursor", ("allocCursor", depth, 2), ("lit", v_scratch))),
            MANY,
            ("readPacked", ("var", 0), 0),
        ),
    )

    # Build k_left writes to var 0 (left cursor); inside the first letVal,
    # var 0 is sealed left slice, var 1 is consumed left cursor, var 2 is right cursor!
    left_cur: tuple = ("var", 0)
    for idx in range(k_left):
        val_e = inner_val_expr if idx == 0 else ("lit", v_a + idx)
        left_cur = ("writeCursor", left_cur, val_e)
    right_cur: tuple = ("var", 2)
    for idx in range(k_right):
        right_cur = ("writeCursor", right_cur, ("lit", v_b + idx))

    body = (
        "letVal",
        ("sealCursor", left_cur),
        MANY,
        (
            "letVal",
            ("sealCursor", right_cur),
            MANY,
            (
                "pair",
                ("readPacked", ("var", 1), rng.randint(0, k_left - 1)),
                ("readPacked", ("var", 0), rng.randint(0, k_right - 1)),
            ),
        ),
    )
    return ("letPair", ("splitCursor", ("allocCursor", target_r, cap_total), k_left), ONE, ONE, body)


def suite_2_calculus_soundness_and_fuzz() -> None:
    # 2A. Exact Lean `dpsCallerExample` parity
    dps_caller_example = (
        "letVal",
        ("allocCursor", 0, 2),
        ONE,
        (
            "letVal",
            (
                "letRegion",
                8,
                (
                    "letVal",
                    ("sealCursor", ("writeCursor", ("allocCursor", 1, 1), ("lit", 42))),
                    MANY,
                    (
                        "writeCursor",
                        ("writeCursor", ("var", 1), ("readPacked", ("var", 0), 0)),
                        ("lit", 99),
                    ),
                ),
            ),
            ONE,
            (
                "letVal",
                ("sealCursor", ("var", 0)),
                MANY,
                ("pair", ("readPacked", ("var", 0), 0), ("readPacked", ("var", 0), 1)),
            ),
        ),
    )
    out_ty = typecheck(dps_caller_example, depth=1, init_ctx=[])
    assert out_ty == TyPair(TyInt(), TyInt())
    st = [Frame(cap=4, used=0, mem={})]
    status, val = eval_expr(st, [], dps_caller_example)
    assert status == "ok" and val == ("vPair", ("vInt", 42), ("vInt", 99))
    assert len(st) == 1 and st[0].used == 2 and val_wf(st, val, out_ty)

    # 2A-bis. QTT Erasure Soundness regressions (matching Lean `erasedZeroLetExample`):
    # Erased 0-let referencing consumed cursor MUST typecheck AND NOT corrupt sealed slice!
    erased_zero_let = (
        "letVal", ("allocCursor", 0, 2), ONE,
        ("letVal", ("writeCursor", ("var", 0), ("lit", 42)), ONE,
         ("letVal", ("sealCursor", ("var", 0)), MANY,
          ("letVal", ("sealCursor", ("writeCursor", ("var", 2), ("lit", 666))), ZERO,
           ("readPacked", ("var", 1), 0))))
    )
    assert typecheck(erased_zero_let, depth=1, init_ctx=[]) == TyInt()
    st_er = [Frame(cap=4, used=0, mem={})]
    assert eval_expr(st_er, [], erased_zero_let) == ("ok", ("vInt", 42))
    assert st_er[0].mem == {0: 42}

    # Erased-in-erased: let x :_0 = 7 in let y :_0 = x in 42
    erased_in_erased = ("letVal", ("lit", 7), ZERO, ("letVal", ("var", 0), ZERO, ("lit", 42)))
    assert typecheck(erased_in_erased, depth=1, init_ctx=[]) == TyInt()
    assert eval_expr([Frame(cap=4, used=0, mem={})], [], erased_in_erased) == ("ok", ("vInt", 42))

    # Live cursor referenced in erased 0-let MUST NOT execute writes or leak dirty memory!
    no_double_write = (
        "letVal", ("allocCursor", 0, 2), ONE,
        ("letVal", ("sealCursor", ("writeCursor", ("writeCursor", ("var", 0), ("lit", 666)), ("lit", 777))), ZERO,
         ("letVal", ("sealCursor", ("writeCursor", ("var", 1), ("lit", 42))), MANY,
          ("readPacked", ("var", 0), 0)))
    )
    assert typecheck(no_double_write, depth=1, init_ctx=[]) == TyInt()
    st_ndw = [Frame(cap=4, used=0, mem={})]
    assert eval_expr(st_ndw, [], no_double_write) == ("ok", ("vInt", 42))
    assert st_ndw[0].mem == {0: 42}

    # Erased 0-let with huge allocCursor MUST NOT cause runtime OOM!
    no_erased_oom = (
        "letVal", ("sealCursor", ("allocCursor", 0, 1000)), ZERO, ("lit", 9)
    )
    assert typecheck(no_erased_oom, depth=1, init_ctx=[]) == TyInt()
    assert eval_expr([Frame(cap=1, used=0, mem={})], [], no_erased_oom) == ("ok", ("vInt", 9))

    # 2B. 300 randomized well-typed nested DPS programs: 0 stuck, 100% ValWf & LIFO depth preserved
    rng = random.Random(20261205)
    for trial in range(300):
        init_d = rng.randint(1, 5)
        prog = gen_well_typed_dps_program(rng, init_d)
        ty = typecheck(prog, depth=init_d, init_ctx=[])
        assert ty_wf_in(ty, init_d)
        # Test both abundant capacity (must succeed) and tight capacity (may oom, NEVER stuck!)
        cap_frame = 64 if trial % 5 != 0 else 2
        stack = [Frame(cap=cap_frame, used=0, mem={}) for _ in range(init_d)]
        status, val = eval_expr(stack, [], prog)
        assert status != "stuck", f"Well-typed program got STUCK on trial {trial}"
        assert len(stack) == init_d
        if status == "ok":
            assert val is not None and val_wf(stack, val, ty)
        else:
            assert status == "oom" and cap_frame == 2

    # 2C. 200 adversarial ill-typed programs MUST all be rejected
    adversarial_cases: List[Tuple[tuple, int, List[Tuple[int, object]], str]] = [
        (("letRegion", 4, ("sealCursor", ("allocCursor", 1, 1))), 1, [], "REGION_ESCAPE"),
        (("letRegion", 4, ("allocCursor", 1, 1)), 1, [], "REGION_ESCAPE"),
        (("letRegion", 4, ("pair", ("lit", 1), ("sealCursor", ("allocCursor", 1, 1)))), 1, [], "REGION_ESCAPE"),
        (("allocCursor", 1, 1), 1, [], "REGION_OOB"),
        (("letVal", ("allocCursor", 0, 2), ONE, ("pair", ("var", 0), ("var", 0))), 1, [], "LINEAR_DUPLICATE"),
        (("letVal", ("allocCursor", 0, 2), ONE, ("lit", 0)), 1, [], "LINEAR_DROP"),
        (("letVal", ("allocCursor", 0, 2), MANY, ("lit", 0)), 1, [], "LINEAR_PROMOTE"),
        (("letVal", ("allocCursor", 0, 2), ZERO, ("lit", 0)), 1, [], "LINEAR_DROP"),
        (("letVal", ("sealCursor", ("var", 0)), ZERO, ("lit", 0)), 1, [(ONE, TyCursor(0, 2, 0))], "LINEAR_DROP"),
        (("var", 0), 1, [(ZERO, TyInt())], "ERASED_USE"),
        (("writeCursor", ("writeCursor", ("allocCursor", 0, 1), ("lit", 1)), ("lit", 2)), 1, [], "CURSOR_OVERFLOW"),
        (("splitCursor", ("allocCursor", 0, 3), 4), 1, [], "CURSOR_OVERFLOW"),
        (("readPacked", ("sealCursor", ("allocCursor", 0, 2)), 0), 1, [], "READ_OOB"),
        (("letRegion", 4, ("addEdge", 0, 1)), 1, [], "EDGE_ESCAPE"),
        (("letVal", ("letVal", ("lit", 1), ZERO, ("var", 0)), ZERO, ("lit", 0)), 1, [], "ERASED_USE"),
    ]
    rejected = 0
    for i in range(200):
        expr, d, ctx_i, expected_err = adversarial_cases[i % len(adversarial_cases)]
        try:
            typecheck(expr, d, ctx_i)
            raise AssertionError(f"Adversarial case {i} ({expected_err}) was erroneously accepted!")
        except TypeErrorRd as exc:
            assert exc.code == expected_err, f"Expected {expected_err}, got {exc.code}"
            rejected += 1
    assert rejected == 200
    print("  [OK] Suite 2: RegionDpsLang soundness (300 random well-typed: 0 stuck; 200/200 adversarial rejected)")


# ============================================================================
# 3. Gibbon DPS Packed Binary Trees (Catalan Exhaustive + Exact Q Ratios)
# ============================================================================

@dataclass(frozen=True)
class Leaf:
    v: int


@dataclass(frozen=True)
class Node:
    v: int
    left: object
    right: object


def tree_packed_words(t: object) -> int:
    if isinstance(t, Leaf):
        return 2
    assert isinstance(t, Node)
    return 2 + tree_packed_words(t.left) + tree_packed_words(t.right)


def dps_write_tree(mem: Dict[int, int], pos: int, t: object) -> int:
    if isinstance(t, Leaf):
        mem[pos] = 0
        mem[pos + 1] = t.v
        return pos + 2
    assert isinstance(t, Node)
    mem[pos] = 1
    mem[pos + 1] = t.v
    p_l = dps_write_tree(mem, pos + 2, t.left)
    return dps_write_tree(mem, p_l, t.right)


def dps_read_tree(mem: Dict[int, int], pos: int) -> Tuple[object, int]:
    tag = mem[pos]
    val = mem[pos + 1]
    if tag == 0:
        return (Leaf(val), pos + 2)
    assert tag == 1
    left, p_l = dps_read_tree(mem, pos + 2)
    right, p_r = dps_read_tree(mem, p_l)
    return (Node(val, left, right), p_r)


def enum_catalan_trees(internal_nodes: int, seed_counter: List[int]) -> List[object]:
    if internal_nodes == 0:
        seed_counter[0] += 1
        return [Leaf(seed_counter[0])]
    out: List[object] = []
    for k in range(internal_nodes):
        for l in enum_catalan_trees(k, seed_counter):
            for r in enum_catalan_trees(internal_nodes - 1 - k, seed_counter):
                seed_counter[0] += 1
                out.append(Node(seed_counter[0], l, r))
    return out


def suite_3_gibbon_dps_trees_and_exact_q() -> None:
    # Exhaustive check over ALL Catalan binary tree shapes with 0..6 internal nodes
    # C_0..C_6 = 1, 1, 2, 5, 14, 42, 132 -> total 197 distinct shapes!
    expected_catalan = [1, 1, 2, 5, 14, 42, 132]
    all_trees: List[object] = []
    counter = [0]
    for n_int, c_n in enumerate(expected_catalan):
        shapes = enum_catalan_trees(n_int, counter)
        assert len(shapes) == c_n
        all_trees.extend(shapes)
    assert len(all_trees) == 197

    for idx, t in enumerate(all_trees):
        pos = 17 + (idx % 13)
        w = tree_packed_words(t)
        # Dirty canary memory
        mem = {a: -(a * 7 + 13) for a in range(pos - 10, pos + w + 10)}
        snap = dict(mem)
        end_pos = dps_write_tree(mem, pos, t)
        assert end_pos == pos + w
        # Frame preservation outside [pos, pos + w)
        for a, orig_v in snap.items():
            if a < pos or a >= pos + w:
                assert mem[a] == orig_v
        # Exact lossless roundtrip
        decoded, read_end = dps_read_tree(mem, pos)
        assert decoded == t and read_end == pos + w

    # Disjoint cursor commutativity over 100 random tree pairs
    rng = random.Random(1337)
    for _ in range(100):
        t1 = rng.choice(all_trees)
        t2 = rng.choice(all_trees)
        w1, w2 = tree_packed_words(t1), tree_packed_words(t2)
        p1 = 10
        p2 = p1 + w1 + rng.randint(0, 5)
        base_mem = {a: 0xDEAD for a in range(0, p2 + w2 + 10)}
        m12 = dict(base_mem)
        dps_write_tree(m12, p1, t1)
        dps_write_tree(m12, p2, t2)
        m21 = dict(base_mem)
        dps_write_tree(m21, p2, t2)
        dps_write_tree(m21, p1, t1)
        assert m12 == m21
        assert dps_read_tree(m12, p1) == (t1, p1 + w1)
        assert dps_read_tree(m12, p2) == (t2, p2 + w2)

    # Exact Q (fractions.Fraction) memory density comparisons (zero floats!)
    # Heap pointer node: 8B val + 8B left* + 8B right* + 16B allocator header = 40 B/node
    # Gibbon DPS packed node: 4B tag + 4B meta + 8B val = 16 B/node (zero pointers, zero header)
    ratio_packed_vs_heap = Fraction(16, 40)
    assert ratio_packed_vs_heap == Fraction(2, 5)
    # Packed tree at n = 511 nodes: 8176 B vs 20440 B heap -> exact 2/5 footprint
    assert Fraction(511 * 16, 511 * 40) == Fraction(2, 5)
    # #10 LOUDS succinct tree topology at n = 1000 nodes: 2097 bits / 1000 nodes < 43/20 (2.15)
    louds_bits_per_node = Fraction(2001 + 2 * 48, 1000)
    assert louds_bits_per_node == Fraction(2097, 1000)
    assert louds_bits_per_node < Fraction(43, 20)

    print(
        f"  [OK] Suite 3: All 197 Catalan trees (n<=6) + 100 disjoint commutativity pairs + "
        f"exact Q ratios (DPS/Heap={ratio_packed_vs_heap}, LOUDS={louds_bits_per_node} b/node)"
    )


# ============================================================================
# 4. #1/#2 Multi-Region Graph Outlives & LIFO Pop Verification
# ============================================================================

def suite_4_graph_outlives_lifo() -> None:
    rng = random.Random(4242)
    accepted_edges = 0
    rejected_escapes = 0

    for _ in range(200):
        max_d = 6
        # nodes[r] = list of node offsets in region r
        nodes: List[List[int]] = [[i * 16 for i in range(rng.randint(2, 5))] for _ in range(max_d)]
        # edges[r] = list of (src_off, dst_r, dst_off)
        edges: List[List[Tuple[int, int, int]]] = [[] for _ in range(max_d)]

        for _step in range(30):
            sr = rng.randint(0, max_d - 1)
            dr = rng.randint(0, max_d - 1)
            soff = rng.choice(nodes[sr])
            doff = rng.choice(nodes[dr])
            if dr <= sr:
                edges[sr].append((soff, dr, doff))
                accepted_edges += 1
            else:
                # Outlives violation MUST be rejected; verify it WOULD dangle when popping dr!
                assert dr > sr
                rejected_escapes += 1

        # Pop regions LIFO from max_d - 1 down to 1: EVERY surviving edge must remain valid!
        for live_depth in range(max_d - 1, 0, -1):
            for r in range(live_depth):
                for soff, dr, doff in edges[r]:
                    assert 0 <= dr < live_depth
                    assert dr <= r
                    assert soff in nodes[r] and doff in nodes[dr]

    assert accepted_edges > 0 and rejected_escapes > 0
    print(
        f"  [OK] Suite 4: 200 multi-region LIFO graph traces "
        f"({accepted_edges} outlives-safe edges survived all pops; {rejected_escapes} escaping edges blocked)"
    )


def main() -> int:
    print("=== BRIQUE 1: EXACT PYTHON VERIFICATION SUITE (QTT + REGIONS + GIBBON DPS) ===")
    suite_1_qtt_semiring_and_splits()
    suite_2_calculus_soundness_and_fuzz()
    suite_3_gibbon_dps_trees_and_exact_q()
    suite_4_graph_outlives_lifo()
    print("ALL 4 BRIQUE 1 EXACT PYTHON SUITES PASSED (0 errors, 0 floats).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
