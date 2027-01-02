"""Pass 4: Static AARA Stack-Bound Verification ({1, n, H(n), B(n), C(n,k)} + Exact Rational LP/Farkas).

Implements Milestone M3b (`docs/syntax.md`):
  1. Exact rational Phase-I / Phase-II Simplex solver (`fractions.Fraction`, Bland's rule)
     synthesizing primal/dual optimality certificates, Farkas infeasibility witnesses,
     and recession rays with zero floating-point decisions.
  2. Cleared-denominator integer certificate verifiers (`check_primal_int`,
     `check_dual_opt_int`, `check_farkas_int`, `check_unbounded_ray_int`) matching
     `csrc/zc_aara_stack.h` (`ZcAaraLp`, `ZcAaraPoly`) plus `int64_t` overflow checks (`E5003`).
  3. Potential basis `{1, n, H(n), B(n), C(n,2), ..., C(n,d)}`, automatic `n` inference,
     trace monoid (`seq`, `scoped`, `branch`, `parallel`, `for`, `while`, structural recursion,
     divide-and-conquer `n -> n/2` with exact `{H, B}` identities), and `E5001`/`E5002`/`E5003`
     rejection diagnostics (exit code 6).
"""

from __future__ import annotations

from dataclasses import dataclass, fields, is_dataclass, replace
from fractions import Fraction
import math
import re
from typing import Any, Dict, FrozenSet, Iterator, List, Optional, Sequence, Set, Tuple, Union

from zclang.ast import (
    ArrayFillExpr,
    ArrayLitExpr,
    ArrayRepeatExpr,
    AssignStmt,
    Attr,
    BinExpr,
    Block,
    BlockYieldStmt,
    BreakStmt,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ChanNewExpr,
    ClosureExpr,
    ContinueStmt,
    CtorPat,
    Expr,
    ExprStmt,
    FieldExpr,
    FnDef,
    ForEachStmt,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    ImplBlock,
    IndexExpr,
    LetBind,
    LetStmt,
    LitExpr,
    LitPat,
    MatchArm,
    MatchExpr,
    ParForStmt,
    ParReduceExpr,
    ParallelExpr,
    PathExpr,
    Pattern,
    Program,
    RangeExpr,
    RawBlockExpr,
    RegionExpr,
    ReturnStmt,
    SizeofExpr,
    Stmt,
    StructLitExpr,
    SubSliceExpr,
    TernaryExpr,
    TryExpr,
    TupleBind,
    TupleExpr,
    TupleIndexExpr,
    TuplePat,
    UnaryExpr,
    UninitExpr,
    VarArrayLitExpr,
    VarArrayNewExpr,
    VarPat,
    WhileStmt,
)
from zclang.errors import Diagnostic, RelatedSpan, SourceSpan, ZcError
from zclang.index_walk import find_index_walk, find_stored_walk, stored_walk_loop
from zclang.qtt_regions import QttRegionReport
from zclang.phase_cycle import PHASE_FN_PREFIX, with_phase_fns
from zclang.typesys import (
    BOOL_TY,
    ZC_IM_CELL_BYTES,
    ChanTy,
    EnumTy,
    FixedArrayTy,
    FnTy,
    OpaqueTy,
    OptionTy,
    PrimTy,
    SliceTy,
    TupleTy,
    Type,
    TypeCheckResult,
    VarArrayTy,
    c_size_estimate,
    int_type_bounds,
    is_int_type,
    is_scalar,
    is_simd_type,
    is_unsigned_int_type,
)


# Certified C11 limits from csrc/zc_aara_stack.h
ZC_AARA_MAX_DEG = 8
ZC_AARA_MAX_ROWS = 32
ZC_AARA_MAX_COLS = 32

_I64_MIN = -(1 << 63)
_I64_MAX = (1 << 63) - 1

# Conservative byte costs aligned with csrc/zclang_rt.h & csrc/zcvid_*.h
_FRAME_CALL_BYTES = 32
_REGION_FRAME_BYTES = 16
_VARARRAY_HDR_BYTES = 32
_ALIGN32_PAD_BYTES = 31
_CLOSURE_MIN_BYTES = 16
_CHANNEL_HDR_BYTES = 64

_DEFAULT_DEGREE = 2
_DEFAULT_N_REF = 16


# ============================================================================
# 1. Exact Integer Logarithmic Basis {H(n), B(n)} & Polynomial Helpers
# ============================================================================


def logaara_H(n: int) -> int:
    """Return H(n) = bitlen(n) = ceil(log2(n + 1)) for n >= 0 (H(0) = 0)."""
    if n < 0:
        raise ValueError(f"logaara_H requires n >= 0, got {n}")
    return n.bit_length()


def logaara_B(n: int) -> int:
    """Return B(n) = sum_{k=1}^n ceil(log2 k) = h*n - 2^h + 1 for n >= 2 (0 for n <= 1)."""
    if n < 0:
        raise ValueError(f"logaara_B requires n >= 0, got {n}")
    if n <= 1:
        return 0
    h = (n - 1).bit_length()
    return h * n - (1 << h) + 1


def basis_names_for_degree(degree: int) -> List[str]:
    """Return canonical ordered basis keys for polynomial degree `degree`."""
    if degree == 0:
        return ["1"]
    names = ["1", "n", "H", "B"]
    for k in range(2, degree + 1):
        names.append(f"C{k}")
    return names


def eval_basis_at(degree: int, n: int) -> List[int]:
    """Evaluate `[1, n, H(n), B(n), C(n,2), ..., C(n,d)]` at integer `n >= 0`."""
    if n < 0:
        raise ValueError(f"eval_basis_at requires n >= 0, got {n}")
    if degree == 0:
        return [1]
    vec = [1, n, logaara_H(n), logaara_B(n)]
    for k in range(2, degree + 1):
        vec.append(math.comb(n, k))
    return vec


def eval_phi_q(coeffs_q: Sequence[Fraction], degree: int, n: int) -> Fraction:
    """Evaluate exact rational potential Phi(n) = sum c_j * basis_j(n)."""
    vals = eval_basis_at(degree, n)
    acc = Fraction(0)
    for c, v in zip(coeffs_q, vals):
        acc += c * v
    return acc


def ceil_fraction(val: Fraction) -> int:
    """Exact integer ceiling of a rational Fraction (zero floats)."""
    num, den = val.numerator, val.denominator
    return -((-num) // den) if num >= 0 else (num // den)


def _ext_gcd(a: int, b: int) -> Tuple[int, int, int]:
    """Return `(g, x, y)` with `g >= 0` and `a*x + b*y == g`."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return (-old_r, -old_s, -old_t)
    return (old_r, old_s, old_t)


def _ceil_div(num: int, den: int) -> int:
    if den < 0:
        num, den = -num, -den
    return -((-num) // den)


def _floor_div(num: int, den: int) -> int:
    if den < 0:
        num, den = -num, -den
    return num // den


def find_affine_collision_counterexample(
    a1: int,
    b1: int,
    a2: int,
    b2: int,
    *,
    lo: int = 0,
    hi: Optional[int] = None,
) -> Optional[Tuple[int, int, int]]:
    """Find a concrete exact integer counterexample `(i, j, idx)` proving non-disjointness.

    Solves `a1 * i + b1 == a2 * j + b2` with `i != j`, `i >= lo`, `j >= lo`
    (and `i < hi`, `j < hi` when `hi is not None`) using exact integer Extended-GCD
    arithmetic (zero floats). Returns `None` iff no colliding pair exists in `[lo, hi)`.
    """
    if hi is not None and hi <= lo + 1:
        return None

    if a1 == 0 and a2 == 0:
        if b1 != b2:
            return None
        return (lo, lo + 1, b1)

    if a1 == 0:
        diff = b1 - b2
        if diff % a2 != 0:
            return None
        j = diff // a2
        if j < lo or (hi is not None and j >= hi):
            return None
        i = lo if j != lo else lo + 1
        if hi is not None and i >= hi:
            return None
        return (i, j, b1)

    if a2 == 0:
        diff = b2 - b1
        if diff % a1 != 0:
            return None
        i = diff // a1
        if i < lo or (hi is not None and i >= hi):
            return None
        j = lo if i != lo else lo + 1
        if hi is not None and j >= hi:
            return None
        return (i, j, b2)

    if a1 == a2 and b1 == b2:
        # Identical injective affine functions only match when i == j.
        return None

    # Solve a1 * i + (-a2) * j = b2 - b1
    c = b2 - b1
    g, x0, y0 = _ext_gcd(a1, -a2)
    if c % g != 0:
        return None

    scale = c // g
    i0 = x0 * scale
    j0 = y0 * scale
    step_i = a2 // g
    step_j = a1 // g

    # Bound parameter t so that i(t) = i0 + step_i * t >= lo (and < hi)
    # and j(t) = j0 + step_j * t >= lo (and < hi).
    t_lo: Optional[int] = None
    t_hi: Optional[int] = None

    def _constrain(base: int, step: int, min_v: int, max_v: Optional[int]) -> bool:
        nonlocal t_lo, t_hi
        if step > 0:
            c_lo = _ceil_div(min_v - base, step)
            t_lo = c_lo if t_lo is None else max(t_lo, c_lo)
            if max_v is not None:
                c_hi = _floor_div(max_v - base, step)
                t_hi = c_hi if t_hi is None else min(t_hi, c_hi)
        elif step < 0:
            c_hi = _floor_div(min_v - base, step)
            t_hi = c_hi if t_hi is None else min(t_hi, c_hi)
            if max_v is not None:
                c_lo = _ceil_div(max_v - base, step)
                t_lo = c_lo if t_lo is None else max(t_lo, c_lo)
        else:
            if base < min_v or (max_v is not None and base > max_v):
                return False
        if t_lo is not None and t_hi is not None and t_lo > t_hi:
            return False
        return True

    max_v = (hi - 1) if hi is not None else None
    if not _constrain(i0, step_i, lo, max_v):
        return None
    if not _constrain(j0, step_j, lo, max_v):
        return None

    # Pick smallest non-diagonal candidate t in [t_lo, t_hi]
    if t_lo is not None:
        cands = [t_lo, t_lo + 1]
    elif t_hi is not None:
        cands = [t_hi, t_hi - 1]
    else:
        cands = [0, 1, -1]

    for t in cands:
        if t_lo is not None and t < t_lo:
            continue
        if t_hi is not None and t > t_hi:
            continue
        iv = i0 + step_i * t
        jv = j0 + step_j * t
        if iv == jv:
            continue
        if iv < lo or jv < lo:
            continue
        if hi is not None and (iv >= hi or jv >= hi):
            continue
        idx_val = a1 * iv + b1
        if idx_val == a2 * jv + b2:
            return (iv, jv, idx_val)
    return None


# ============================================================================
# 2. Cleared-Denominator Integer Certificate Checkers & int64_t Guard
# ============================================================================


def _fits_i64(v: int) -> bool:
    return _I64_MIN <= v <= _I64_MAX


def _mul_i64_ok(a: int, b: int) -> bool:
    return _fits_i64(a) and _fits_i64(b) and _fits_i64(a * b)


def _add_i64_ok(a: int, b: int) -> bool:
    return _fits_i64(a) and _fits_i64(b) and _fits_i64(a + b)


def clear_denominators(vec: Sequence[Fraction]) -> Tuple[int, List[int]]:
    """Return `(D > 0, int_vec)` such that `vec[i] == int_vec[i] / D`."""
    D = 1
    for v in vec:
        D = math.lcm(D, v.denominator)
    int_vec = [int(v * D) for v in vec]
    return D, int_vec


def check_primal_int(
    A: Sequence[Sequence[int]], b: Sequence[int], D: int, x: Sequence[int]
) -> bool:
    """Verify `D > 0`, `x >= 0`, `A x >= D b` in exact arbitrary-precision `int`."""
    if D <= 0:
        return False
    m, k = len(A), len(x)
    if len(b) != m:
        return False
    if any(xj < 0 for xj in x):
        return False
    for i in range(m):
        if len(A[i]) != k:
            return False
        if sum(A[i][j] * x[j] for j in range(k)) < D * b[i]:
            return False
    return True


def check_farkas_int(
    A: Sequence[Sequence[int]], b: Sequence[int], y: Sequence[int]
) -> bool:
    """Verify Farkas witness: `y >= 0`, `y^T A <= 0`, `y^T b > 0`."""
    m = len(A)
    k = len(A[0]) if m > 0 else 0
    if len(b) != m or len(y) != m:
        return False
    if any(yi < 0 for yi in y):
        return False
    for j in range(k):
        if sum(y[i] * A[i][j] for i in range(m)) > 0:
            return False
    return sum(y[i] * b[i] for i in range(m)) > 0


def check_dual_opt_int(
    A: Sequence[Sequence[int]],
    b: Sequence[int],
    c: Sequence[int],
    Dp: int,
    x: Sequence[int],
    Dd: int,
    y: Sequence[int],
) -> bool:
    """Verify Strong-Duality global optimality certificate:
    primal feasible `(Dp, x)`, dual feasible `(Dd, y)`, and zero gap `Dp*(y^T b) == Dd*(c^T x)`.
    """
    if not check_primal_int(A, b, Dp, x):
        return False
    if Dd <= 0 or len(y) != len(A):
        return False
    m, k = len(A), len(c)
    if len(x) != k:
        return False
    if any(yi < 0 for yi in y):
        return False
    for j in range(k):
        if sum(y[i] * A[i][j] for i in range(m)) > Dd * c[j]:
            return False
    yb = sum(y[i] * b[i] for i in range(m))
    cx = sum(c[j] * x[j] for j in range(k))
    return Dp * yb == Dd * cx


def check_unbounded_ray_int(
    A: Sequence[Sequence[int]],
    b: Sequence[int],
    c: Sequence[int],
    Dx: int,
    x: Sequence[int],
    Dd: int,
    d: Sequence[int],
) -> bool:
    """Verify LP unboundedness: feasible `x/Dx` and ray `d/Dd >= 0` with `A d >= 0`, `c^T d < 0`."""
    if not check_primal_int(A, b, Dx, x):
        return False
    if Dd <= 0 or len(d) != len(c):
        return False
    m, k = len(A), len(c)
    if any(dj < 0 for dj in d):
        return False
    for i in range(m):
        if sum(A[i][j] * d[j] for j in range(k)) < 0:
            return False
    return sum(c[j] * d[j] for j in range(k)) < 0


def check_c11_lp_i64_fit(
    A: Sequence[Sequence[int]],
    b: Sequence[int],
    c: Sequence[int],
    Dp: int,
    x: Sequence[int],
    Dd: int,
    y: Sequence[int],
) -> Optional[str]:
    """Verify `ZcAaraLp` and intermediate `zc_aara_check_dual_opt` operations fit `int64_t`.
    Returns `None` if valid, or a diagnostic reason string if overflow would occur.
    """
    m = len(A)
    k = len(c)
    if m > ZC_AARA_MAX_ROWS or k > ZC_AARA_MAX_COLS:
        return None  # Exceeds ZcAaraLp fixed static buffer dims; checked in ZcAaraPoly only
    if not _fits_i64(Dp) or not _fits_i64(Dd):
        return "LP denominator exceeds signed 64-bit int64_t range"
    for row in A:
        for v in row:
            if not _fits_i64(v):
                return "LP matrix entry exceeds signed 64-bit int64_t range"
    for v in b:
        if not _fits_i64(v):
            return "LP RHS entry exceeds signed 64-bit int64_t range"
    for v in c:
        if not _fits_i64(v):
            return "LP objective coefficient exceeds signed 64-bit int64_t range"
    for v in x:
        if not _fits_i64(v):
            return "LP primal certificate entry exceeds signed 64-bit int64_t range"
    for v in y:
        if not _fits_i64(v):
            return "LP dual certificate entry exceeds signed 64-bit int64_t range"

    # Simulate exact intermediate i64 bounds in zc_aara_check_primal / zc_aara_check_dual_opt
    for i in range(m):
        lhs = 0
        for j in range(k):
            if not _mul_i64_ok(A[i][j], x[j]):
                return "int64_t overflow in zc_aara_check_primal product A[i][j]*x[j]"
            prod = A[i][j] * x[j]
            if not _add_i64_ok(lhs, prod):
                return "int64_t overflow in zc_aara_check_primal sum"
            lhs += prod
        if not _mul_i64_ok(Dp, b[i]):
            return "int64_t overflow in zc_aara_check_primal Dp*b[i]"

    for j in range(k):
        yAj = 0
        for i in range(m):
            if not _mul_i64_ok(y[i], A[i][j]):
                return "int64_t overflow in zc_aara_check_dual_opt product y[i]*A[i][j]"
            prod = y[i] * A[i][j]
            if not _add_i64_ok(yAj, prod):
                return "int64_t overflow in zc_aara_check_dual_opt sum"
            yAj += prod
        if not _mul_i64_ok(Dd, c[j]):
            return "int64_t overflow in zc_aara_check_dual_opt Dd*c[j]"

    yb = 0
    for i in range(m):
        if not _mul_i64_ok(y[i], b[i]):
            return "int64_t overflow in zc_aara_check_dual_opt y[i]*b[i]"
        prod = y[i] * b[i]
        if not _add_i64_ok(yb, prod):
            return "int64_t overflow in zc_aara_check_dual_opt yb sum"
        yb += prod

    cx = 0
    for j in range(k):
        if not _mul_i64_ok(c[j], x[j]):
            return "int64_t overflow in zc_aara_check_dual_opt c[j]*x[j]"
        prod = c[j] * x[j]
        if not _add_i64_ok(cx, prod):
            return "int64_t overflow in zc_aara_check_dual_opt cx sum"
        cx += prod

    return None


# ============================================================================
# 3. Exact Rational Phase-I / Phase-II Simplex Solver (Bland's Rule)
# ============================================================================


@dataclass(frozen=True)
class LpResult:
    """Exact rational LP outcome and cleared-denominator integer certificates."""

    status: str  # "OPTIMAL" | "INFEASIBLE" | "UNBOUNDED"
    x_q: Optional[List[Fraction]] = None
    y_q: Optional[List[Fraction]] = None
    d_q: Optional[List[Fraction]] = None
    Dp: Optional[int] = None
    x_int: Optional[List[int]] = None
    Dd: Optional[int] = None
    y_int: Optional[List[int]] = None
    farkas_y_int: Optional[List[int]] = None
    obj_q: Optional[Fraction] = None
    d_int: Optional[List[int]] = None


def _frac_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without Python `/` (`ast.Div`) operator."""
    if b == 0:
        raise ZeroDivisionError("Simplex attempted division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def _pivot(tab: List[List[Fraction]], basis: List[int], pr: int, pc: int) -> None:
    piv = tab[pr][pc]
    if piv == 0:
        raise ZeroDivisionError("Simplex attempted pivot on zero")
    cols = len(tab[0])
    tab[pr] = [_frac_div(v, piv) for v in tab[pr]]
    for r in range(len(tab)):
        if r == pr:
            continue
        fac = tab[r][pc]
        if fac != 0:
            tab[r] = [tab[r][j] - fac * tab[pr][j] for j in range(cols)]
    basis[pr] = pc


def _simplex_min(
    tab: List[List[Fraction]], basis: List[int], num_vars: int
) -> Tuple[str, int]:
    """Minimize objective in last row `tab[-1]` using Bland's anti-cycling rule."""
    m = len(basis)
    max_iters = 50000
    for _ in range(max_iters):
        enter = -1
        for j in range(num_vars):
            if tab[m][j] < 0:
                enter = j
                break
        if enter == -1:
            return ("OPTIMAL", -1)

        leave = -1
        best_ratio: Optional[Fraction] = None
        for i in range(m):
            aij = tab[i][enter]
            if aij > 0:
                ratio = _frac_div(tab[i][num_vars], aij)
                if (
                    leave == -1
                    or best_ratio is None
                    or ratio < best_ratio
                    or (ratio == best_ratio and basis[i] < basis[leave])
                ):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            return ("UNBOUNDED", enter)
        _pivot(tab, basis, leave, enter)
    raise RuntimeError("Exact rational Simplex exceeded iteration limit")


def solve_lp_exact_q(
    A_in: Sequence[Sequence[Union[int, Fraction]]],
    b_in: Sequence[Union[int, Fraction]],
    c_in: Sequence[Union[int, Fraction]],
) -> LpResult:
    """Solve `min c^T x` subject to `A x >= b, x >= 0` in exact `fractions.Fraction`.

    Uses two-phase Simplex with Bland's anti-cycling rule and returns certified
    cleared-denominator integer witnesses:
      - `OPTIMAL`: `(x_q, y_q)` and `(Dp, x_int), (Dd, y_int)`
      - `INFEASIBLE`: Farkas witness `y_q` and `farkas_y_int`
      - `UNBOUNDED`: feasible `x_q` (`Dp, x_int`) and recession ray `d_q` (`Dd, d_int`)
    """
    m = len(A_in)
    k = len(c_in)
    if len(b_in) != m:
        raise ValueError(f"A has {m} rows but b has {len(b_in)} entries")
    for row in A_in:
        if len(row) != k:
            raise ValueError(f"A row length {len(row)} != c length {k}")

    A = [[Fraction(v) for v in row] for row in A_in]
    b = [Fraction(v) for v in b_in]
    c = [Fraction(v) for v in c_in]

    if m == 0:
        for j, cj in enumerate(c):
            if cj < 0:
                x0 = [Fraction(0)] * k
                d_ray = [Fraction(1) if idx == j else Fraction(0) for idx in range(k)]
                Dp, xi = clear_denominators(x0)
                Dd, di = clear_denominators(d_ray)
                return LpResult(
                    status="UNBOUNDED",
                    x_q=x0,
                    y_q=None,
                    d_q=d_ray,
                    Dp=Dp,
                    x_int=xi,
                    Dd=Dd,
                    y_int=None,
                    farkas_y_int=None,
                    obj_q=None,
                    d_int=di,
                )
        x0 = [Fraction(0)] * k
        Dp, xi = clear_denominators(x0)
        return LpResult(
            status="OPTIMAL",
            x_q=x0,
            y_q=[],
            d_q=None,
            Dp=Dp,
            x_int=xi,
            Dd=1,
            y_int=[],
            farkas_y_int=None,
            obj_q=Fraction(0),
            d_int=None,
        )

    # Phase I tableau:
    # Columns: x_0..x_{k-1} (0..k-1), surplus s_0..s_{m-1} (k..k+m-1), artificials a_0..a_{p-1}
    art_rows = [i for i in range(m) if b[i] >= 0]
    p = len(art_rows)
    art_col_of_row: Dict[int, int] = {
        row_i: k + m + idx for idx, row_i in enumerate(art_rows)
    }
    nvars_p1 = k + m + p

    tab: List[List[Fraction]] = [[Fraction(0)] * (nvars_p1 + 1) for _ in range(m + 1)]
    basis: List[int] = [0] * m
    for i in range(m):
        if b[i] >= 0:
            for j in range(k):
                tab[i][j] = A[i][j]
            tab[i][k + i] = Fraction(-1)
            ac = art_col_of_row[i]
            tab[i][ac] = Fraction(1)
            tab[i][nvars_p1] = b[i]
            basis[i] = ac
        else:
            for j in range(k):
                tab[i][j] = -A[i][j]
            tab[i][k + i] = Fraction(1)
            tab[i][nvars_p1] = -b[i]
            basis[i] = k + i

    for idx in range(p):
        tab[m][k + m + idx] = Fraction(1)
    for i in art_rows:
        for j in range(nvars_p1 + 1):
            tab[m][j] -= tab[i][j]

    st1, _ = _simplex_min(tab, basis, nvars_p1)
    assert st1 == "OPTIMAL"
    w_opt = -tab[m][nvars_p1]

    if w_opt > 0:
        y_farkas = [tab[m][k + i] for i in range(m)]
        Dd, y_fk_int = clear_denominators(y_farkas)
        return LpResult(
            status="INFEASIBLE",
            x_q=None,
            y_q=y_farkas,
            d_q=None,
            Dp=None,
            x_int=None,
            Dd=Dd,
            y_int=None,
            farkas_y_int=y_fk_int,
            obj_q=None,
            d_int=None,
        )

    # Drive any degenerate artificial variables out of the basis before Phase II
    for i in range(m):
        if basis[i] >= k + m:
            piv_col = -1
            for j in range(k + m):
                if tab[i][j] != 0:
                    piv_col = j
                    break
            if piv_col != -1:
                _pivot(tab, basis, i, piv_col)

    active_rows = [i for i in range(m) if basis[i] < k + m]
    nvars_p2 = k + m
    tab2: List[List[Fraction]] = []
    basis2: List[int] = []
    for i in active_rows:
        row = tab[i][:nvars_p2] + [tab[i][nvars_p1]]
        tab2.append(row)
        basis2.append(basis[i])

    obj_row = [Fraction(0)] * (nvars_p2 + 1)
    for j in range(k):
        obj_row[j] = c[j]
    for r_idx, bcol in enumerate(basis2):
        cb = c[bcol] if bcol < k else Fraction(0)
        if cb != 0:
            for j in range(nvars_p2 + 1):
                obj_row[j] -= cb * tab2[r_idx][j]
    tab2.append(obj_row)

    st2, enter_col = _simplex_min(tab2, basis2, nvars_p2)
    x_sol = [Fraction(0)] * k
    for r_idx, bcol in enumerate(basis2):
        if bcol < k:
            x_sol[bcol] = tab2[r_idx][nvars_p2]

    if st2 == "UNBOUNDED":
        d_full = [Fraction(0)] * nvars_p2
        d_full[enter_col] = Fraction(1)
        for r_idx, bcol in enumerate(basis2):
            d_full[bcol] = -tab2[r_idx][enter_col]
        d_ray = d_full[:k]
        Dp, xi = clear_denominators(x_sol)
        Dd, di = clear_denominators(d_ray)
        return LpResult(
            status="UNBOUNDED",
            x_q=x_sol,
            y_q=None,
            d_q=d_ray,
            Dp=Dp,
            x_int=xi,
            Dd=Dd,
            y_int=None,
            farkas_y_int=None,
            obj_q=None,
            d_int=di,
        )

    y_dual = [tab2[-1][k + i] for i in range(m)]
    z_opt = -tab2[-1][nvars_p2]
    Dp, xi = clear_denominators(x_sol)
    Dd, yi = clear_denominators(y_dual)
    return LpResult(
        status="OPTIMAL",
        x_q=x_sol,
        y_q=y_dual,
        d_q=None,
        Dp=Dp,
        x_int=xi,
        Dd=Dd,
        y_int=yi,
        farkas_y_int=None,
        obj_q=z_opt,
        d_int=None,
    )


# ============================================================================
# 3b. Asymmetric Multi-Branch Weighted Potential Ranking (Exact Rational LP)
# ============================================================================


@dataclass(frozen=True)
class DecoupledRankingCertificate:
    """Exact integer certificate for Asymmetric Multi-Branch Weighted Potential Ranking.

    Certifies `Phi(x) = sum_i weights[i] * var_names[i]` such that:
      1. `guard(x) => Phi(x) >= lower_bound` (via `guard_mu_int[t] >= 0` on every DNF disjunct `t`),
      2. On EVERY back-edge branch `r`: `Phi(x') - Phi(x) <= branch_deltas_max[r] <= -1`
         (via `branch_nu_int[r] >= 0` Farkas witness).
    """

    var_names: Tuple[str, ...]
    weights: Tuple[int, ...]
    lower_bound: int
    guard_mu_int: Tuple[Tuple[int, ...], ...]
    branch_nu_int: Tuple[Tuple[int, ...], ...]
    branch_deltas_max: Tuple[int, ...]

    def to_json_dict(self) -> Dict[str, Any]:
        return {
            "var_names": list(self.var_names),
            "weights": list(self.weights),
            "lower_bound": self.lower_bound,
            "guard_mu_int": [list(m) for m in self.guard_mu_int],
            "branch_nu_int": [list(n) for n in self.branch_nu_int],
            "branch_deltas_max": list(self.branch_deltas_max),
        }


def _farkas_implies_ge(
    H: Sequence[Sequence[int]],
    h: Sequence[int],
    c: Sequence[int],
    c0: int,
) -> bool:
    """Prove `H x >= h => c^T x + c0 >= 0` in exact rational LP + cleared-denominator int check."""
    k = len(c)
    m = len(H)
    if all(ci == 0 for ci in c):
        if c0 >= 0:
            return True
    if m == 0:
        return all(ci == 0 for ci in c) and c0 >= 0

    A_lp: List[List[int]] = []
    b_lp: List[int] = []
    # H^T lam == c  <=>  H^T lam >= c  and  -H^T lam >= -c
    for i in range(k):
        row_pos = [H[s][i] for s in range(m)]
        row_neg = [-H[s][i] for s in range(m)]
        A_lp.append(row_pos)
        b_lp.append(c[i])
        A_lp.append(row_neg)
        b_lp.append(-c[i])
    # h^T lam >= -c0
    A_lp.append([h[s] for s in range(m)])
    b_lp.append(-c0)
    c_lp = [1] * m

    res = solve_lp_exact_q(A_lp, b_lp, c_lp)
    if res.status != "OPTIMAL" or res.x_q is None:
        return False
    D, lam_int = clear_denominators(res.x_q)
    if D <= 0 or any(v < 0 for v in lam_int):
        return False
    for i in range(k):
        if sum(H[s][i] * lam_int[s] for s in range(m)) != D * c[i]:
            return False
    return sum(h[s] * lam_int[s] for s in range(m)) >= -D * c0


def verify_decoupled_ranking_cert(
    cert: DecoupledRankingCertificate,
    guard_disjuncts: Sequence[Tuple[Sequence[Sequence[int]], Sequence[int]]],
    branch_transitions: Sequence[
        Tuple[
            Sequence[Sequence[int]],
            Sequence[int],
            Sequence[Sequence[int]],
            Sequence[int],
        ]
    ],
) -> bool:
    """Independent exact-integer checker for `DecoupledRankingCertificate` (zero solver trust)."""
    k = len(cert.var_names)
    if k == 0 or len(cert.weights) != k:
        return False
    if not guard_disjuncts or len(cert.guard_mu_int) != len(guard_disjuncts):
        return False
    if not branch_transitions or len(cert.branch_nu_int) != len(branch_transitions):
        return False
    if len(cert.branch_deltas_max) != len(branch_transitions):
        return False

    w = cert.weights
    for t, (G_t, g_t) in enumerate(guard_disjuncts):
        mu_t = cert.guard_mu_int[t]
        if len(G_t) == 0 or len(g_t) != len(G_t) or len(mu_t) != len(G_t):
            return False
        if any(len(row) != k for row in G_t):
            return False
        if any(v < 0 for v in mu_t):
            return False
        for i in range(k):
            if sum(G_t[j][i] * mu_t[j] for j in range(len(G_t))) != w[i]:
                return False
        if sum(g_t[j] * mu_t[j] for j in range(len(G_t))) < cert.lower_bound:
            return False

    for r, (M_r, d_r, H_r, h_r) in enumerate(branch_transitions):
        nu_r = cert.branch_nu_int[r]
        if (
            len(M_r) != k
            or len(d_r) != k
            or len(h_r) != len(H_r)
            or len(nu_r) != len(H_r)
            or any(len(row) != k for row in M_r)
            or any(len(row) != k for row in H_r)
        ):
            return False
        if any(v < 0 for v in nu_r):
            return False
        for i in range(k):
            lhs = sum(
                (M_r[q][i] - (1 if q == i else 0)) * w[q] for q in range(k)
            ) + sum(H_r[s][i] * nu_r[s] for s in range(len(H_r)))
            if lhs != 0:
                return False
        drop_r = sum(h_r[s] * nu_r[s] for s in range(len(H_r))) - sum(
            d_r[i] * w[i] for i in range(k)
        )
        if drop_r < 1:
            return False
        if cert.branch_deltas_max[r] != -drop_r:
            return False

    return True


def synthesize_decoupled_ranking_lp(
    var_names: Sequence[str],
    guard_disjuncts: Sequence[Tuple[Sequence[Sequence[int]], Sequence[int]]],
    branch_transitions: Sequence[
        Tuple[
            Sequence[Sequence[int]],
            Sequence[int],
            Sequence[Sequence[int]],
            Sequence[int],
        ]
    ],
) -> Optional[DecoupledRankingCertificate]:
    """Synthesize exact integer weighted potential `Phi(x) = sum w_i * x_i` via exact rational LP.

    Guarantees:
      - `guard(x) => Phi(x) >= L` across all DNF disjuncts of `guard`, AND
      - `Phi(x') <= Phi(x) - 1` on EVERY back-edge branch `r` of the loop body.
    Returns `None` (strictly fail-closed) whenever ANY branch cannot be certified to decrease.
    """
    k = len(var_names)
    if k == 0 or not guard_disjuncts or not branch_transitions:
        return None
    if any(
        len(G_t) == 0 or len(g_t) != len(G_t) or any(len(row) != k for row in G_t)
        for G_t, g_t in guard_disjuncts
    ):
        return None
    if any(
        len(M_r) != k
        or len(d_r) != k
        or len(h_r) != len(H_r)
        or any(len(row) != k for row in M_r)
        or any(len(row) != k for row in H_r)
        for M_r, d_r, H_r, h_r in branch_transitions
    ):
        return None

    # Layout LP decision vector z >= 0:
    # [mu_0, mu_1, ..., mu_{T-1}, nu_0, nu_1, ..., nu_{R-1}]
    mu_offsets: List[Tuple[int, int]] = []
    cur = 0
    for G_t, _ in guard_disjuncts:
        mu_offsets.append((cur, len(G_t)))
        cur += len(G_t)
    nu_offsets: List[Tuple[int, int]] = []
    for _, _, H_r, _ in branch_transitions:
        nu_offsets.append((cur, len(H_r)))
        cur += len(H_r)
    total_vars = cur
    if total_vars == 0:
        return None

    G0, _ = guard_disjuncts[0]
    mu0_off, mu0_len = mu_offsets[0]

    A_lp: List[List[int]] = []
    b_lp: List[int] = []

    def _add_eq(row: List[int]) -> None:
        A_lp.append(row)
        b_lp.append(0)
        A_lp.append([-v for v in row])
        b_lp.append(0)

    # 1. Consistency across DNF guard disjuncts: G_t^T mu_t == G_0^T mu_0
    for t in range(1, len(guard_disjuncts)):
        G_t, _ = guard_disjuncts[t]
        mut_off, mut_len = mu_offsets[t]
        for i in range(k):
            row = [0] * total_vars
            for j in range(mut_len):
                row[mut_off + j] += G_t[j][i]
            for j in range(mu0_len):
                row[mu0_off + j] -= G0[j][i]
            if any(v != 0 for v in row):
                _add_eq(row)

    # 2. Strict descent on EVERY back-edge branch r:
    #    (M_r - I)^T (G0^T mu0) + H_r^T nu_r == 0
    #    h_r^T nu_r - d_r^T (G0^T mu0) >= 1
    for r, (M_r, d_r, H_r, h_r) in enumerate(branch_transitions):
        nur_off, nur_len = nu_offsets[r]
        for i in range(k):
            row = [0] * total_vars
            for j in range(mu0_len):
                coeff_j = sum(
                    (M_r[q][i] - (1 if q == i else 0)) * G0[j][q]
                    for q in range(k)
                )
                row[mu0_off + j] += coeff_j
            for s in range(nur_len):
                row[nur_off + s] += H_r[s][i]
            if any(v != 0 for v in row):
                _add_eq(row)

        drop_row = [0] * total_vars
        for j in range(mu0_len):
            drop_row[mu0_off + j] -= sum(d_r[i] * G0[j][i] for i in range(k))
        for s in range(nur_len):
            drop_row[nur_off + s] += h_r[s]
        A_lp.append(drop_row)
        b_lp.append(1)

    c_lp = [1] * total_vars
    res = solve_lp_exact_q(A_lp, b_lp, c_lp)
    if res.status != "OPTIMAL" or res.x_q is None:
        return None

    D, z_int = clear_denominators(res.x_q)
    if D <= 0 or any(v < 0 for v in z_int):
        return None

    # Reduce by overall gcd when all strict drops remain >= 1
    g_all = 0
    for v in z_int:
        g_all = math.gcd(g_all, v)
    if g_all > 1:
        cand_z = [v // g_all for v in z_int]
        cand_mu0 = cand_z[mu0_off : mu0_off + mu0_len]
        cand_w = [
            sum(G0[j][i] * cand_mu0[j] for j in range(mu0_len))
            for i in range(k)
        ]
        ok_red = True
        for r, (_, d_r, _, h_r) in enumerate(branch_transitions):
            nur_off, nur_len = nu_offsets[r]
            cand_nu = cand_z[nur_off : nur_off + nur_len]
            drop_r = sum(h_r[s] * cand_nu[s] for s in range(nur_len)) - sum(
                d_r[i] * cand_w[i] for i in range(k)
            )
            if drop_r < 1:
                ok_red = False
                break
        if ok_red:
            z_int = cand_z

    mu_ints = tuple(
        tuple(z_int[off : off + ln]) for off, ln in mu_offsets
    )
    nu_ints = tuple(
        tuple(z_int[off : off + ln]) for off, ln in nu_offsets
    )
    w_int = tuple(
        sum(G0[j][i] * mu_ints[0][j] for j in range(mu0_len))
        for i in range(k)
    )
    L_int = min(
        sum(g_t[j] * mu_ints[t][j] for j in range(len(g_t)))
        for t, (_, g_t) in enumerate(guard_disjuncts)
    )
    deltas_max: List[int] = []
    for r, (_, d_r, _, h_r) in enumerate(branch_transitions):
        drop_r = sum(h_r[s] * nu_ints[r][s] for s in range(len(h_r))) - sum(
            d_r[i] * w_int[i] for i in range(k)
        )
        deltas_max.append(-drop_r)

    cert = DecoupledRankingCertificate(
        var_names=tuple(var_names),
        weights=w_int,
        lower_bound=L_int,
        guard_mu_int=mu_ints,
        branch_nu_int=nu_ints,
        branch_deltas_max=tuple(deltas_max),
    )
    if not verify_decoupled_ranking_cert(cert, guard_disjuncts, branch_transitions):
        return None
    return cert


# ============================================================================
# 4. Public AARA Certificate Report Dataclasses
# ============================================================================


@dataclass(frozen=True)
class FnAaraCertificate:
    """Static AARA stack/region potential certificate for a single ZcLang function."""

    fn_name: str
    size_param: Optional[str]
    degree: int
    coeffs_q: Dict[str, Fraction]
    denom: int
    coeffs_int: Dict[str, int]
    hwm_bytes_const: int
    hwm_expr_desc: str
    budget_bytes: Optional[int]
    lp_status: str
    dual_verified: bool
    aara_lp_rows: int
    aara_lp_cols: int
    lp_matrix_int: Optional[Dict[str, Any]]
    max_depth_cert: Optional[str] = None
    decoupled_rankings: Tuple[Dict[str, Any], ...] = ()
    walk_slices: Tuple[str, ...] = ()  # recursion bounded at run time by these lengths

    def to_json_dict(self) -> Dict[str, Any]:
        out: Dict[str, Any] = {
            "fn_name": self.fn_name,
            "size_param": self.size_param,
            "degree": self.degree,
            "coeffs_q": {k: str(v) for k, v in self.coeffs_q.items()},
            "denom": self.denom,
            "coeffs_int": dict(self.coeffs_int),
            "hwm_bytes_const": self.hwm_bytes_const,
            "hwm_expr_desc": self.hwm_expr_desc,
            "budget_bytes": self.budget_bytes,
            "lp_status": self.lp_status,
            "dual_verified": self.dual_verified,
            "aara_lp_rows": self.aara_lp_rows,
            "aara_lp_cols": self.aara_lp_cols,
            "lp_matrix_int": self.lp_matrix_int,
        }
        if self.max_depth_cert is not None:
            out["max_depth_cert"] = self.max_depth_cert
        if self.decoupled_rankings:
            out["decoupled_rankings"] = list(self.decoupled_rankings)
        return out


@dataclass(frozen=True)
class AaraCertificateReport:
    """Program-wide AARA stack-bound verification report consumed by M4 & `--dump-analysis`."""

    functions: Dict[str, FnAaraCertificate]
    warnings: Tuple[Diagnostic, ...] = ()

    def to_json_dict(self) -> Dict[str, Any]:
        return {
            "functions": {
                name: cert.to_json_dict() for name, cert in self.functions.items()
            }
        }


# ============================================================================
# 5. Symbolic Polynomial & Trace Monoid Representation
# ============================================================================


@dataclass(frozen=True)
class _SymPoly:
    """Exact nonnegative linear combination over `{1, H(n), B(n), C(n,1), C(n,2), ...}`.

    `c_H`, `c_B` track logarithmic basis terms.
    `binom[k]` tracks coefficient of `C(n, k)` for `k >= 0` (`k=0` is constant `1`, `k=1` is `n`).
    `is_exact_const` is True iff only `k=0` can be nonzero.
    """

    binom: Tuple[int, ...] = (0,)
    c_H: int = 0
    c_B: int = 0

    @staticmethod
    def zero() -> "_SymPoly":
        return _SymPoly((0,), 0, 0)

    @staticmethod
    def const(v: int) -> "_SymPoly":
        return _SymPoly((v,), 0, 0)

    @staticmethod
    def var_n(scale: int = 1) -> "_SymPoly":
        return _SymPoly((0, scale), 0, 0)

    @staticmethod
    def term_H(scale: int = 1) -> "_SymPoly":
        return _SymPoly((0,), scale, 0)

    @staticmethod
    def term_B(scale: int = 1) -> "_SymPoly":
        return _SymPoly((0,), 0, scale)

    @staticmethod
    def from_power_coeffs(power: Sequence[int]) -> "_SymPoly":
        """Convert `sum_{k=0}^m power[k] * n^k` to exact Newton binomial basis."""
        m = len(power) - 1
        while m > 0 and power[m] == 0:
            m -= 1
        if m == 0:
            return _SymPoly.const(power[0] if power else 0)
        vals = [
            sum(power[k] * (n ** k) for k in range(m + 1)) for n in range(m + 1)
        ]
        binom_c: List[int] = []
        cur = vals
        for _ in range(m + 1):
            binom_c.append(cur[0])
            cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
        while len(binom_c) > 1 and binom_c[-1] == 0:
            binom_c.pop()
        return _SymPoly(tuple(binom_c), 0, 0)

    def max_binom_deg(self) -> int:
        for k in range(len(self.binom) - 1, 0, -1):
            if self.binom[k] != 0:
                return k
        return 0

    def is_zero(self) -> bool:
        return self.c_H == 0 and self.c_B == 0 and all(v == 0 for v in self.binom)

    def is_const(self) -> bool:
        return self.c_H == 0 and self.c_B == 0 and self.max_binom_deg() == 0

    def const_val(self) -> Optional[int]:
        if self.is_const():
            return self.binom[0] if self.binom else 0
        return None

    def __add__(self, other: "_SymPoly") -> "_SymPoly":
        nlen = max(len(self.binom), len(other.binom))
        b = []
        for k in range(nlen):
            v1 = self.binom[k] if k < len(self.binom) else 0
            v2 = other.binom[k] if k < len(other.binom) else 0
            b.append(v1 + v2)
        while len(b) > 1 and b[-1] == 0:
            b.pop()
        return _SymPoly(tuple(b), self.c_H + other.c_H, self.c_B + other.c_B)

    def scale(self, factor: int) -> "_SymPoly":
        if factor == 0:
            return _SymPoly.zero()
        b = tuple(v * factor for v in self.binom)
        return _SymPoly(b, self.c_H * factor, self.c_B * factor)

    def dominates(self, other: "_SymPoly") -> bool:
        """True if `self >= other` coefficient-wise."""
        if self.c_H < other.c_H or self.c_B < other.c_B:
            return False
        nlen = max(len(self.binom), len(other.binom))
        for k in range(nlen):
            v1 = self.binom[k] if k < len(self.binom) else 0
            v2 = other.binom[k] if k < len(other.binom) else 0
            if v1 < v2:
                return False
        return True

    def upper_bound(self, other: "_SymPoly") -> "_SymPoly":
        """Coefficient-wise max (sound upper bound since every basis term is >= 0 for n >= 0)."""
        nlen = max(len(self.binom), len(other.binom))
        b = []
        for k in range(nlen):
            v1 = self.binom[k] if k < len(self.binom) else 0
            v2 = other.binom[k] if k < len(other.binom) else 0
            b.append(v1 if v1 >= v2 else v2)
        while len(b) > 1 and b[-1] == 0:
            b.pop()
        return _SymPoly(
            tuple(b),
            self.c_H if self.c_H >= other.c_H else other.c_H,
            self.c_B if self.c_B >= other.c_B else other.c_B,
        )

    def sum_0_to_n_minus_1(self) -> "_SymPoly":
        """Exact/sound Hockey-Stick summation `sum_{i=0}^{n-1} self(i)`."""
        # sum_{i=0}^{n-1} C(i, k) = C(n, k + 1), sum_{i=0}^{n-1} H(i) = B(n),
        # and B(i) <= C(i, 2) => sum_{i=0}^{n-1} B(i) <= C(n, 3).
        new_b = [0] + list(self.binom)
        res = _SymPoly(tuple(new_b), 0, self.c_H)
        if self.c_B != 0:
            res = res + _SymPoly((0, 0, 0, self.c_B), 0, 0)
        return res

    def mul_poly(self, other: "_SymPoly") -> "_SymPoly":
        """Multiply two polynomial `_SymPoly` values (converts via power basis)."""
        if self.is_zero() or other.is_zero():
            return _SymPoly.zero()
        c1 = self.const_val()
        if c1 is not None:
            return other.scale(c1)
        c2 = other.const_val()
        if c2 is not None:
            return self.scale(c2)
        if self.c_H == 0 and self.c_B == 0 and other.c_H == 0 and other.c_B == 0:
            d1 = self.max_binom_deg()
            d2 = other.max_binom_deg()
            dtot = d1 + d2
            vals = []
            for n in range(dtot + 1):
                v1 = sum(self.binom[k] * math.comb(n, k) for k in range(len(self.binom)))
                v2 = sum(other.binom[k] * math.comb(n, k) for k in range(len(other.binom)))
                vals.append(v1 * v2)
            binom_c: List[int] = []
            cur = vals
            for _ in range(dtot + 1):
                binom_c.append(cur[0])
                cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
            while len(binom_c) > 1 and binom_c[-1] == 0:
                binom_c.pop()
            return _SymPoly(tuple(binom_c), 0, 0)
        # Fallback if log terms multiplied by polynomial
        # H(n) <= n, B(n) <= n^2 -> convert to dominating polynomial before multiplying
        p1 = _SymPoly(
            self.binom, 0, 0
        ) + _SymPoly((0, self.c_H, 2 * self.c_B), 0, 0)
        p2 = _SymPoly(
            other.binom, 0, 0
        ) + _SymPoly((0, other.c_H, 2 * other.c_B), 0, 0)
        return p1.mul_poly(p2)


def _dedup_polys(polys: Sequence[_SymPoly]) -> Tuple[_SymPoly, ...]:
    """Prune dominated `_SymPoly` entries to keep constraint sets compact."""
    kept: List[_SymPoly] = []
    for p in polys:
        if any(q.dominates(p) for q in kept):
            continue
        kept = [q for q in kept if not p.dominates(q)]
        kept.append(p)
    return tuple(kept) if kept else (_SymPoly.zero(),)


@dataclass(frozen=True)
class _SymTrace:
    """Trace monoid lifted over sets of symbolic HWM & net demand vectors."""

    hwm_reqs: Tuple[_SymPoly, ...]
    net_vecs: Tuple[_SymPoly, ...]

    @staticmethod
    def empty() -> "_SymTrace":
        z = _SymPoly.zero()
        return _SymTrace((z,), (z,))

    @staticmethod
    def alloc(p: _SymPoly) -> "_SymTrace":
        return _SymTrace((p,), (p,))

    @staticmethod
    def scoped(k: _SymPoly, body: "_SymTrace", *, reclaim_body_net: bool = False) -> "_SymTrace":
        hwms = _dedup_polys([k + h for h in body.hwm_reqs])
        if reclaim_body_net:
            return _SymTrace(hwms, (_SymPoly.zero(),))
        return _SymTrace(hwms, body.net_vecs)

    def seq(self, other: "_SymTrace") -> "_SymTrace":
        hwms = list(self.hwm_reqs)
        for n1 in self.net_vecs:
            for h2 in other.hwm_reqs:
                hwms.append(n1 + h2)
        nets = [n1 + n2 for n1 in self.net_vecs for n2 in other.net_vecs]
        return _SymTrace(_dedup_polys(hwms), _dedup_polys(nets))

    def branch(self, other: "_SymTrace") -> "_SymTrace":
        return _SymTrace(
            _dedup_polys(list(self.hwm_reqs) + list(other.hwm_reqs)),
            _dedup_polys(list(self.net_vecs) + list(other.net_vecs)),
        )

    def parallel(self, other: "_SymTrace") -> "_SymTrace":
        hwms = [h1 + h2 for h1 in self.hwm_reqs for h2 in other.hwm_reqs]
        nets = [n1 + n2 for n1 in self.net_vecs for n2 in other.net_vecs]
        return _SymTrace(_dedup_polys(hwms), _dedup_polys(nets))


# Symbolic integer value classification for loop/recursion decrease tracking
@dataclass(frozen=True)
class _IntRelation:
    kind: str  # "const" | "upper_bound" | "param_n" | "n_minus_const" | "n_plus_const" | "n_half_floor" | "n_half_ceil" | "poly" | "subterm" | "unknown"
    val: int = 0
    poly: Optional[_SymPoly] = None
    root_param: Optional[str] = None


@dataclass(frozen=True)
class _RecCallRecord:
    callee: str
    arg_rels: Tuple[_IntRelation, ...]
    frame_overhead: _SymPoly
    local_net_before: _SymPoly
    is_in_halving_guard: bool
    span: SourceSpan
    arg_exprs: Tuple[Expr, ...] = ()
    active_guards: Tuple[Tuple[str, str, str], ...] = ()
    active_midpoints: Tuple[Tuple[str, str, str], ...] = ()
    active_var_offsets: Tuple[Tuple[str, str, int], ...] = ()
    active_pos_vars: Tuple[str, ...] = ()


@dataclass
class _FnAnalysisData:
    fn_name: str
    size_param: Optional[str]
    size_param_idx: Optional[int]
    size_param_kind: str  # "none" | "int" | "vararray" | "structural"
    degree: int
    budget_bytes: Optional[int]
    trace: _SymTrace
    rec_calls: List[_RecCallRecord]
    has_base_case: bool
    unbounded_loop_span: Optional[SourceSpan]
    unbounded_loop_cost: _SymPoly
    unbounded_loop_reason: Optional[str]
    negative_vararray_cap_span: Optional[SourceSpan]
    invalid_poly_span: Optional[SourceSpan]
    unbounded_loop_expr: Optional[str] = None
    unbounded_loop_fix: Optional[str] = None
    invalid_poly_expr: Optional[str] = None
    invalid_poly_kind: Optional[str] = None
    negative_vararray_cap_expr: Optional[str] = None
    diff_variant_desc: Optional[str] = None
    max_depth_cert: Optional[str] = None
    decoupled_rankings: Tuple[Dict[str, Any], ...] = ()
    walk_slices: Tuple[str, ...] = ()


def _format_expr_short(expr: Expr) -> str:
    """Render an AST expression into a concise human-readable snippet for diagnostics."""
    if isinstance(expr, IdentExpr):
        return expr.name
    if isinstance(expr, LitExpr):
        if expr.kind == "bool":
            return "true" if expr.value else "false"
        if expr.kind == "str":
            return f'"{expr.value}"'
        return str(expr.value)
    if isinstance(expr, UnaryExpr):
        op = f"{expr.op} " if expr.op == "not" else expr.op
        return f"{op}{_format_expr_short(expr.operand)}"
    if isinstance(expr, BinExpr):
        return f"{_format_expr_short(expr.left)} {expr.op} {_format_expr_short(expr.right)}"
    if isinstance(expr, CastExpr):
        return f"{_format_expr_short(expr.expr)}"
    if isinstance(expr, FieldExpr):
        return f"{_format_expr_short(expr.target)}.{expr.field}"
    if isinstance(expr, TupleIndexExpr):
        return f"{_format_expr_short(expr.target)}.{expr.index}"
    if isinstance(expr, IndexExpr):
        return f"{_format_expr_short(expr.target)}[{_format_expr_short(expr.index)}]"
    if isinstance(expr, CallExpr):
        callee_s = _format_expr_short(expr.callee)
        args_s = ", ".join(_format_expr_short(a) for a in expr.args)
        return f"{callee_s}({args_s})"
    if isinstance(expr, PathExpr):
        return f"{expr.enum_name}::{expr.variant}"
    if isinstance(expr, ChainedCmpExpr):
        parts = [_format_expr_short(expr.operands[0])]
        for op, opnd in zip(expr.ops, expr.operands[1:]):
            parts.append(f"{op} {_format_expr_short(opnd)}")
        return " ".join(parts)
    return "<expr>"


# ============================================================================
# 6. Attribute & Static Call-Graph Helpers
# ============================================================================


def _parse_aara_attrs(
    fdef: FnDef, param_names: Set[str]
) -> Tuple[int, Optional[str], Optional[int]]:
    """Parse `#[aara(deg = <int>, n = <ident>, budget = <int>)]` attributes."""
    deg = _DEFAULT_DEGREE
    size_param: Optional[str] = None
    budget: Optional[int] = None

    for attr in fdef.attrs:
        if attr.name != "aara":
            continue
        for arg in attr.args:
            if arg.key == "deg":
                if not isinstance(arg.value, int):
                    raise ZcError.single(
                        code="E5001",
                        message=f"#[aara(deg = ...)] in `{fdef.name}` requires an integer degree",
                        span=arg.span,
                    )
                if arg.value < 0 or arg.value > ZC_AARA_MAX_DEG:
                    raise ZcError.single(
                        code="E5003",
                        message=f"#[aara(deg = {arg.value})] in `{fdef.name}` outside supported range 0..{ZC_AARA_MAX_DEG}",
                        span=arg.span,
                    )
                deg = arg.value
            elif arg.key == "n":
                if not isinstance(arg.value, str):
                    raise ZcError.single(
                        code="E5001",
                        message=f"#[aara(n = ...)] in `{fdef.name}` requires a parameter identifier",
                        span=arg.span,
                    )
                if arg.value not in param_names:
                    raise ZcError.single(
                        code="E5001",
                        message=f"#[aara(n = {arg.value})] references unknown parameter `{arg.value}` in `{fdef.name}`",
                        span=arg.span,
                    )
                size_param = arg.value
            elif arg.key == "budget":
                if not isinstance(arg.value, int):
                    raise ZcError.single(
                        code="E5001",
                        message=f"#[aara(budget = ...)] in `{fdef.name}` requires an integer byte budget",
                        span=arg.span,
                    )
                if arg.value < 0:
                    raise ZcError.single(
                        code="E5001",
                        message=f"#[aara(budget = {arg.value})] in `{fdef.name}` cannot be negative",
                        span=arg.span,
                    )
                if not _fits_i64(arg.value):
                    raise ZcError.single(
                        code="E5003",
                        message=f"#[aara(budget = {arg.value})] in `{fdef.name}` overflows signed 64-bit integer",
                        span=arg.span,
                    )
                budget = arg.value
            else:
                raise ZcError.single(
                    code="E5001",
                    message=f"unknown #[aara(...)] attribute key `{arg.key or arg.value}` on `{fdef.name}`",
                    span=arg.span,
                )
    return deg, size_param, budget


_FUEL_STACK_LIMIT_BYTES = 8 * 1024 * 1024  # the default main thread stack


def _nodes(node: Any) -> Iterator[Any]:
    """Every AST node below `node`, itself included."""
    stack = [node]
    while stack:
        n = stack.pop()
        if isinstance(n, (list, tuple)):
            stack.extend(n)
        elif is_dataclass(n) and not isinstance(n, (type, SourceSpan)):
            yield n
            stack.extend(getattr(n, f.name) for f in fields(n) if f.name != "span")


def _fuel_depth(prog: Program, tc: TypeCheckResult, fn_defs: Dict[str, FnDef], scc: Set[str]) -> Optional[int]:
    """The largest fuel the group can be entered with, if fuel bounds its depth, else None.

    Every member names an unsigned parameter in `#[aara(n = p)]` that it never rebinds,
    returns on `p == 0` before it can call the group, and passes `p - 1` on every call
    into the group. Everyone else passes a literal, and nobody takes a member as a value.
    """
    fuel: Dict[str, Tuple[str, int]] = {}
    for name in scc:
        fdef, info = fn_defs[name], tc.fns[name]
        _, param, budget = _parse_aara_attrs(fdef, {p.name for p in info.params})
        if param is None or budget is not None or fdef.is_pub or fdef.extern_abi is not None:
            return None
        idx = next(i for i, p in enumerate(info.params) if p.name == param)
        decl = fdef.params[idx]
        if decl.is_mut or decl.by_ref or not is_unsigned_int_type(info.params[idx].ty):
            return None
        fuel[name] = (param, idx)

    def _int_lit(e: Expr) -> Optional[int]:
        while isinstance(e, CastExpr):
            e = e.expr
        return e.value if isinstance(e, LitExpr) and e.kind == "int" else None

    def _member(call: CallExpr) -> Optional[str]:
        ct = tc.call_targets.get(id(call))
        return ct.name if ct is not None and ct.kind == "fn" and ct.name in scc else None

    callees: Set[int] = set()
    for node in _nodes(prog.items):
        if isinstance(node, CallExpr) and _member(node) is not None:
            callees.add(id(node.callee))
    if any(isinstance(n, IdentExpr) and n.name in scc and id(n) not in callees for n in _nodes(prog.items)):
        return None

    inner: Set[int] = set()
    for name in scc:
        param = fuel[name][0]
        body = fn_defs[name].body
        for node in _nodes(body):
            if isinstance(node, (ClosureExpr, ParallelExpr, ParReduceExpr, ParForStmt)):
                return None
            if isinstance(node, AssignStmt) and isinstance(node.target, IdentExpr) and node.target.name == param:
                return None
            if not isinstance(node, IdentExpr) and any(
                getattr(node, f.name) == param for f in fields(node) if f.name in ("name", "var")
            ):
                return None  # a second binding of the fuel's name
            target = _member(node) if isinstance(node, CallExpr) else None
            if target is not None:
                inner.add(id(node))
                idx = fuel[target][1]
                arg = node.args[idx] if idx < len(node.args) else None
                if not (
                    isinstance(arg, BinExpr)
                    and arg.op == "-"
                    and isinstance(arg.left, IdentExpr)
                    and arg.left.name == param
                    and _int_lit(arg.right) == 1
                ):
                    return None
        guarded = False
        for st in body.stmts:
            guard = st.expr if isinstance(st, ExprStmt) else None
            if isinstance(guard, IfExpr):
                cond = guard.cond
                if (
                    not guard.cond_inits
                    and isinstance(cond, BinExpr)
                    and cond.op == "=="
                    and isinstance(cond.left, IdentExpr)
                    and cond.left.name == param
                    and _int_lit(cond.right) == 0
                    and any(isinstance(s, ReturnStmt) for s in guard.then_block.stmts)
                ):
                    guarded = True
                    break
            if any(isinstance(n, CallExpr) and _member(n) is not None for n in _nodes(st)):
                break
        if not guarded:
            return None

    depth = 0
    for node in _nodes(prog.items):
        if isinstance(node, CallExpr) and id(node) not in inner:
            target = _member(node)
            if target is not None:
                idx = fuel[target][1]
                value = _int_lit(node.args[idx]) if idx < len(node.args) else None
                if value is None or value < 0:
                    return None
                depth = max(depth, value)
    return depth


def _compute_call_order(
    prog: Program, tc: TypeCheckResult
) -> Tuple[List[str], Dict[str, Set[str]], List[Set[str]]]:
    """Compute bottom-up topological order of functions and Tarjan SCCs."""
    fn_names: List[str] = []
    for item in prog.items:
        if isinstance(item, FnDef):
            fn_names.append(item.name)
        elif isinstance(item, ImplBlock):
            for m in item.methods:
                if m.name in tc.fns:
                    fn_names.append(m.name)
    fn_set = set(fn_names)
    adj: Dict[str, Set[str]] = {n: set() for n in fn_names}

    def _scan_expr(cur_fn: str, expr: Optional[Expr]) -> None:
        if expr is None:
            return
        if isinstance(expr, CallExpr):
            ct = tc.call_targets.get(id(expr))
            if ct is not None and ct.kind in ("run_phases", "run_until_idle"):
                for call in tc.run_phases_calls[id(expr)].calls:
                    _scan_expr(cur_fn, call)
                return
            if ct is not None and ct.kind == "fn" and ct.name in fn_set:
                adj[cur_fn].add(ct.name)
            elif isinstance(expr.callee, IdentExpr) and expr.callee.name in fn_set:
                adj[cur_fn].add(expr.callee.name)
            _scan_expr(cur_fn, expr.callee)
            for a in expr.args:
                _scan_expr(cur_fn, a)
        elif isinstance(expr, StructLitExpr):
            for _, fe in expr.fields:
                _scan_expr(cur_fn, fe)
        elif isinstance(expr, TryExpr):
            _scan_expr(cur_fn, expr.expr)
        elif isinstance(expr, Block):
            for st in expr.stmts:
                _scan_stmt(cur_fn, st)
            _scan_expr(cur_fn, expr.tail_expr)
        elif isinstance(expr, RegionExpr):
            _scan_expr(cur_fn, expr.body)
        elif isinstance(expr, IfExpr):
            _scan_expr(cur_fn, expr.cond)
            _scan_expr(cur_fn, expr.then_block)
            _scan_expr(cur_fn, expr.else_branch)
        elif isinstance(expr, MatchExpr):
            _scan_expr(cur_fn, expr.scrutinee)
            for arm in expr.arms:
                _scan_expr(cur_fn, arm.body)
        elif isinstance(expr, ParallelExpr):
            _scan_expr(cur_fn, expr.left)
            _scan_expr(cur_fn, expr.right)
            _scan_expr(cur_fn, expr.shared)
        elif isinstance(expr, ParReduceExpr):
            _scan_expr(cur_fn, expr.start)
            _scan_expr(cur_fn, expr.end)
            _scan_expr(cur_fn, expr.body)
        elif isinstance(expr, ClosureExpr):
            _scan_expr(cur_fn, expr.body)
        elif isinstance(expr, BinExpr):
            _scan_expr(cur_fn, expr.left)
            _scan_expr(cur_fn, expr.right)
        elif isinstance(expr, UnaryExpr):
            _scan_expr(cur_fn, expr.operand)
        elif isinstance(expr, IndexExpr):
            _scan_expr(cur_fn, expr.target)
            _scan_expr(cur_fn, expr.index)
        elif isinstance(expr, SubSliceExpr):
            _scan_expr(cur_fn, expr.target)
            _scan_expr(cur_fn, expr.start)
            _scan_expr(cur_fn, expr.end)
        elif isinstance(expr, (FieldExpr, TupleIndexExpr, CastExpr)):
            _scan_expr(cur_fn, getattr(expr, "target", getattr(expr, "expr", None)))
        elif isinstance(expr, VarArrayNewExpr):
            _scan_expr(cur_fn, expr.cap)
        elif isinstance(expr, (VarArrayLitExpr, ArrayLitExpr, TupleExpr)):
            for e in expr.elems:
                _scan_expr(cur_fn, e)
        elif isinstance(expr, ArrayRepeatExpr):
            _scan_expr(cur_fn, expr.value)
        elif isinstance(expr, ArrayFillExpr):
            for pe in expr.prefix:
                _scan_expr(cur_fn, pe)
            for ent in expr.entries:
                _scan_expr(cur_fn, ent.start)
                _scan_expr(cur_fn, ent.end)
                _scan_expr(cur_fn, ent.value)
            _scan_expr(cur_fn, expr.fill)
        elif isinstance(expr, RangeExpr):
            _scan_expr(cur_fn, expr.start)
            _scan_expr(cur_fn, expr.end)
        elif isinstance(expr, ChanNewExpr):
            _scan_expr(cur_fn, expr.producers)
            _scan_expr(cur_fn, expr.cap)

    def _scan_stmt(cur_fn: str, st: Stmt) -> None:
        if isinstance(st, LetStmt):
            if st.init is not None:
                _scan_expr(cur_fn, st.init)
        elif isinstance(st, BlockYieldStmt):
            _scan_expr(cur_fn, st.value)
        elif isinstance(st, AssignStmt):
            _scan_expr(cur_fn, st.target)
            _scan_expr(cur_fn, st.value)
        elif isinstance(st, WhileStmt):
            _scan_expr(cur_fn, st.cond)
            _scan_expr(cur_fn, st.body)
        elif isinstance(st, (ForStmt, ParForStmt)):
            _scan_expr(cur_fn, st.start)
            _scan_expr(cur_fn, st.end)
            _scan_expr(cur_fn, st.body)
        elif isinstance(st, ReturnStmt):
            _scan_expr(cur_fn, st.value)
        elif isinstance(st, ExprStmt):
            _scan_expr(cur_fn, st.expr)

    for item in prog.items:
        if isinstance(item, FnDef):
            _scan_expr(item.name, item.body)
        elif isinstance(item, ImplBlock):
            for m in item.methods:
                if m.name in fn_set:
                    _scan_expr(m.name, m.body)

    # Tarjan SCCs in topological order (callees first)
    index_counter = 0
    indices: Dict[str, int] = {}
    lowlink: Dict[str, int] = {}
    stack: List[str] = []
    on_stack: Set[str] = set()
    sccs: List[Set[str]] = []

    def strongconnect(v: str) -> None:
        nonlocal index_counter
        indices[v] = index_counter
        lowlink[v] = index_counter
        index_counter += 1
        stack.append(v)
        on_stack.add(v)
        for w in sorted(adj[v]):
            if w not in indices:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            scc: Set[str] = set()
            while True:
                w = stack.pop()
                on_stack.remove(w)
                scc.add(w)
                if w == v:
                    break
            sccs.append(scc)

    for fn in fn_names:
        if fn not in indices:
            strongconnect(fn)

    ordered: List[str] = []
    for scc in sccs:
        ordered.extend(sorted(scc))
    return ordered, adj, sccs


# ============================================================================
# 7. Per-Function Static Analyzer & LP Constraint Generator
# ============================================================================


class _AaraVerifier:
    """Analyzes functions bottom-up, synthesizes exact rational bounds, or proves infeasibility."""

    def __init__(
        self,
        prog: Program,
        tc: TypeCheckResult,
        qr: QttRegionReport,
        elided_let_ids: Optional[Set[int]] = None,
        static_memory_asked: bool = False,
    ) -> None:
        self.static_memory_asked = static_memory_asked
        self.prog = prog
        self.tc = tc
        self.qr = qr
        self.elided_let_ids: Set[int] = set(elided_let_ids) if elided_let_ids else set()
        self._proved_clauses: Optional[Set[int]] = None
        # Members of the mutually recursive group under analysis: their frames are counted apart.
        self.fuel_scc: FrozenSet[str] = frozenset()
        self.fuel_live: List[_SymPoly] = []
        # Loops accepted without a termination argument, one warning per source span.
        self.unended_loops: Dict[SourceSpan, Diagnostic] = {}
        self.fn_defs: Dict[str, FnDef] = {}
        for item in prog.items:
            if isinstance(item, FnDef):
                self.fn_defs[item.name] = item
            elif isinstance(item, ImplBlock):
                for m in item.methods:
                    if m.name in tc.fns:
                        self.fn_defs[m.name] = m
        self.certs: Dict[str, FnAaraCertificate] = {}
        self.call_const_max: Dict[str, int] = {}
        self.call_has_unbounded: Set[str] = set()
        self.fn_return_net_bytes: Dict[str, _SymPoly] = {}
        self.fn_size_params: Dict[str, Tuple[Optional[str], Optional[int], str]] = {}

    def verify_all(self) -> AaraCertificateReport:
        ordered, adj, sccs = _compute_call_order(self.prog, self.tc)

        # Mutual recursion is accepted only when a fuel parameter bounds its depth.
        fuel_depths: Dict[str, int] = {}
        for scc in sccs:
            if len(scc) >= 2:
                depth = _fuel_depth(self.prog, self.tc, self.fn_defs, scc)
                if depth is None:
                    self._reject_mutual_recursion(scc)
                fuel_depths.update(dict.fromkeys(scc, depth))

        # Infer/parse size params and record constant call-site arguments
        for fn_name, fdef in self.fn_defs.items():
            self.fn_size_params[fn_name] = self._infer_size_param(fdef)
        self._collect_call_site_sizes()

        # Analyze in bottom-up order (callees before callers)
        for scc in sccs:
            if any(name in fuel_depths for name in scc):
                self._solve_fuel_scc(scc, fuel_depths[next(iter(scc))])
                continue
            for fn_name in scc:
                self.certs[fn_name] = self._analyze_and_solve_fn(self.fn_defs[fn_name])

        # Preserve original program declaration order in final dict
        in_order: Dict[str, FnAaraCertificate] = {}
        for item in self.prog.items:
            if isinstance(item, FnDef):
                in_order[item.name] = self.certs[item.name]
        return AaraCertificateReport(functions=in_order, warnings=tuple(self.unended_loops.values()))

    def _reject_mutual_recursion(self, scc: Set[str]) -> None:
        names = ", ".join(sorted(scc))
        raise ZcError.single(
            code="E5001",
            message=(
                f"mutually recursive function group {{{names}}} cannot be statically "
                f"stack-bounded (Farkas witness: [1] for cycle frame growth >= {_FRAME_CALL_BYTES})"
            ),
            span=self.fn_defs[sorted(scc)[0]].span,
            hint=(
                "refactor mutual recursion into direct decreasing recursion or bounded loops, or "
                "give every member an unsigned `#[aara(n = fuel)]` that each call passes as `fuel - 1`"
            ),
        )

    def _solve_fuel_scc(self, scc: Set[str], depth: int) -> None:
        """What one frame holds across a call, once per unit of fuel, plus the deepest frame."""
        self.fuel_scc = frozenset(scc)
        self.fuel_live = []
        deepest = 0
        for name in sorted(scc):
            cert = self._analyze_and_solve_fn(self.fn_defs[name])
            grows = any(v for k, v in cert.coeffs_q.items() if k != "1")
            if grows or not self.fn_return_net_bytes[name].is_zero():
                self._reject_mutual_recursion(scc)
            deepest = max(deepest, cert.hwm_bytes_const + _FRAME_CALL_BYTES)
        self.fuel_scc = frozenset()
        if not all(live.is_const() for live in self.fuel_live):
            self._reject_mutual_recursion(scc)
        frame = _FRAME_CALL_BYTES + max((live.const_val() for live in self.fuel_live), default=0)
        total = frame * depth + deepest
        if total > _FUEL_STACK_LIMIT_BYTES:
            self._reject_mutual_recursion(scc)
        bnames = basis_names_for_degree(1)
        for name in sorted(scc):
            self.certs[name] = FnAaraCertificate(
                fn_name=name,
                size_param=None,
                degree=1,
                coeffs_q={k: Fraction(total if k == "1" else 0) for k in bnames},
                denom=1,
                coeffs_int={k: total if k == "1" else 0 for k in bnames},
                hwm_bytes_const=total,
                hwm_expr_desc=f"{frame} B * {depth} fuel + {deepest} B",
                budget_bytes=None,
                lp_status="FUEL_BOUND",
                dual_verified=False,  # counted from the fuel, no LP was solved
                aara_lp_rows=0,
                aara_lp_cols=0,
                lp_matrix_int=None,
                max_depth_cert=f"fuel_scc({len(scc)}):depth<={depth}",
            )

    def _infer_size_param(
        self, fdef: FnDef
    ) -> Tuple[Optional[str], Optional[int], str]:
        finfo = self.tc.fns[fdef.name]
        param_names = {p.name for p in finfo.params}
        _, explicit_n, _ = _parse_aara_attrs(fdef, param_names)

        if explicit_n is not None:
            for idx, p in enumerate(finfo.params):
                if p.name == explicit_n:
                    if is_int_type(p.ty):
                        return explicit_n, idx, "int"
                    if isinstance(p.ty, (VarArrayTy, SliceTy)):
                        return explicit_n, idx, "vararray"
                    return explicit_n, idx, "structural"

        # Score candidate parameters automatically
        int_scores: Dict[str, int] = {
            p.name: 0 for p in finfo.params if is_int_type(p.ty)
        }
        arr_scores: Dict[str, int] = {
            p.name: 0 for p in finfo.params if isinstance(p.ty, (VarArrayTy, SliceTy))
        }
        struct_scores: Dict[str, int] = {
            p.name: 0
            for p in finfo.params
            if (
                (isinstance(p.ty, EnumTy) and self.tc.enums[p.ty.name].is_recursive)
                or isinstance(p.ty, OptionTy)
            )
        }

        def _expr_mentions(e: Optional[Expr], name: str) -> bool:
            if e is None:
                return False
            if isinstance(e, IdentExpr):
                return e.name == name
            if isinstance(e, BinExpr):
                return _expr_mentions(e.left, name) or _expr_mentions(e.right, name)
            if isinstance(e, UnaryExpr):
                return _expr_mentions(e.operand, name)
            if isinstance(e, CastExpr):
                return _expr_mentions(e.expr, name)
            if isinstance(e, CallExpr):
                return any(_expr_mentions(a, name) for a in e.args)
            return False

        def _scan_expr(e: Optional[Expr]) -> None:
            if e is None:
                return
            if isinstance(e, VarArrayNewExpr):
                for pn in int_scores:
                    if _expr_mentions(e.cap, pn):
                        int_scores[pn] += 10
            elif isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None and ct.kind == "fn" and ct.name == fdef.name:
                    for idx, arg in enumerate(e.args):
                        if idx < len(finfo.params):
                            pname = finfo.params[idx].name
                            if pname in int_scores:
                                # Only score integer param if argument transforms it (or is a derived local),
                                # not when a scalar loop-invariant parameter like `delta` is passed verbatim.
                                if not (isinstance(arg, IdentExpr) and arg.name == pname):
                                    int_scores[pname] += 8
                                else:
                                    int_scores[pname] += 1
                            elif pname in struct_scores:
                                struct_scores[pname] += 8
                if ct is not None and ct.kind == "builtin" and ct.name in ("len", "cap") and e.args:
                    if isinstance(e.args[0], IdentExpr) and e.args[0].name in arr_scores:
                        arr_scores[e.args[0].name] += 6
                for a in e.args:
                    _scan_expr(a)
            elif isinstance(e, Block):
                for st in e.stmts:
                    _scan_stmt(st)
                _scan_expr(e.tail_expr)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _scan_expr(e.body)
            elif isinstance(e, IfExpr):
                for ci in e.cond_inits:
                    _scan_expr(ci.init)
                for pn in int_scores:
                    if _expr_mentions(e.cond, pn):
                        int_scores[pn] += 2
                _scan_expr(e.cond)
                _scan_expr(e.then_block)
                _scan_expr(e.else_branch)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _scan_expr(opnd)
            elif isinstance(e, TernaryExpr):
                _scan_expr(e.cond)
                _scan_expr(e.then_expr)
                _scan_expr(e.else_expr)
            elif isinstance(e, MatchExpr):
                if isinstance(e.scrutinee, IdentExpr) and e.scrutinee.name in struct_scores:
                    struct_scores[e.scrutinee.name] += 6
                _scan_expr(e.scrutinee)
                for arm in e.arms:
                    _scan_expr(arm.body)
            elif isinstance(e, ParallelExpr):
                _scan_expr(e.left)
                _scan_expr(e.right)
                _scan_expr(e.shared)
            elif isinstance(e, ParReduceExpr):
                for pn in int_scores:
                    if _expr_mentions(e.end, pn) or _expr_mentions(e.start, pn):
                        int_scores[pn] += 8
                for ap in arr_scores:
                    if _expr_mentions(e.end, ap):
                        arr_scores[ap] += 6
                _scan_expr(e.body)
            elif isinstance(e, BinExpr):
                _scan_expr(e.left)
                _scan_expr(e.right)
            elif isinstance(e, UnaryExpr):
                _scan_expr(e.operand)
            elif isinstance(e, ClosureExpr):
                _scan_expr(e.body)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _scan_expr(fe)
            elif isinstance(e, TryExpr):
                _scan_expr(e.expr)

        def _scan_stmt(st: Stmt) -> None:
            if isinstance(st, LetStmt):
                if id(st) in self.elided_let_ids:
                    return
                if st.init is not None:
                    _scan_expr(st.init)
            elif isinstance(st, BlockYieldStmt):
                _scan_expr(st.value)
            elif isinstance(st, AssignStmt):
                _scan_expr(st.value)
            elif isinstance(st, WhileStmt):
                for ci in st.cond_inits:
                    _scan_expr(ci.init)
                for pn in int_scores:
                    if _expr_mentions(st.cond, pn):
                        int_scores[pn] += 5
                _scan_expr(st.body)
            elif isinstance(st, (ForStmt, ParForStmt)):
                for pn in int_scores:
                    if _expr_mentions(st.end, pn) or _expr_mentions(st.start, pn):
                        int_scores[pn] += 8
                for ap in arr_scores:
                    if _expr_mentions(st.end, ap):
                        arr_scores[ap] += 6
                _scan_expr(st.body)
            elif isinstance(st, ReturnStmt):
                _scan_expr(st.value)
            elif isinstance(st, ExprStmt):
                _scan_expr(st.expr)

        _scan_expr(fdef.body)

        best_name: Optional[str] = None
        best_idx: Optional[int] = None
        best_kind = "none"
        best_score = 0

        for idx, p in enumerate(finfo.params):
            sc = 0
            kind = "none"
            if p.name in int_scores:
                sc = int_scores[p.name]
                kind = "int"
            elif p.name in arr_scores:
                sc = arr_scores[p.name]
                kind = "vararray"
            elif p.name in struct_scores:
                sc = struct_scores[p.name]
                kind = "structural"
            if sc > best_score:
                best_score = sc
                best_name = p.name
                best_idx = idx
                best_kind = kind

        if best_name is not None:
            return best_name, best_idx, best_kind

        # Fallback if function has VarArray or structural param without explicit match/len
        for idx, p in enumerate(finfo.params):
            if p.name in arr_scores:
                return p.name, idx, "vararray"
        for idx, p in enumerate(finfo.params):
            if p.name in struct_scores:
                return p.name, idx, "structural"

        return None, None, "none"

    def _collect_call_site_sizes(self) -> None:
        """Scan all non-self calls to gather known literal argument bounds for `budget` checks."""
        for caller_name, fdef in self.fn_defs.items():
            # Simple local literal bindings per function
            const_env: Dict[str, int] = {}

            def _lit_size(e: Expr) -> Optional[int]:
                if isinstance(e, LitExpr) and e.kind == "int" and isinstance(e.value, int):
                    return max(0, e.value)
                if isinstance(e, IdentExpr) and e.name in const_env:
                    return const_env[e.name]
                if isinstance(e, VarArrayNewExpr) and isinstance(e.cap, LitExpr) and isinstance(e.cap.value, int):
                    return max(0, e.cap.value)
                if isinstance(e, VarArrayLitExpr):
                    return len(e.elems)
                if isinstance(e, CallExpr):
                    ct = self.tc.call_targets.get(id(e))
                    if ct is not None and ct.kind == "ctor":
                        sub_szs = [_lit_size(a) for a in e.args]
                        if all(s is not None for s in sub_szs):
                            return 1 + sum(s for s in sub_szs if s is not None)
                return None

            def _scan_e(e: Optional[Expr]) -> None:
                if e is None:
                    return
                if isinstance(e, CallExpr):
                    ct = self.tc.call_targets.get(id(e))
                    if ct is not None and ct.kind == "fn" and ct.name != caller_name and ct.name in self.fn_size_params:
                        _, p_idx, _ = self.fn_size_params[ct.name]
                        if p_idx is not None and p_idx < len(e.args):
                            sz = _lit_size(e.args[p_idx])
                            if sz is not None:
                                prev = self.call_const_max.get(ct.name)
                                self.call_const_max[ct.name] = sz if prev is None else max(prev, sz)
                            else:
                                self.call_has_unbounded.add(ct.name)
                    for a in e.args:
                        _scan_e(a)
                elif isinstance(e, Block):
                    for st in e.stmts:
                        _scan_s(st)
                    _scan_e(e.tail_expr)
                elif isinstance(e, (RegionExpr, RawBlockExpr)):
                    _scan_e(e.body)
                elif isinstance(e, IfExpr):
                    for ci in e.cond_inits:
                        _scan_e(ci.init)
                    _scan_e(e.cond)
                    _scan_e(e.then_block)
                    _scan_e(e.else_branch)
                elif isinstance(e, ChainedCmpExpr):
                    for opnd in e.operands:
                        _scan_e(opnd)
                elif isinstance(e, TernaryExpr):
                    _scan_e(e.cond)
                    _scan_e(e.then_expr)
                    _scan_e(e.else_expr)
                elif isinstance(e, MatchExpr):
                    _scan_e(e.scrutinee)
                    for arm in e.arms:
                        _scan_e(arm.body)
                elif isinstance(e, ParallelExpr):
                    _scan_e(e.left)
                    _scan_e(e.right)
                    _scan_e(e.shared)
                elif isinstance(e, ParReduceExpr):
                    _scan_e(e.start)
                    _scan_e(e.end)
                    _scan_e(e.body)
                elif isinstance(e, ClosureExpr):
                    _scan_e(e.body)
                elif isinstance(e, BinExpr):
                    _scan_e(e.left)
                    _scan_e(e.right)
                elif isinstance(e, UnaryExpr):
                    _scan_e(e.operand)

            def _scan_s(st: Stmt) -> None:
                if isinstance(st, LetStmt):
                    if st.init is not None:
                        _scan_e(st.init)
                        if isinstance(st.bind, IdentBind):
                            sz = _lit_size(st.init)
                            if sz is not None:
                                const_env[st.bind.name] = sz
                elif isinstance(st, BlockYieldStmt):
                    _scan_e(st.value)
                elif isinstance(st, AssignStmt):
                    _scan_e(st.value)
                    if isinstance(st.target, IdentExpr) and st.target.name in const_env:
                        const_env.pop(st.target.name, None)
                elif isinstance(st, WhileStmt):
                    _scan_e(st.cond)
                    _scan_e(st.body)
                elif isinstance(st, (ForStmt, ParForStmt)):
                    _scan_e(st.start)
                    _scan_e(st.end)
                    _scan_e(st.body)
                elif isinstance(st, ReturnStmt):
                    _scan_e(st.value)
                elif isinstance(st, ExprStmt):
                    _scan_e(st.expr)

            _scan_e(fdef.body)

    # ------------------------------------------------------------------
    # Symbolic Function Body Walk
    # ------------------------------------------------------------------

    def _analyze_and_solve_fn(self, fdef: FnDef) -> FnAaraCertificate:
        finfo = self.tc.fns[fdef.name]
        param_names = {p.name for p in finfo.params}
        degree, _, budget_bytes = _parse_aara_attrs(fdef, param_names)
        size_param, size_param_idx, size_param_kind = self.fn_size_params[fdef.name]

        walker = _FnBodyWalker(
            verifier=self,
            fdef=fdef,
            size_param=size_param,
            size_param_idx=size_param_idx,
            size_param_kind=size_param_kind,
            degree=degree,
            budget_bytes=budget_bytes,
        )
        data = walker.analyze()

        # Record net return bytes if function returns a region-allocated value
        ret_ty = finfo.return_type
        if is_scalar(ret_ty) or is_simd_type(ret_ty) or isinstance(ret_ty, OpaqueTy):
            self.fn_return_net_bytes[fdef.name] = _SymPoly.zero()
        else:
            # Conservative max net over non-recursive return paths
            max_net = data.trace.net_vecs[0]
            for nv in data.trace.net_vecs[1:]:
                if nv.dominates(max_net):
                    max_net = nv
            self.fn_return_net_bytes[fdef.name] = max_net

        try:
            return self._build_and_solve_lp(fdef, data)
        except ZcError:
            # No argument decreases. A walk over a slice is still bounded by its length.
            if not data.rec_calls or not self._walk_allowed(fdef):
                raise
            data.walk_slices = find_index_walk(self.tc, self.fn_defs, fdef) or find_stored_walk(
                self.tc, self.fn_defs, fdef
            )
            if not data.walk_slices:
                raise
            # The depth follows the slice, not an argument. When no level holds
            # region memory across its calls, a caller has nothing to scale.
            if all(rc.frame_overhead.is_zero() for rc in data.rec_calls):
                data.degree, data.size_param = 0, None
            return self._build_and_solve_lp(fdef, data)

    def _walk_allowed(self, fdef: FnDef) -> bool:
        """A walk's depth is known only at run time: not for shaders, and not in a
        program that asks for a static bound on its stack or memory."""
        if self.static_memory_asked:
            return False
        for item in (*self.prog.items, *self.fn_defs.values()):
            for attr in getattr(item, "attrs", ()):
                if attr.name == "ram_budget":
                    return False
                if attr.name == "aara" and any(arg.key == "budget" for arg in attr.args):
                    return False
        return not any(a.name == "gpu_kernel" for a in fdef.attrs)

    # ------------------------------------------------------------------
    # LP Construction, Simplex Solving & Certificate Verification
    # ------------------------------------------------------------------

    def _build_and_solve_lp(
        self, fdef: FnDef, data: _FnAnalysisData
    ) -> FnAaraCertificate:
        deg = data.degree
        bnames = basis_names_for_degree(deg)
        num_cols = len(bnames)

        # Target n for objective minimization and budget evaluation
        if data.size_param is None:
            n_eval = 0
        else:
            n_eval = self.call_const_max.get(fdef.name, _DEFAULT_N_REF)
            if n_eval < 1:
                n_eval = 1

        c_vec = eval_basis_at(deg, n_eval)
        if (
            data.budget_bytes is None
            and not data.rec_calls
            and all(h.is_const() for h in data.trace.hwm_reqs)
            and any(not _fits_i64(v) for v in c_vec)
        ):
            # Constant-stack function (Phi(n) = q_0 independent of n): keep objective
            # weights within signed 64-bit int64_t even if callers pass INT64_MAX.
            n_eval = _DEFAULT_N_REF
            c_vec = eval_basis_at(deg, n_eval)

        A_rows: List[List[int]] = []
        b_rhs: List[int] = []
        exceeded_deg_needed: Optional[int] = None

        def add_row(row: List[int], rhs: int) -> None:
            A_rows.append(row)
            b_rhs.append(rhs)

        def add_poly_dominance(demand: _SymPoly) -> None:
            """Emit LP rows guaranteeing `Phi(n) >= demand(n)` for ALL `n >= 0`."""
            nonlocal exceeded_deg_needed
            # 1. Constant term c_0 -> q_0 >= c_0
            c0 = demand.binom[0] if len(demand.binom) > 0 else 0
            if c0 > 0:
                row = [0] * num_cols
                row[0] = 1
                add_row(row, c0)

            # 2. Linear term c_1 * n -> q_1 >= c_1
            c1 = demand.binom[1] if len(demand.binom) > 1 else 0
            if c1 > 0:
                if deg == 0:
                    exceeded_deg_needed = max(exceeded_deg_needed or 0, 1)
                    add_row([0] * num_cols, c1)  # Impossible in deg 0 -> Farkas!
                else:
                    row = [0] * num_cols
                    row[1] = 1
                    add_row(row, c1)

            # 3. Log term c_H * H(n) -> q_1 + q_H >= c_H (since H(n) <= n for all n >= 0)
            if demand.c_H > 0:
                if deg == 0:
                    exceeded_deg_needed = max(exceeded_deg_needed or 0, 1)
                    add_row([0] * num_cols, demand.c_H)
                else:
                    row = [0] * num_cols
                    row[1] = 1
                    row[2] = 1
                    add_row(row, demand.c_H)

            # 4. Log-linear term c_B * B(n) -> q_B + p_2 >= c_B (since B(n) <= C(n,2))
            if demand.c_B > 0:
                if deg == 0:
                    exceeded_deg_needed = max(exceeded_deg_needed or 0, 1)
                    add_row([0] * num_cols, demand.c_B)
                else:
                    row = [0] * num_cols
                    row[3] = 1
                    if deg >= 2:
                        row[4] = 1
                    add_row(row, demand.c_B)

            # 5. Higher binomial terms C(n, k) for k >= 2
            for k in range(2, len(demand.binom)):
                ck = demand.binom[k]
                if ck <= 0:
                    continue
                if deg == 0 or k > deg:
                    exceeded_deg_needed = max(exceeded_deg_needed or 0, k)
                    # Missing degree-k basis column -> impossible row 0 >= ck -> Farkas witness!
                    add_row([0] * num_cols, ck)
                else:
                    row = [0] * num_cols
                    row[2 + k] = 1
                    add_row(row, ck)

        # Check early static defects (negative VarArray capacity or non-linear symbolic poly)
        if data.negative_vararray_cap_span is not None:
            add_row([0] * num_cols, 1)
        if data.invalid_poly_span is not None:
            add_row([0] * num_cols, 1)

        # Check unbounded while loop defect
        if data.unbounded_loop_span is not None:
            step_c = data.unbounded_loop_cost.const_val()
            if step_c is None or step_c <= 0:
                step_c = _FRAME_CALL_BYTES
            add_row([0] * num_cols, step_c)

        # Add direct HWM demand inequalities from trace monoid
        for hwm_req in data.trace.hwm_reqs:
            add_poly_dominance(hwm_req)

        # Handle recursive call constraints
        if data.rec_calls:
            if not data.has_base_case:
                # Infinite recursion without base case
                add_row([0] * num_cols, _FRAME_CALL_BYTES)
            else:
                self._emit_recursion_constraints(
                    fdef, data, deg, num_cols, add_row, add_poly_dominance
                )

        # If budget K is specified, add Phi(n_eval) <= K  <=>  -c^T x >= -K.
        # Soundness: if `fdef` has a size parameter AND no static call-site upper bound in
        # `self.call_const_max`, a universal `#[aara(budget = K)]` MUST hold for ALL n >= 0,
        # which requires every non-constant basis coefficient (q_1, q_H, q_B, p_k) == 0!
        if data.budget_bytes is not None:
            add_row([-v for v in c_vec], -data.budget_bytes)
            if (
                data.size_param is not None
                and (fdef.name not in self.call_const_max or fdef.name in self.call_has_unbounded or fdef.is_pub)
                and num_cols > 1
            ):
                for col_idx in range(1, num_cols):
                    zrow = [0] * num_cols
                    zrow[col_idx] = -1
                    add_row(zrow, 0)

        # Ensure at least one constraint if empty (pure scalar function -> 0 bytes)
        if not A_rows:
            row0 = [0] * num_cols
            row0[0] = 1
            add_row(row0, 0)

        # Solve exact rational LP
        res = solve_lp_exact_q(A_rows, b_rhs, c_vec)

        if res.status == "INFEASIBLE":
            assert res.y_q is not None and res.farkas_y_int is not None
            if not check_farkas_int(A_rows, b_rhs, res.farkas_y_int):
                raise RuntimeError("Internal error: synthesized Farkas witness failed check")

            span = (
                data.unbounded_loop_span
                or data.negative_vararray_cap_span
                or data.invalid_poly_span
                or (data.rec_calls[0].span if data.rec_calls else None)
                or fdef.span
            )
            reason, fix_hint = self._explain_infeasible(
                fdef, data, res.farkas_y_int, exceeded_deg_needed
            )
            farkas_note = (
                f"certified Farkas infeasibility witness y = {res.farkas_y_int} "
                "(y >= 0, y^T A <= 0, y^T b > 0)"
            )
            full_hint = f"{fix_hint} | {farkas_note}" if fix_hint else farkas_note

            if data.unbounded_loop_reason is not None:
                err_kind = "aara_unbounded_loop"
            elif data.negative_vararray_cap_span is not None:
                err_kind = "aara_negative_cap"
            elif data.invalid_poly_span is not None:
                err_kind = "aara_unbounded_cap"
            elif data.budget_bytes is not None:
                err_kind = "aara_budget_exceeded"
            elif exceeded_deg_needed is not None:
                err_kind = "aara_degree_exceeded"
            else:
                err_kind = "aara_infeasible"

            rel_spans: List[RelatedSpan] = []
            if span != fdef.span:
                rel_spans.append(
                    RelatedSpan(
                        fdef.span,
                        f"function `{fdef.name}` declared here",
                        role="definition",
                    )
                )
            for attr in fdef.attrs:
                if attr.name == "aara":
                    for arg in attr.args:
                        if arg.key == "budget" and data.budget_bytes is not None:
                            rel_spans.append(
                                RelatedSpan(
                                    arg.span,
                                    f"stack budget limit ({data.budget_bytes} B) specified here",
                                    role="expected",
                                )
                            )
                        elif arg.key == "deg" and exceeded_deg_needed is not None:
                            rel_spans.append(
                                RelatedSpan(
                                    arg.span,
                                    f"AARA degree limit ({deg}) specified here",
                                    role="expected",
                                )
                            )

            facts: Dict[str, Any] = {
                "function": fdef.name,
                "degree": deg,
                "farkas_y_int": list(res.farkas_y_int),
            }
            if data.budget_bytes is not None:
                facts["budget_bytes"] = data.budget_bytes
                # Compute concrete integer counterexample showing demand > budget
                sp_name = data.size_param or "n"
                for test_n in (0, 1, 2, 4, 8, 16, 32, 64, 128, 256):
                    max_req = 0
                    for hv in data.trace.hwm_reqs:
                        val = hv.c_H * logaara_H(test_n) + hv.c_B * logaara_B(test_n)
                        for k_idx, ck in enumerate(hv.binom):
                            val += ck * math.comb(test_n, k_idx)
                        if val > max_req:
                            max_req = val
                    if max_req > data.budget_bytes:
                        facts["counterexample"] = {
                            sp_name: test_n,
                            "required_bytes": max_req,
                            "budget_bytes": data.budget_bytes,
                        }
                        break
            if exceeded_deg_needed is not None:
                facts["required_degree"] = exceeded_deg_needed

            raise ZcError.single(
                code="E5001",
                message=reason,
                span=span,
                hint=full_hint,
                kind=err_kind,
                related=rel_spans,
                facts=facts,
            )

        if res.status == "UNBOUNDED":
            assert res.x_q is not None and res.d_q is not None
            assert res.Dp is not None and res.x_int is not None
            assert res.Dd is not None and res.d_int is not None
            if not check_unbounded_ray_int(
                A_rows, b_rhs, c_vec, res.Dp, res.x_int, res.Dd, res.d_int
            ):
                raise RuntimeError("Internal error: synthesized unbounded ray failed check")
            raise ZcError.single(
                code="E5002",
                message=f"AARA LP for function `{fdef.name}` is unbounded (recession ray d = {res.d_int})",
                span=fdef.span,
                kind="aara_unbounded",
                facts={"function": fdef.name, "recession_ray": list(res.d_int)},
            )

        # OPTIMAL
        assert res.x_q is not None and res.y_q is not None
        assert res.Dp is not None and res.x_int is not None
        assert res.Dd is not None and res.y_int is not None
        if not check_dual_opt_int(
            A_rows, b_rhs, c_vec, res.Dp, res.x_int, res.Dd, res.y_int
        ):
            raise RuntimeError("Internal error: synthesized dual optimality cert failed check")

        # Check int64_t overflow for ZcAaraPoly and ZcAaraLp
        if not _fits_i64(res.Dp):
            raise ZcError.single(
                code="E5003",
                message=f"AARA potential denominator D={res.Dp} in `{fdef.name}` overflows signed 64-bit integer",
                span=fdef.span,
            )
        for v in res.x_int:
            if not _fits_i64(v):
                raise ZcError.single(
                    code="E5003",
                    message=f"AARA potential numerator {v} in `{fdef.name}` overflows signed 64-bit integer",
                    span=fdef.span,
                )

        fit_err = check_c11_lp_i64_fit(
            A_rows, b_rhs, c_vec, res.Dp, res.x_int, res.Dd, res.y_int
        )
        if fit_err is not None:
            raise ZcError.single(
                code="E5003",
                message=f"AARA certificate for `{fdef.name}` cannot fit C11 int64_t: {fit_err}",
                span=fdef.span,
            )

        coeffs_q = {name: val for name, val in zip(bnames, res.x_q)}
        coeffs_int = {name: val for name, val in zip(bnames, res.x_int)}
        hwm_eval_q = eval_phi_q(res.x_q, deg, n_eval)
        hwm_bytes_const = ceil_fraction(hwm_eval_q)
        effective_size_param = data.diff_variant_desc or data.size_param
        hwm_expr_desc = self._format_potential_desc(
            bnames, res.x_q, effective_size_param or "n"
        )

        lp_matrix_int: Optional[Dict[str, Any]] = None
        if len(A_rows) <= ZC_AARA_MAX_ROWS and num_cols <= ZC_AARA_MAX_COLS:
            lp_matrix_int = {
                "rows": len(A_rows),
                "cols": num_cols,
                "A": A_rows,
                "b": b_rhs,
                "c": c_vec,
                "Dp": res.Dp,
                "x": res.x_int,
                "Dd": res.Dd,
                "y": res.y_int,
            }

        return FnAaraCertificate(
            fn_name=fdef.name,
            size_param=effective_size_param,
            degree=deg,
            coeffs_q=coeffs_q,
            denom=res.Dp,
            coeffs_int=coeffs_int,
            hwm_bytes_const=hwm_bytes_const,
            hwm_expr_desc=hwm_expr_desc,
            budget_bytes=data.budget_bytes,
            lp_status="OPTIMAL",
            dual_verified=True,
            aara_lp_rows=len(A_rows),
            aara_lp_cols=num_cols,
            lp_matrix_int=lp_matrix_int,
            max_depth_cert=data.max_depth_cert,
            decoupled_rankings=data.decoupled_rankings,
            walk_slices=data.walk_slices,
        )

    @staticmethod
    def _guards_prove_lt(guards: Sequence[Tuple[str, str, str]], lo: str, hi: str) -> bool:
        """Return True iff transitive relational closure of `guards` proves `lo < hi`."""
        # BFS over graph where edges are (u, strict, v) for u < v (strict=True) or u <= v (strict=False)
        adj: Dict[str, List[Tuple[str, bool]]] = {}
        for a, op, b in guards:
            if op == "<":
                adj.setdefault(a, []).append((b, True))
            elif op == "<=":
                adj.setdefault(a, []).append((b, False))
        # State: (node, seen_strict)
        visited: Set[Tuple[str, bool]] = {(lo, False)}
        queue: List[Tuple[str, bool]] = [(lo, False)]
        while queue:
            u, st = queue.pop(0)
            for v, edge_st in adj.get(u, ()):
                nst = st or edge_st
                if v == hi and nst:
                    return True
                if (v, nst) not in visited:
                    visited.add((v, nst))
                    queue.append((v, nst))
        return False

    @staticmethod
    def _guards_prove_le(guards: Sequence[Tuple[str, str, str]], a_v: str, b_v: str) -> bool:
        """Return True iff transitive relational closure of `guards` proves `a_v <= b_v`."""
        if a_v == b_v:
            return True
        adj: Dict[str, List[str]] = {}
        for a, op, b in guards:
            if op in ("<", "<="):
                adj.setdefault(a, []).append(b)
        visited: Set[str] = {a_v}
        queue: List[str] = [a_v]
        while queue:
            u = queue.pop(0)
            for v in adj.get(u, ()):
                if v == b_v:
                    return True
                if v not in visited:
                    visited.add(v)
                    queue.append(v)
        return False

    def _resolve_var_offset_expr(
        self, expr: Expr, var_offsets: Dict[str, Tuple[str, int]]
    ) -> Optional[Tuple[str, int]]:
        """Resolve `expr` into `(base_var, const_offset)` if it is `var + c` or `var - c`."""
        if isinstance(expr, CastExpr):
            return self._resolve_var_offset_expr(expr.expr, var_offsets)
        if isinstance(expr, IdentExpr):
            if expr.name in var_offsets:
                return var_offsets[expr.name]
            return (expr.name, 0)
        if isinstance(expr, BinExpr) and expr.op in ("+", "-"):
            if isinstance(expr.right, LitExpr) and expr.right.kind == "int" and isinstance(expr.right.value, int):
                base = self._resolve_var_offset_expr(expr.left, var_offsets)
                if base is not None:
                    d = expr.right.value if expr.op == "+" else -expr.right.value
                    return (base[0], base[1] + d)
            if expr.op == "+" and isinstance(expr.left, LitExpr) and expr.left.kind == "int" and isinstance(expr.left.value, int):
                base = self._resolve_var_offset_expr(expr.right, var_offsets)
                if base is not None:
                    return (base[0], base[1] + expr.left.value)
        return None

    def _try_linear_diff_variant(
        self, fdef: FnDef, data: _FnAnalysisData
    ) -> Optional[Tuple[str, str, str]]:
        """Check if a pair of integer parameters `(lo, hi)` forms a strictly decreasing
        linear difference variant `D = hi - lo` guarded by `lo < hi` on ALL recursive calls.

        Returns `(lo_name, hi_name, 'halving'|'linear')` if proved, else `None`.
        """
        finfo = self.tc.fns.get(fdef.name)
        if finfo is None or not data.rec_calls:
            return None
        int_params = [(idx, p.name) for idx, p in enumerate(finfo.params) if is_int_type(p.ty)]
        if len(int_params) < 2:
            return None

        for i_lo, lo_name in int_params:
            for i_hi, hi_name in int_params:
                if i_lo == i_hi:
                    continue
                all_ok = True
                all_halving = True
                for rc in data.rec_calls:
                    if i_lo >= len(rc.arg_exprs) or i_hi >= len(rc.arg_exprs):
                        all_ok = False
                        break
                    guards = rc.active_guards
                    # Must be guarded by lo < hi (ensuring D = hi - lo >= 1 > 0)
                    if not self._guards_prove_lt(guards, lo_name, hi_name):
                        all_ok = False
                        break
                    mid_map: Dict[str, Tuple[str, str]] = {
                        m: (ml, mh) for m, ml, mh in rc.active_midpoints
                    }
                    voff_map: Dict[str, Tuple[str, int]] = {
                        v: (b, d) for v, b, d in rc.active_var_offsets
                    }
                    lo_arg = self._resolve_var_offset_expr(rc.arg_exprs[i_lo], voff_map)
                    hi_arg = self._resolve_var_offset_expr(rc.arg_exprs[i_hi], voff_map)
                    if lo_arg is None or hi_arg is None:
                        all_ok = False
                        break
                    lb, ld = lo_arg
                    hb, hd = hi_arg

                    call_kind: Optional[str] = None
                    # Case 1: Midpoint halving `(lo, mid - c)` with c >= 0 or `(mid + c, hi)` with c >= 1
                    if lb == lo_name and ld >= 0 and hb in mid_map and mid_map[hb] == (lo_name, hi_name) and hd <= 0:
                        call_kind = "halving"
                    elif hb == hi_name and hd <= 0 and lb in mid_map and mid_map[lb] == (lo_name, hi_name) and ld >= 1:
                        call_kind = "halving"
                    # Case 2: Exact affine decrease `(lo + d_lo, hi + d_hi)` with d_hi - d_lo <= -1
                    elif lb == lo_name and hb == hi_name and (hd - ld) <= -1:
                        call_kind = "linear"
                    # Case 3: Guarded partition pivot `p`:
                    #   (lo + ld, p + hd) with ld >= 0 and (p < hi with hd <= 0 OR p <= hi with hd <= -1)
                    #   (p + ld, hi + hd) with hd <= 0 and (lo < p with ld >= 0 OR lo <= p with ld >= 1)
                    elif lb == lo_name and ld >= 0:
                        if (hd <= 0 and self._guards_prove_lt(guards, hb, hi_name)) or (
                            hd <= -1 and self._guards_prove_le(guards, hb, hi_name)
                        ):
                            call_kind = "linear"
                    elif hb == hi_name and hd <= 0:
                        if (ld >= 0 and self._guards_prove_lt(guards, lo_name, lb)) or (
                            ld >= 1 and self._guards_prove_le(guards, lo_name, lb)
                        ):
                            call_kind = "linear"
                    # Case 4: Both endpoints moved inward using guarded intermediates: lo <= lb and hb <= hi
                    # with at least one strict inequality (lo < lb or hb < hi) or offset tightening
                    if call_kind is None:
                        lo_ge = (lb == lo_name and ld >= 0) or (
                            ld >= 0 and self._guards_prove_le(guards, lo_name, lb)
                        )
                        hi_le = (hb == hi_name and hd <= 0) or (
                            hd <= 0 and self._guards_prove_le(guards, hb, hi_name)
                        )
                        lo_gt = (lb == lo_name and ld >= 1) or (
                            ld >= 0 and self._guards_prove_lt(guards, lo_name, lb)
                        ) or (ld >= 1 and self._guards_prove_le(guards, lo_name, lb))
                        hi_lt = (hb == hi_name and hd <= -1) or (
                            hd <= 0 and self._guards_prove_lt(guards, hb, hi_name)
                        ) or (hd <= -1 and self._guards_prove_le(guards, hb, hi_name))
                        if lo_ge and hi_le and (lo_gt or hi_lt):
                            call_kind = "linear"

                    if call_kind is None:
                        all_ok = False
                        break
                    if call_kind != "halving":
                        all_halving = False

                if all_ok:
                    return (lo_name, hi_name, "halving" if all_halving else "linear")
        return None

    def _emit_recursion_constraints(
        self,
        fdef: FnDef,
        data: _FnAnalysisData,
        deg: int,
        num_cols: int,
        add_row: Any,
        add_poly_dominance: Any,
    ) -> None:
        p_idx = data.size_param_idx

        if data.walk_slices:
            # One frame per level, at most one level per slice element (`zclang/index_walk.py`).
            bound = " | ".join(f"{name}.len" for name in data.walk_slices)
            data.diff_variant_desc = bound
            data.max_depth_cert = f"O({bound}) [index walk]"
            frame = _FRAME_CALL_BYTES
            for rc in data.rec_calls:
                frame += rc.frame_overhead.const_val() or 0
            row = [0] * num_cols
            row[1 if deg > 0 else 0] = 1
            add_row(row, frame)
            return

        # Check linear difference variant `(hi - lo)` first when pairwise param guard `lo < hi` is present
        diff_res = self._try_linear_diff_variant(fdef, data)
        if diff_res is not None:
            lo_name, hi_name, diff_kind = diff_res
            diff_label = f"({hi_name} - {lo_name})"
            data.diff_variant_desc = diff_label
            level_frame = _FRAME_CALL_BYTES
            for rc in data.rec_calls:
                fc = rc.frame_overhead.const_val()
                if fc is not None:
                    level_frame = max(level_frame, _FRAME_CALL_BYTES + fc)
            ret_net = self.fn_return_net_bytes.get(data.fn_name, _SymPoly.zero())
            net_per_elem = 0
            if len(ret_net.binom) > 1 and ret_net.binom[1] > 0:
                net_per_elem = ret_net.binom[1]

            if diff_kind == "halving":
                data.max_depth_cert = f"O(H({hi_name} - {lo_name})) [diff-variant halving]"
                if deg == 0:
                    add_row([0] * num_cols, level_frame)
                elif len(data.rec_calls) >= 2 and net_per_elem > 0:
                    row_elem = [0] * num_cols
                    row_elem[1] = 1
                    add_row(row_elem, net_per_elem)
                    for n_k in (2, 4, 8, 16):
                        bn = eval_basis_at(deg, n_k)
                        bh = eval_basis_at(deg, n_k // 2)
                        add_row(
                            [bn[j] - 2 * bh[j] for j in range(num_cols)],
                            level_frame + net_per_elem * (n_k - 1),
                        )
                else:
                    row_1 = [0] * num_cols
                    row_1[1] = 1
                    row_1[2] = 1
                    add_row(row_1, level_frame)
                    for n_k in (2, 4, 8, 16):
                        bn = eval_basis_at(deg, n_k)
                        bh = eval_basis_at(deg, n_k // 2)
                        add_row(
                            [bn[j] - bh[j] for j in range(num_cols)],
                            level_frame,
                        )
            else:
                data.max_depth_cert = f"O({hi_name} - {lo_name}) [diff-variant linear]"
                if deg == 0:
                    add_row([0] * num_cols, level_frame)
                else:
                    row = [0] * num_cols
                    row[1] = 1
                    add_row(row, level_frame)
                    for rc in data.rec_calls:
                        shifted = _SymPoly(
                            (0,) + rc.frame_overhead.binom[1:],
                            0,
                            0,
                        )
                        if not shifted.is_zero():
                            add_poly_dominance(shifted)
            return

        # Group/inspect all recursive call records against single size_param
        halving_calls: List[_RecCallRecord] = []
        linear_dec_calls: List[_RecCallRecord] = []
        structural_calls: List[_RecCallRecord] = []
        bad_calls: List[_RecCallRecord] = []

        finfo = self.tc.fns.get(fdef.name)
        int_param_names = {p.name for p in finfo.params if is_int_type(p.ty)} if finfo else set()

        if p_idx is not None:
            for rc in data.rec_calls:
                if p_idx >= len(rc.arg_rels):
                    bad_calls.append(rc)
                    continue
                rel = rc.arg_rels[p_idx]
                if rel.kind in ("n_half_floor", "n_half_ceil"):
                    halving_calls.append(rc)
                elif rel.kind == "n_minus_const" and rel.val >= 1:
                    # Soundness guard: if `sp` is only upper-bounded by another param (`sp < other`)
                    # and NOT lower-bounded (`sp not in active_pos_vars`), decrementing `sp` moves
                    # AWAY from `other` (non-terminating `if lo < hi { f(lo - 1, hi) }`)!
                    sp_name = data.size_param
                    upper_only_against_param = (
                        sp_name is not None
                        and sp_name not in rc.active_pos_vars
                        and any(
                            a == sp_name and op in ("<", "<=") and b in int_param_names and b != sp_name
                            for a, op, b in rc.active_guards
                        )
                        and not any(
                            b == sp_name and op in ("<", "<=") and a in int_param_names and a != sp_name
                            for a, op, b in rc.active_guards
                        )
                    )
                    if upper_only_against_param:
                        bad_calls.append(rc)
                    else:
                        linear_dec_calls.append(rc)
                elif rel.kind == "subterm" and rel.root_param == data.size_param:
                    structural_calls.append(rc)
                else:
                    bad_calls.append(rc)
        else:
            bad_calls = list(data.rec_calls)

        if not bad_calls:
            sp_lbl = data.size_param or "n"
            if halving_calls and not linear_dec_calls and not structural_calls:
                data.max_depth_cert = f"O(H({sp_lbl}))"
            else:
                data.max_depth_cert = f"O({sp_lbl})"

        # Any non-decreasing or unknown recursive call -> immediate infeasibility row
        for rc in bad_calls:
            rel = (
                rc.arg_rels[p_idx]
                if (p_idx is not None and p_idx < len(rc.arg_rels))
                else _IntRelation("unknown")
            )
            step_cost = _FRAME_CALL_BYTES + (rc.frame_overhead.const_val() or 0)
            if rel.kind == "n_plus_const" and rel.val >= 1 and deg >= 1:
                # Phi(0) - Phi(c) >= step_cost -> all coefficients <= 0, RHS > 0 -> Farkas!
                b0 = eval_basis_at(deg, 0)
                bc = eval_basis_at(deg, rel.val)
                add_row([b0[j] - bc[j] for j in range(num_cols)], step_cost)
            else:
                # f(n) -> f(n) or unprovable decrease -> Phi(n) - Phi(n) >= step_cost -> Farkas!
                add_row([0] * num_cols, step_cost)

        # Structural or linear decreasing recursion
        if linear_dec_calls or structural_calls:
            calls = linear_dec_calls + structural_calls
            if len(calls) == 1:
                rc = calls[0]
                # Phi(n) - Phi(n - 1) >= frame_overhead + local_net
                frame_c = rc.frame_overhead.const_val()
                if frame_c is None:
                    # Non-constant overhead in recursive step
                    frame_c = 0
                step_const = _FRAME_CALL_BYTES + frame_c
                if deg == 0:
                    add_row([0] * num_cols, step_const)
                else:
                    # Linear potential q_1 pays for constant step per level
                    row = [0] * num_cols
                    row[1] = 1
                    add_row(row, step_const)
                    # Any n-dependent overhead in the recursive step shifts up by 1 degree
                    shifted = _SymPoly(
                        (0,) + rc.frame_overhead.binom[1:],
                        0,
                        0,
                    )
                    if not shifted.is_zero():
                        add_poly_dominance(shifted)
            else:
                # Multiple recursive subcalls (e.g. Tree::Node(l, r, v) -> f(l); f(r))
                # Phi(1 + l + r) - Phi(l) - Phi(r) >= step_cost
                # Enforce at (l, r) = (0, 0) [n=1] and balanced splits (1,1),(3,3),(7,7)
                step_const = _FRAME_CALL_BYTES
                for rc in calls:
                    fc = rc.frame_overhead.const_val() or 0
                    step_const += fc
                if deg == 0:
                    add_row([0] * num_cols, step_const)
                else:
                    # At (l=0, r=n-1): Phi(n) - Phi(n-1) - Phi(0) = -q_0 + q_1 + ... >= step_const
                    row_unbal = [0] * num_cols
                    row_unbal[0] = -1
                    row_unbal[1] = 1
                    add_row(row_unbal, step_const)
                    # At balanced (l, r) = (m, m) for m in (1, 3, 7):
                    for m_sz in (1, 3, 7):
                        bn = eval_basis_at(deg, 1 + 2 * m_sz)
                        bm = eval_basis_at(deg, m_sz)
                        add_row(
                            [bn[j] - 2 * bm[j] for j in range(num_cols)],
                            step_const,
                        )

        # Divide-and-conquer halving recursion (n -> floor(n/2) / ceil(n/2))
        if halving_calls:
            # Determine frame cost per recursion level and any net split cost
            level_frame = _FRAME_CALL_BYTES
            for rc in halving_calls:
                fc = rc.frame_overhead.const_val()
                if fc is not None:
                    level_frame = max(level_frame, _FRAME_CALL_BYTES + fc)
            # Check if return type is non-scalar (net allocation across split)
            ret_net = self.fn_return_net_bytes.get(data.fn_name, _SymPoly.zero())
            net_per_elem = 0
            if len(ret_net.binom) > 1 and ret_net.binom[1] > 0:
                net_per_elem = ret_net.binom[1]

            if deg == 0:
                add_row([0] * num_cols, level_frame)
            elif len(halving_calls) >= 2 and net_per_elem > 0:
                # 2-branch divide-and-conquer with linear/merge net allocation:
                # Use exact {1, n, H(n), B(n)} identity B(n) - B(floor(n/2)) - B(ceil(n/2)) = n - 1
                row_elem = [0] * num_cols
                row_elem[1] = 1
                add_row(row_elem, net_per_elem)
                for n_k in (2, 4, 8, 16):
                    bn = eval_basis_at(deg, n_k)
                    bh = eval_basis_at(deg, n_k // 2)
                    add_row(
                        [bn[j] - 2 * bh[j] for j in range(num_cols)],
                        level_frame + net_per_elem * (n_k - 1),
                    )
            else:
                # Scoped / net-zero halving recursion (e.g. dc_weighted_sum or binary search):
                # Phi(n) - Phi(ceil(n/2)) >= level_frame -> H(n) pays O(log n)!
                # Step n=1 -> 0: q_1 + q_H >= level_frame (rules out B(n) paying for n=1)
                row_1 = [0] * num_cols
                row_1[1] = 1
                row_1[2] = 1
                add_row(row_1, level_frame)
                for n_k in (2, 4, 8, 16):
                    bn = eval_basis_at(deg, n_k)
                    bh = eval_basis_at(deg, n_k // 2)
                    add_row(
                        [bn[j] - bh[j] for j in range(num_cols)],
                        level_frame,
                    )

    def _explain_infeasible(
        self,
        fdef: FnDef,
        data: _FnAnalysisData,
        farkas_y: List[int],
        exceeded_deg_needed: Optional[int] = None,
    ) -> Tuple[str, str]:
        if data.unbounded_loop_reason is not None:
            fix = data.unbounded_loop_fix or (
                "Fix: clamp the loop bound with '0..min(count, MAX_CAP)' "
                "or add a guard 'if count <= MAX_CAP { ... }'"
            )
            return (
                f"AARA verification failed in `{fdef.name}`: {data.unbounded_loop_reason}; "
                f"Farkas witness y={farkas_y}",
                fix,
            )
        if data.negative_vararray_cap_span is not None:
            cap_label = (
                f"`{data.negative_vararray_cap_expr}` "
                if data.negative_vararray_cap_expr
                else ""
            )
            return (
                f"AARA verification failed in `{fdef.name}`: VarArray capacity {cap_label}may be negative; "
                f"Farkas witness y={farkas_y}",
                "Fix: ensure the VarArray capacity is a non-negative constant or guarded non-negative bound",
            )
        if data.invalid_poly_span is not None:
            cap_expr = data.invalid_poly_expr or "count"
            kind_label = data.invalid_poly_kind or "dynamic allocation"
            return (
                f"AARA verification failed in `{fdef.name}`: {kind_label} capacity `{cap_expr}` "
                "depends on runtime/unbounded value with no static upper cap; "
                f"Farkas witness y={farkas_y}",
                f"Fix: clamp the bound with 'min({cap_expr}, MAX_CAP)' or add a guard 'if {cap_expr} <= MAX_CAP {{ ... }}'",
            )
        if data.rec_calls:
            if not data.has_base_case:
                return (
                    f"AARA verification failed in `{fdef.name}`: recursive function lacks a terminating base case; "
                    f"Farkas witness y={farkas_y}",
                    "Fix: add a non-recursive base case (e.g. 'if n <= 0 { return ... }') before the recursive call",
                )
            p_idx = data.size_param_idx
            for rc in data.rec_calls:
                if p_idx is None or p_idx >= len(rc.arg_rels):
                    return (
                        f"AARA verification failed in `{fdef.name}`: recursion without decreasing size parameter; "
                        f"Farkas witness y={farkas_y}",
                        "Fix: pass a strictly decreasing integer/structural size parameter or annotate #[aara(n = <param>)]",
                    )
                rel = rc.arg_rels[p_idx]
                if rel.kind not in (
                    "n_minus_const",
                    "n_half_floor",
                    "n_half_ceil",
                    "subterm",
                ):
                    sp = data.size_param or "n"
                    return (
                        f"AARA verification failed in `{fdef.name}`: non-decreasing self-recursion on `{sp}` "
                        f"(relation={rel.kind}); Farkas witness y={farkas_y}",
                        f"Fix: pass a strictly smaller argument on recursive calls (e.g. '{sp} - 1' or '{sp} / 2')",
                    )
        if data.budget_bytes is not None:
            return (
                f"AARA stack budget {data.budget_bytes} B in `{fdef.name}` is strictly below LP minimum; "
                f"Farkas witness y={farkas_y}",
                "Fix: increase #[aara(budget = ...)] or move temporary allocations into a nested 'region { ... }' block",
            )
        if exceeded_deg_needed is not None:
            return (
                f"AARA degree-{data.degree} LP infeasible for `{fdef.name}`: "
                f"required potential degree {exceeded_deg_needed} exceeds #[aara(deg = {data.degree})]; "
                f"Farkas witness y={farkas_y}",
                f"Fix: raise #[aara(deg = {exceeded_deg_needed})] or cap allocations inside 'region {{ ... }}' with 'min(..., MAX_CAP)'",
            )
        return (
            f"AARA degree-{data.degree} LP infeasible for `{fdef.name}`; "
            f"Farkas witness y={farkas_y}",
            "Fix: cap loop bounds with '0..min(count, MAX_CAP)', add a guard 'if count <= MAX_CAP { ... }', or scope temporaries in 'region { ... }'",
        )

    @staticmethod
    def _format_potential_desc(
        bnames: List[str], coeffs: List[Fraction], var_name: str
    ) -> str:
        terms: List[str] = []
        for bname, c in zip(bnames, coeffs):
            if c == 0:
                continue
            c_str = str(c) if c.denominator == 1 else f"({c.numerator}/{c.denominator})"
            if bname == "1":
                terms.append(c_str)
            elif bname == "n":
                terms.append(f"{var_name}" if c == 1 else f"{c_str}*{var_name}")
            elif bname == "H":
                terms.append(f"H({var_name})" if c == 1 else f"{c_str}*H({var_name})")
            elif bname == "B":
                terms.append(f"B({var_name})" if c == 1 else f"{c_str}*B({var_name})")
            else:
                k = bname[1:]
                terms.append(
                    f"C({var_name},{k})" if c == 1 else f"{c_str}*C({var_name},{k})"
                )
        return " + ".join(terms) if terms else "0"


# ============================================================================
# 8. AST Body Walker (Trace Extraction, While-Variant & Recursion Analysis)
# ============================================================================


_CMP_UP = ("<", "<=")
_CMP_DOWN = (">", ">=")


def _cmp_conjuncts(cond: Expr) -> List[Tuple[str, Expr, Expr]]:
    if isinstance(cond, ChainedCmpExpr):
        return [(op, cond.operands[i], cond.operands[i + 1]) for i, op in enumerate(cond.ops)]
    if isinstance(cond, BinExpr):
        if cond.op == "&&":
            return _cmp_conjuncts(cond.left) + _cmp_conjuncts(cond.right)
        return [(cond.op, cond.left, cond.right)]
    return []


def _counter_expr(cond: Expr, vname: str) -> Expr:
    return next(
        lhs for _, lhs, _ in _cmp_conjuncts(cond) if isinstance(lhs, IdentExpr) and lhs.name == vname
    )


def _max_step(node: Any, vname: str) -> Optional[int]:
    """Largest total `+=` / `-=` applied to `vname` on one path, or None if unbounded."""
    if isinstance(node, (tuple, list)):
        total = 0
        for child in node:
            step = _max_step(child, vname)
            if step is None:
                return None
            total += step
        return total
    if not is_dataclass(node) or isinstance(node, SourceSpan):
        return 0
    if isinstance(node, AssignStmt) and isinstance(node.target, IdentExpr) and node.target.name == vname:
        op, amount = node.op, node.value
        if op is None and isinstance(amount, BinExpr):
            op, left, right = amount.op, amount.left, amount.right
            if isinstance(right, IdentExpr) and right.name == vname and op == "+":
                left, right = right, left
            if not (isinstance(left, IdentExpr) and left.name == vname):
                return None
            amount = right
        if op in ("/", ">>"):
            return 0
        if op in ("+", "-") and isinstance(amount, LitExpr) and isinstance(amount.value, int):
            return amount.value
        return None
    if isinstance(node, (IfExpr, MatchExpr)):
        arms = (
            [node.then_block, node.else_branch]
            if isinstance(node, IfExpr)
            else [arm.body for arm in node.arms]
        )
        steps = [_max_step(arm, vname) for arm in arms]
        rest = [node.cond, node.cond_inits] if isinstance(node, IfExpr) else [node.scrutinee]
        head = _max_step(rest, vname)
        if head is None or any(x is None for x in steps):
            return None
        return head + max(steps, default=0)
    total = _max_step([getattr(node, f.name) for f in fields(node)], vname)
    if isinstance(node, (WhileStmt, ForStmt, ParForStmt)) and total != 0:
        return None
    return total


def _halves(node: Any, vname: str) -> bool:
    if isinstance(node, (tuple, list)):
        return any(_halves(c, vname) for c in node)
    if not is_dataclass(node) or isinstance(node, SourceSpan):
        return False
    if isinstance(node, AssignStmt) and isinstance(node.target, IdentExpr) and node.target.name == vname:
        op = node.op or (node.value.op if isinstance(node.value, BinExpr) else None)
        return op in ("/", ">>")
    return any(_halves(getattr(node, f.name), vname) for f in fields(node))


def _counter_can_stall(tc: Any, cond: Expr, body: Block, vname: str, direction: str) -> bool:
    """True if the syntactic variant may fail: the counter wraps past an end of its
    unsigned type, or a halving reaches zero and the condition still holds."""
    wanted = _CMP_UP if direction == "up" else _CMP_DOWN
    bounds = [
        (op, lhs, rhs)
        for op, lhs, rhs in _cmp_conjuncts(cond)
        if op in wanted and isinstance(lhs, IdentExpr) and lhs.name == vname
    ]
    if not bounds:
        return False  # `v + k < n` and `v * v < n` are only accepted on signed types
    ty = tc.type_of(bounds[0][1])
    unsigned = ty is not None and is_unsigned_int_type(ty)
    halving = direction == "down" and _halves(body, vname)
    if not unsigned and not halving:
        return False  # signed overflow already traps
    step = _max_step(body, vname)
    for op, _, rhs in bounds:
        bound = rhs.value if isinstance(rhs, LitExpr) and isinstance(rhs.value, int) else None
        strict = op in ("<", ">")
        if halving and not strict and not (bound is not None and bound >= 1):
            continue
        if not unsigned:
            return False
        if step is None:
            continue
        if direction == "up":
            if strict and step <= 1:
                return False
            if bound is not None and bound - strict + step <= int_type_bounds(ty)[1]:
                return False
        else:
            floor = (bound or 0) + strict  # smallest value that enters the body
            if step <= floor:
                return False
    return True


_REPEATABLE_NODES = (
    AssignStmt,
    BinExpr,
    Block,
    BreakStmt,
    CastExpr,
    ChainedCmpExpr,
    ContinueStmt,
    ExprStmt,
    FieldExpr,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    ReturnStmt,
    SizeofExpr,
    TernaryExpr,
    UnaryExpr,
)


def _repeat_state(tc: Any, stmt: WhileStmt) -> Optional[Tuple[IdentExpr, ...]]:
    """The variables a `decreases(_)` loop changes, or None if they do not make
    up its whole state.

    A run-time repeat check is exact only if the next state depends on those
    variables and on memory the loop never writes: no call, no inner `while`,
    and every assignment goes to a plain integer or `bool` variable.
    """
    if stmt.cond_inits:
        return None
    state: Dict[str, IdentExpr] = {}

    def _scalar(e: Expr) -> bool:
        ty = tc.type_of(e)
        return ty is not None and (is_int_type(ty) or ty == BOOL_TY)

    def _walk(node: Any, local: Set[str]) -> bool:
        if isinstance(node, (tuple, list)):
            return all(_walk(c, local) for c in node)
        if not is_dataclass(node) or isinstance(node, SourceSpan):
            return True
        if not isinstance(node, _REPEATABLE_NODES):
            return False
        if isinstance(node, Block):
            inner = set(local)
            return _walk(node.stmts, inner) and _walk(node.tail_expr, inner)
        if isinstance(node, LetStmt):
            if not isinstance(node.bind, IdentBind) or not _walk(node.init, local):
                return False
            local.add(node.bind.name)
            return True
        if isinstance(node, ForStmt):
            return _walk((node.start, node.end), local) and _walk(node.body, local | {node.var})
        if isinstance(node, UnaryExpr) and node.op in ("&", "&mut"):
            return False
        if isinstance(node, AssignStmt):
            target = node.target
            if not isinstance(target, IdentExpr) or not _scalar(target):
                return False
            if target.name not in local:
                state.setdefault(target.name, target)
            return _walk(node.value, local)
        return all(_walk(getattr(node, f.name), local) for f in fields(node))

    if not _walk(stmt.cond, set()) or not _walk(stmt.body, set()) or not state:
        return None
    return tuple(state.values())


def _written_by_calls(tc: Any, node: Any) -> Set[str]:
    """Integer variables handed to a `&T` parameter somewhere under `node`: the
    callee may assign them, so nothing read off the caller's code holds for them."""
    out: Set[str] = set()

    def _name(e: Any) -> Optional[str]:
        if isinstance(e, UnaryExpr) and e.op in ("&", "&mut"):
            e = e.operand
        if not isinstance(e, IdentExpr):
            return None
        ty = tc.type_of(e)
        return e.name if ty is None or is_int_type(ty) else None

    def _walk(n: Any) -> None:
        if isinstance(n, (tuple, list)):
            for c in n:
                _walk(c)
            return
        if not is_dataclass(n) or isinstance(n, SourceSpan):
            return
        if isinstance(n, UnaryExpr) and n.op in ("&", "&mut") and _name(n) is not None:
            out.add(_name(n))
        if isinstance(n, CallExpr):
            ct = tc.call_targets.get(id(n))
            finfo = tc.fns.get(ct.name) if ct is not None else None
            if finfo is not None:
                args: List[Any] = list(n.args)
                if len(finfo.params) == len(args) + 1 and isinstance(n.callee, FieldExpr):
                    args.insert(0, n.callee.target)  # `k.f()` is `f(&k)`
                for param, arg in zip(finfo.params, args):
                    name = _name(arg)
                    if param.by_ref and name is not None:
                        out.add(name)
        for f in fields(n):
            _walk(getattr(n, f.name))

    _walk(node)
    return out


def _remainder_descent(tc: Any, stmt: WhileStmt) -> bool:
    """True iff every pass sets some variable `v` to a remainder by `v`, as in
    Euclid's `t := a % b; a = b; b = t`.

    `|x % v| < |v|` for every signed or unsigned `v` (and `v == 0` traps), so the
    magnitude of `v` strictly falls on each pass and the loop ends, whatever its
    condition. The assignment must be the only write to `v`, a statement of the
    loop body itself, with no `continue` able to skip it.
    """
    if stmt.cond_inits:
        return False
    written = _written_by_calls(tc, (stmt.cond, stmt.body))
    writes: Dict[str, int] = {}
    borrowed: Set[str] = set()

    def _scan(node: Any) -> None:
        if isinstance(node, (tuple, list)):
            for c in node:
                _scan(c)
            return
        if not is_dataclass(node) or isinstance(node, SourceSpan):
            return
        if isinstance(node, AssignStmt) and isinstance(node.target, IdentExpr):
            writes[node.target.name] = writes.get(node.target.name, 0) + 1
        elif isinstance(node, IfExpr):
            for ci in node.cond_inits:
                if not ci.is_decl:
                    writes[ci.name] = writes.get(ci.name, 0) + 1
        elif isinstance(node, WhileStmt):
            for ci in node.cond_inits:
                if not ci.is_decl:
                    writes[ci.name] = writes.get(ci.name, 0) + 1
        elif isinstance(node, UnaryExpr) and node.op in ("&", "&mut") and isinstance(node.operand, IdentExpr):
            borrowed.add(node.operand.name)
        for f in fields(node):
            _scan(getattr(node, f.name))

    _scan(stmt.body)

    def _skips(node: Any, inner_loop: bool) -> bool:
        """True iff `node` holds a `continue` that may target this loop."""
        if isinstance(node, (tuple, list)):
            return any(_skips(c, inner_loop) for c in node)
        if not is_dataclass(node) or isinstance(node, SourceSpan):
            return False
        if isinstance(node, ContinueStmt):
            return not inner_loop or node.label is not None
        inner = inner_loop or isinstance(node, (WhileStmt, ForStmt, ForEachStmt, ParForStmt))
        return any(_skips(getattr(node, f.name), inner) for f in fields(node))

    def _remainder_by(e: Expr, v: str) -> bool:
        return (
            isinstance(e, BinExpr)
            and e.op == "%"
            and isinstance(e.right, IdentExpr)
            and e.right.name == v
        )

    # Names that hold one value from here to the end of the pass: a `let` never
    # reassigned, or a variable with this statement as its only write.
    held: Dict[str, Expr] = {}
    for st in stmt.body.stmts:
        if _skips(st, False):
            return False
        if isinstance(st, LetStmt) and isinstance(st.bind, IdentBind) and not writes.get(st.bind.name):
            held[st.bind.name] = st.init
        if not isinstance(st, AssignStmt) or st.op not in (None, "=") or not isinstance(st.target, IdentExpr):
            continue
        v = st.target.name
        ty = tc.type_of(st.target)
        if writes.get(v) != 1 or v in written or v in borrowed or ty is None or not is_int_type(ty):
            continue
        value = st.value
        if isinstance(value, IdentExpr) and value.name in held:
            value = held[value.name]
        if _remainder_by(value, v) and tc.type_of(value) == ty:
            return True
        held[v] = st.value
    return False

def _grown_counters(cond: Expr, body: Block) -> Tuple[Expr, ...]:
    """`v >= 1` for each `v` that the condition bounds from above and the body
    multiplies (`v *= c` with `c >= 2`, or `v += v`)."""
    names = {
        lhs.name if op in _CMP_UP else rhs.name
        for op, lhs, rhs in _cmp_conjuncts(cond)
        if (op in _CMP_UP and isinstance(lhs, IdentExpr)) or (op in _CMP_DOWN and isinstance(rhs, IdentExpr))
    }

    def _grows(node: Any, name: str) -> bool:
        if isinstance(node, (tuple, list)):
            return any(_grows(c, name) for c in node)
        if not is_dataclass(node) or isinstance(node, SourceSpan):
            return False
        if isinstance(node, AssignStmt) and isinstance(node.target, IdentExpr) and node.target.name == name:
            v = node.value
            if node.op == "*" and isinstance(v, LitExpr) and isinstance(v.value, int) and v.value >= 2:
                return True
            if node.op == "+" and isinstance(v, IdentExpr) and v.name == name:
                return True
        return any(_grows(getattr(node, f.name), name) for f in fields(node))

    return tuple(
        BinExpr(
            op=">=",
            left=IdentExpr(name=name, span=cond.span),
            right=LitExpr(kind="int", value=1, suffix=None, span=cond.span),
            span=cond.span,
        )
        for name in sorted(names)
        if _grows(body, name)
    )


def _variant_candidates(cond: Expr) -> List[Expr]:
    """Rank functions suggested by the comparisons of a loop condition."""
    if isinstance(cond, BinExpr) and cond.op == "&&":
        return _variant_candidates(cond.left) + _variant_candidates(cond.right)
    if not isinstance(cond, BinExpr) or cond.op not in ("<", "<=", ">", ">=", "!="):
        return []

    def _is_zero(e: Expr) -> bool:
        return isinstance(e, LitExpr) and e.value == 0

    def _diff(hi: Expr, lo: Expr) -> Expr:
        if _is_zero(lo):
            return hi
        return BinExpr(op="-", left=hi, right=lo, span=cond.span)

    lhs, rhs = cond.left, cond.right
    if cond.op in ("<", "<="):
        return [_diff(rhs, lhs)]
    if cond.op in (">", ">="):
        return [_diff(lhs, rhs)]
    if _is_zero(rhs):
        return [lhs]
    return [_diff(rhs, lhs), _diff(lhs, rhs)]


def _shape(node: Any) -> Any:
    """An expression without its source positions, to compare two of them."""
    if is_dataclass(node):
        return (type(node).__name__, *(_shape(getattr(node, f.name)) for f in fields(node) if f.name != "span"))
    if isinstance(node, (tuple, list)):
        return tuple(_shape(v) for v in node)
    return node


def _reads_only(expr: Expr) -> bool:
    return all(
        isinstance(n, (IdentExpr, LitExpr, BinExpr, FieldExpr, IndexExpr, CastExpr))
        or (isinstance(n, UnaryExpr) and n.op in ("!", "-", "~"))
        for n in _nodes(expr)
        if isinstance(n, Expr)
    )


def _known_true(tc: Any, cond: Expr, holds: bool) -> List[Expr]:
    """The comparisons that are true when `cond` evaluates to `holds`."""
    if isinstance(cond, BinExpr) and cond.op == ("&&" if holds else "||"):
        return _known_true(tc, cond.left, holds) + _known_true(tc, cond.right, holds)
    if holds:
        return [cond]
    opposite = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}.get(
        cond.op if isinstance(cond, BinExpr) else ""
    )
    if opposite is None:
        return []
    ty = tc.type_of(cond.left)
    if opposite not in ("==", "!=") and (ty is None or not is_int_type(ty)):
        return []  # a NaN is on neither side of an ordering
    return [replace(cond, op=opposite)]


def _entered_loops(tc: Any, cond: Expr, body: Block) -> Set[int]:
    """The `while` loops of `body` that are sure to run at least once: each part
    of their condition was tested on the way to them, by the outer condition or
    by an `if` that leaves (`continue`, `break`, `return`), and only new
    variables have been bound since."""
    entered: Set[int] = set()
    known = {_shape(c): c for c in _known_true(tc, cond, True)} if _reads_only(cond) else {}
    for st in body.stmts:
        branch = st.expr if isinstance(st, ExprStmt) else None
        if isinstance(st, WhileStmt):
            if not st.cond_inits and _reads_only(st.cond):
                if all(_shape(c) in known for c in _known_true(tc, st.cond, True)):
                    entered.add(id(st))
            known = {}
        elif isinstance(st, LetStmt) and st.init is not None and _reads_only(st.init):
            new = {n.name for n in _nodes(st.bind) if isinstance(n, IdentBind)}
            known = {
                k: c for k, c in known.items()
                if not any(isinstance(n, IdentExpr) and n.name in new for n in _nodes(c))
            }
        elif (
            isinstance(branch, IfExpr)
            and branch.else_branch is None
            and not branch.cond_inits
            and _reads_only(branch.cond)
            and branch.then_block.stmts
            and isinstance(branch.then_block.stmts[-1], (ContinueStmt, BreakStmt, ReturnStmt))
            and branch.then_block.tail_expr is None
        ):
            known.update((_shape(c), c) for c in _known_true(tc, branch.cond, False))
        else:
            known = {}
    return entered


def _never_negative(tc: Any, e: Expr) -> bool:
    """`e` cannot be below zero: an unsigned value that a cast keeps whole, a mask,
    a remainder of an unsigned value, or a sum of such."""
    if isinstance(e, LitExpr):
        return e.kind == "int" and isinstance(e.value, int) and e.value >= 0
    ty = tc.type_of(e)
    if ty is None or not is_int_type(ty):
        return False
    low, high = int_type_bounds(ty)
    if isinstance(e, CastExpr):
        inner: Optional[Expr] = e.expr
    elif isinstance(e, CallExpr) and len(e.args) == 1 and getattr(tc.call_targets.get(id(e)), "kind", "") == "builtin":
        inner = e.args[0] if isinstance(e.callee, IdentExpr) and e.callee.name in ("i32", "i64", "u32", "u64") else None
        if inner is None:
            return False
    else:
        inner = None
    if inner is not None:
        it = tc.type_of(inner)
        if it is None or not is_int_type(it):
            return False
        if is_unsigned_int_type(it) and int_type_bounds(it)[1] <= high:
            return True
        if isinstance(inner, BinExpr) and inner.op in ("&", "%"):
            mask = inner.right
            if isinstance(mask, LitExpr) and isinstance(mask.value, int) and 0 <= mask.value <= high:
                return inner.op == "&" or is_unsigned_int_type(it)
        return False
    if low == 0:
        return True
    if isinstance(e, BinExpr) and e.op == "&":
        return any(_never_negative(tc, side) for side in (e.left, e.right) if isinstance(side, LitExpr))
    if isinstance(e, BinExpr) and e.op == "+":
        return _never_negative(tc, e.left) and _never_negative(tc, e.right)
    return False


class _FnBodyWalker:
    """Walks a function body to extract symbolic stack traces, loop bounds, and recursive calls."""

    def __init__(
        self,
        *,
        verifier: _AaraVerifier,
        fdef: FnDef,
        size_param: Optional[str],
        size_param_idx: Optional[int],
        size_param_kind: str,
        degree: int,
        budget_bytes: Optional[int],
    ) -> None:
        self.v = verifier
        self.tc = verifier.tc
        self.fdef = fdef
        self.size_param = size_param
        self.size_param_idx = size_param_idx
        self.size_param_kind = size_param_kind
        self.degree = degree
        self.budget_bytes = budget_bytes

        self.int_rels: Dict[str, _IntRelation] = {}
        self.nonneg_vars: Set[str] = set()
        self.pos_vars: Set[str] = set()
        self.rel_guards: Set[Tuple[str, str, str]] = set()
        self.midpoints: Dict[str, Tuple[str, str]] = {}
        self._entered: Set[int] = set()  # inner loops of the `while` being checked
        self.var_offsets: Dict[str, Tuple[str, int]] = {}
        self.arr_caps: Dict[str, _SymPoly] = {}
        self.struct_sizes: Dict[str, _SymPoly] = {}
        self.vm_arrs: Set[str] = set()
        self.subterm_of: Dict[str, str] = {}
        self.rec_calls: List[_RecCallRecord] = []
        self.has_base_case: bool = False
        self.unbounded_loop_span: Optional[SourceSpan] = None
        self.unbounded_loop_cost: _SymPoly = _SymPoly.zero()
        self.unbounded_loop_reason: Optional[str] = None
        self.unbounded_loop_expr: Optional[str] = None
        self.unbounded_loop_fix: Optional[str] = None
        self.negative_vararray_cap_span: Optional[SourceSpan] = None
        self.negative_vararray_cap_expr: Optional[str] = None
        self.invalid_poly_span: Optional[SourceSpan] = None
        self.invalid_poly_expr: Optional[str] = None
        self.invalid_poly_kind: Optional[str] = None
        self.decoupled_rankings: List[Dict[str, Any]] = []
        self._in_halving_guard: bool = False
        self._in_base_guard: bool = False
        self._live_net: _SymPoly = _SymPoly.zero()

        finfo = self.tc.fns.get(fdef.name)
        if finfo is not None:
            for p in finfo.params:
                if is_unsigned_int_type(p.ty):
                    self.nonneg_vars.add(p.name)

        if size_param is not None:
            if size_param_kind == "int":
                self.int_rels[size_param] = _IntRelation(
                    "param_n", poly=_SymPoly.var_n(1)
                )
            elif size_param_kind == "vararray":
                self.arr_caps[size_param] = _SymPoly.var_n(1)
            elif size_param_kind == "structural":
                self.struct_sizes[size_param] = _SymPoly.var_n(1)

        self._has_rec_call: bool = self._block_has_rec_call(fdef.body)
        for req in fdef.requires:
            self._apply_upper_bounds(req, negate=False)

    def analyze(self) -> _FnAnalysisData:
        trace, always_ret = self._walk_block(self.fdef.body, is_region=False)
        if not self.rec_calls:
            self.has_base_case = True
        elif not always_ret and not self._block_has_rec_call(self.fdef.body):
            self.has_base_case = True
        elif not self.has_base_case and self._has_nonrecursive_return_path(self.fdef.body):
            self.has_base_case = True
        return _FnAnalysisData(
            fn_name=self.fdef.name,
            size_param=self.size_param,
            size_param_idx=self.size_param_idx,
            size_param_kind=self.size_param_kind,
            degree=self.degree,
            budget_bytes=self.budget_bytes,
            trace=trace,
            rec_calls=self.rec_calls,
            has_base_case=self.has_base_case,
            unbounded_loop_span=self.unbounded_loop_span,
            unbounded_loop_cost=self.unbounded_loop_cost,
            unbounded_loop_reason=self.unbounded_loop_reason,
            negative_vararray_cap_span=self.negative_vararray_cap_span,
            invalid_poly_span=self.invalid_poly_span,
            unbounded_loop_expr=self.unbounded_loop_expr,
            unbounded_loop_fix=self.unbounded_loop_fix,
            invalid_poly_expr=self.invalid_poly_expr,
            invalid_poly_kind=self.invalid_poly_kind,
            negative_vararray_cap_expr=self.negative_vararray_cap_expr,
            decoupled_rankings=tuple(self.decoupled_rankings),
        )

    def _has_nonrecursive_return_path(self, block: Block) -> bool:
        """Return True iff there exists a control-flow path exiting `block` without self-recursion."""
        for st in block.stmts:
            if isinstance(st, ReturnStmt):
                return not self._block_has_rec_call(st.value)
            if isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr):
                ife = st.expr
                if self._block_has_rec_call(ife.cond) or any(
                    self._block_has_rec_call(ci.init) for ci in ife.cond_inits
                ):
                    return False
                then_has_nr_ret = self._block_has_nonrec_early_return(ife.then_block)
                if then_has_nr_ret:
                    return True
                if ife.else_branch is not None:
                    if isinstance(ife.else_branch, Block):
                        if self._block_has_nonrec_early_return(ife.else_branch):
                            return True
                    elif not self._block_has_rec_call(ife.else_branch) and self._expr_always_returns(ife.else_branch):
                        return True
                    # If both branches always return and neither has a non-recursive return, no fallthrough
                    if self._block_always_returns(ife.then_block) and (
                        self._block_always_returns(ife.else_branch)
                        if isinstance(ife.else_branch, Block)
                        else self._expr_always_returns(ife.else_branch)
                    ):
                        return False
                # Otherwise, at least one branch may fall through without recursing if its condition isn't taken
                # Check if skipping/falling through skips recursion:
                if ife.else_branch is None:
                    continue  # Taking implicit else skips the `if` body and continues!
                # Two-armed if where at least one arm falls through without recursing:
                then_fall_nr = (not self._block_always_returns(ife.then_block)) and (
                    not self._block_has_rec_call(ife.then_block)
                )
                else_fall_nr = (
                    (not self._block_always_returns(ife.else_branch))
                    if isinstance(ife.else_branch, Block)
                    else (not self._expr_always_returns(ife.else_branch))
                ) and (not self._block_has_rec_call(ife.else_branch))
                if then_fall_nr or else_fall_nr:
                    continue
                return False
            if self._stmt_has_rec_call(st):
                return False
        if block.tail_expr is not None:
            te = block.tail_expr
            if isinstance(te, IfExpr):
                if self._block_has_rec_call(te.cond):
                    return False
                if self._has_nonrecursive_return_path(te.then_block):
                    return True
                if te.else_branch is None:
                    return True
                if isinstance(te.else_branch, Block):
                    return self._has_nonrecursive_return_path(te.else_branch)
                return not self._block_has_rec_call(te.else_branch)
            return not self._block_has_rec_call(te)
        return True

    def _block_has_nonrec_early_return(self, block: Block) -> bool:
        for st in block.stmts:
            if isinstance(st, ReturnStmt):
                return not self._block_has_rec_call(st.value)
            if self._stmt_has_rec_call(st):
                return False
        return False

    def _block_has_rec_call(self, expr: Optional[Expr]) -> bool:
        if expr is None:
            return False
        if isinstance(expr, CallExpr):
            ct = self.tc.call_targets.get(id(expr))
            if ct is not None and ct.kind == "fn" and ct.name == self.fdef.name:
                return True
            return any(self._block_has_rec_call(a) for a in expr.args)
        if isinstance(expr, Block):
            return any(self._stmt_has_rec_call(s) for s in expr.stmts) or self._block_has_rec_call(expr.tail_expr)
        if isinstance(expr, (RegionExpr, RawBlockExpr)):
            return self._block_has_rec_call(expr.body)
        if isinstance(expr, IfExpr):
            return (
                any(self._block_has_rec_call(ci.init) for ci in expr.cond_inits)
                or self._block_has_rec_call(expr.cond)
                or self._block_has_rec_call(expr.then_block)
                or self._block_has_rec_call(expr.else_branch)
            )
        if isinstance(expr, ChainedCmpExpr):
            return any(self._block_has_rec_call(opnd) for opnd in expr.operands)
        if isinstance(expr, TernaryExpr):
            return (
                self._block_has_rec_call(expr.cond)
                or self._block_has_rec_call(expr.then_expr)
                or self._block_has_rec_call(expr.else_expr)
            )
        if isinstance(expr, MatchExpr):
            return any(self._block_has_rec_call(a.body) for a in expr.arms)
        if isinstance(expr, ParallelExpr):
            return (
                self._block_has_rec_call(expr.left)
                or self._block_has_rec_call(expr.right)
                or self._block_has_rec_call(expr.shared)
            )
        if isinstance(expr, ParReduceExpr):
            return (
                self._block_has_rec_call(expr.start)
                or self._block_has_rec_call(expr.end)
                or self._block_has_rec_call(expr.body)
            )
        if isinstance(expr, BinExpr):
            return self._block_has_rec_call(expr.left) or self._block_has_rec_call(expr.right)
        if isinstance(expr, UnaryExpr):
            return self._block_has_rec_call(expr.operand)
        return False

    def _stmt_has_rec_call(self, st: Stmt) -> bool:
        if isinstance(st, LetStmt):
            return self._block_has_rec_call(st.init) if st.init is not None else False
        if isinstance(st, BlockYieldStmt):
            return self._block_has_rec_call(st.value) if st.value is not None else False
        if isinstance(st, AssignStmt):
            return self._block_has_rec_call(st.value)
        if isinstance(st, WhileStmt):
            return (
                any(self._block_has_rec_call(ci.init) for ci in st.cond_inits)
                or self._block_has_rec_call(st.cond)
                or self._block_has_rec_call(st.body)
            )
        if isinstance(st, (ForStmt, ParForStmt)):
            return self._block_has_rec_call(st.body)
        if isinstance(st, ReturnStmt):
            return self._block_has_rec_call(st.value)
        if isinstance(st, ExprStmt):
            return self._block_has_rec_call(st.expr)
        return False

    def _eval_int_rel(self, expr: Expr) -> _IntRelation:
        if isinstance(expr, LitExpr) and expr.kind == "int" and isinstance(expr.value, int):
            return _IntRelation("const", val=expr.value, poly=_SymPoly.const(expr.value))
        if isinstance(expr, IdentExpr):
            if expr.name in self.int_rels:
                return self.int_rels[expr.name]
            if expr.name in self.subterm_of:
                return _IntRelation("subterm", root_param=self.subterm_of[expr.name])
            cinfo = self.tc.consts.get(expr.name)
            if cinfo is not None and cinfo.const_int is not None:
                return _IntRelation("const", val=cinfo.const_int, poly=_SymPoly.const(cinfo.const_int))
            return _IntRelation("unknown")
        if isinstance(expr, FieldExpr) and expr.field == "len":
            recv = expr.target
            recv_ty = self.tc.type_of(recv)
            if isinstance(recv_ty, FixedArrayTy):
                return _IntRelation("const", val=recv_ty.size, poly=_SymPoly.const(recv_ty.size))
            if isinstance(recv, IdentExpr) and recv.name in self.arr_caps:
                p = self.arr_caps[recv.name]
                if p == _SymPoly.var_n(1):
                    return _IntRelation("param_n", poly=p)
                return _IntRelation("poly", poly=p)
        if isinstance(expr, CastExpr):
            return self._eval_int_rel(expr.expr)
        if isinstance(expr, CallExpr):
            ct = self.tc.call_targets.get(id(expr))
            if ct is not None and ct.kind == "builtin" and ct.name == "min" and len(expr.args) == 2:
                rl = self._eval_int_rel(expr.args[0])
                rr = self._eval_int_rel(expr.args[1])
                if rl.kind == "const" and rr.kind == "const":
                    mval = min(rl.val, rr.val)
                    return _IntRelation("const", val=mval, poly=_SymPoly.const(mval))
                pl = self._try_rel_to_nonneg_sympoly(rl)
                pr = self._try_rel_to_nonneg_sympoly(rr)
                if pl is not None and pr is not None:
                    cl = pl.const_val()
                    cr = pr.const_val()
                    if cl is not None and cr is not None:
                        return _IntRelation("upper_bound", poly=_SymPoly.const(min(cl, cr)))
                    if cl is not None:
                        return _IntRelation("upper_bound", poly=pl)
                    if cr is not None:
                        return _IntRelation("upper_bound", poly=pr)
                    return _IntRelation("upper_bound", poly=pl)
                known = pl if pl is not None else pr
                if known is not None:
                    return _IntRelation("upper_bound", poly=known)
            if ct is not None and ct.kind == "builtin" and ct.name in ("len", "cap") and expr.args:
                arg0 = expr.args[0]
                arg0_ty = self.tc.type_of(arg0)
                if isinstance(arg0_ty, FixedArrayTy):
                    return _IntRelation("const", val=arg0_ty.size, poly=_SymPoly.const(arg0_ty.size))
                if isinstance(arg0, IdentExpr) and arg0.name in self.arr_caps:
                    p = self.arr_caps[arg0.name]
                    if p == _SymPoly.var_n(1):
                        return _IntRelation("param_n", poly=p)
                    return _IntRelation("poly", poly=p)
            if ct is not None and ct.kind == "method" and ct.name in ("len", "cap"):
                if isinstance(expr.callee, FieldExpr):
                    recv = expr.callee.target
                    recv_ty = self.tc.type_of(recv)
                    if isinstance(recv_ty, FixedArrayTy):
                        return _IntRelation("const", val=recv_ty.size, poly=_SymPoly.const(recv_ty.size))
                    if isinstance(recv, IdentExpr) and recv.name in self.arr_caps:
                        p = self.arr_caps[recv.name]
                        if p == _SymPoly.var_n(1):
                            return _IntRelation("param_n", poly=p)
                        return _IntRelation("poly", poly=p)
        if isinstance(expr, UnaryExpr) and expr.op == "-":
            r = self._eval_int_rel(expr.operand)
            if r.kind == "const":
                return _IntRelation("const", val=-r.val, poly=_SymPoly.const(-r.val))
            return _IntRelation("unknown")
        if (
            isinstance(expr, IfExpr)
            and not expr.then_block.stmts
            and expr.then_block.tail_expr is not None
            and expr.else_branch is not None
            and (not isinstance(expr.else_branch, Block) or not expr.else_branch.stmts)
        ):
            else_e: Optional[Expr] = (
                expr.else_branch.tail_expr
                if isinstance(expr.else_branch, Block)
                else expr.else_branch
            )
            if else_e is not None:
                rt = self._eval_int_rel(expr.then_block.tail_expr)
                re = self._eval_int_rel(else_e)
                pt = self._rel_to_nonneg_sympoly(rt, expr.then_block.tail_expr.span)
                pe = self._rel_to_nonneg_sympoly(re, else_e.span)
                if pt is not None and pe is not None:
                    return _IntRelation("poly", poly=pt.upper_bound(pe))
                # Sound `min(L, R)` bound: `if L < R { L } else { R }` <= L and <= R
                if isinstance(expr.cond, BinExpr):
                    def _same_simple(a: Expr, b: Expr) -> bool:
                        if isinstance(a, IdentExpr) and isinstance(b, IdentExpr):
                            return a.name == b.name
                        if (
                            isinstance(a, CallExpr)
                            and isinstance(b, CallExpr)
                            and isinstance(a.callee, FieldExpr)
                            and isinstance(b.callee, FieldExpr)
                            and a.callee.field == b.callee.field
                            and not a.args
                            and not b.args
                        ):
                            return _same_simple(a.callee.target, b.callee.target)
                        return False

                    is_min = (
                        expr.cond.op in ("<", "<=")
                        and _same_simple(expr.cond.left, expr.then_block.tail_expr)
                        and _same_simple(expr.cond.right, else_e)
                    ) or (
                        expr.cond.op in (">", ">=")
                        and _same_simple(expr.cond.right, expr.then_block.tail_expr)
                        and _same_simple(expr.cond.left, else_e)
                    )
                    if is_min:
                        known = pt if pt is not None else pe
                        if known is not None:
                            return _IntRelation("upper_bound", poly=known)
            return _IntRelation("unknown")
        if isinstance(expr, BinExpr):
            rl = self._eval_int_rel(expr.left)
            rr = self._eval_int_rel(expr.right)
            if rl.kind == "const" and rr.kind == "const":
                if expr.op == "+":
                    v = rl.val + rr.val
                    return _IntRelation("const", val=v, poly=_SymPoly.const(v))
                if expr.op == "-":
                    v = rl.val - rr.val
                    return _IntRelation("const", val=v, poly=_SymPoly.const(v))
                if expr.op == "*":
                    v = rl.val * rr.val
                    return _IntRelation("const", val=v, poly=_SymPoly.const(v))
                if expr.op == "/" and rr.val != 0:
                    v = rl.val // rr.val
                    return _IntRelation("const", val=v, poly=_SymPoly.const(v))
            if expr.op == "+":
                if rl.kind == "param_n" and rr.kind == "const":
                    if rr.val == 0:
                        return rl
                    if rr.val > 0:
                        return _IntRelation("n_plus_const", val=rr.val)
                    return _IntRelation("n_minus_const", val=-rr.val)
                if rr.kind == "param_n" and rl.kind == "const":
                    if rl.val == 0:
                        return rr
                    if rl.val > 0:
                        return _IntRelation("n_plus_const", val=rl.val)
                    return _IntRelation("n_minus_const", val=-rl.val)
                if rl.poly is not None and rr.poly is not None:
                    if (rl.kind != "const" or rl.val >= 0) and (rr.kind != "const" or rr.val >= 0):
                        if rl.kind == "upper_bound" or rr.kind == "upper_bound":
                            return _IntRelation("upper_bound", poly=rl.poly + rr.poly)
                        return _IntRelation("poly", poly=rl.poly + rr.poly)
            if expr.op == "-":
                if rl.kind == "param_n" and rr.kind == "const":
                    if rr.val == 0:
                        return rl
                    if rr.val > 0:
                        return _IntRelation("n_minus_const", val=rr.val)
                    return _IntRelation("n_plus_const", val=-rr.val)
                if rl.kind == "param_n" and rr.kind == "n_half_floor":
                    return _IntRelation("n_half_ceil")
                if rl.kind == "n_minus_const" and rr.kind == "const" and rr.val >= 0:
                    return _IntRelation("n_minus_const", val=rl.val + rr.val)
                if rl.kind == "upper_bound" and rl.poly is not None and rr.kind == "const" and rr.val >= 0:
                    c_u = rl.poly.const_val()
                    if c_u is not None:
                        return _IntRelation("upper_bound", poly=_SymPoly.const(max(0, c_u - rr.val)))
                    return rl
            if expr.op == "*":
                if rl.poly is not None and rr.poly is not None:
                    l_nonneg_poly = rl.poly.binom[0] >= 0 if rl.poly.is_const() else True
                    r_nonneg_poly = rr.poly.binom[0] >= 0 if rr.poly.is_const() else True
                    if l_nonneg_poly and r_nonneg_poly:
                        if rl.kind == "upper_bound" or rr.kind == "upper_bound":
                            # Multiplying an upper bound is sound iff at least one factor is proven >= 0:
                            # a >= 0 and b <= U_b (U_b >= 0) => a * b <= U_a * U_b even if b < 0.
                            if self._is_expr_nonneg(expr.left, rl) or self._is_expr_nonneg(expr.right, rr):
                                return _IntRelation("upper_bound", poly=rl.poly.mul_poly(rr.poly))
                        else:
                            return _IntRelation("poly", poly=rl.poly.mul_poly(rr.poly))
            if expr.op == "/" and rr.kind == "const" and rr.val >= 2:
                if rl.kind == "param_n":
                    return _IntRelation("n_half_floor")
                if rl.kind == "n_minus_const" and rl.val >= 0:
                    return _IntRelation("n_half_floor")
            if expr.op == ">>" and rr.kind == "const" and rr.val >= 1:
                if rl.kind == "param_n":
                    return _IntRelation("n_half_floor")
        return _IntRelation("unknown")

    def _is_expr_nonneg(
        self, expr: Expr, rel: Optional[_IntRelation] = None
    ) -> bool:
        """Return True iff `expr` is statically guaranteed to evaluate to >= 0."""
        ty = self.tc.type_of(expr)
        if is_unsigned_int_type(ty):
            return True
        r = rel if rel is not None else self._eval_int_rel(expr)
        if r.kind == "const" and r.val >= 0:
            return True
        if isinstance(expr, IdentExpr) and (expr.name in self.nonneg_vars or expr.name in self.pos_vars):
            return True
        if isinstance(expr, CastExpr):
            if is_unsigned_int_type(self.tc.type_of(expr.expr)):
                return True
            return self._is_expr_nonneg(expr.expr)
        if isinstance(expr, FieldExpr) and expr.field == "len":
            return True
        if isinstance(expr, CallExpr):
            ct = self.tc.call_targets.get(id(expr))
            if ct is not None and ct.kind in ("builtin", "method") and ct.name in ("len", "cap"):
                return True
            if ct is not None and ct.kind == "builtin" and ct.name == "min" and len(expr.args) == 2:
                return self._is_expr_nonneg(expr.args[0]) and self._is_expr_nonneg(expr.args[1])
        if isinstance(expr, BinExpr) and expr.op in ("+", "*"):
            return self._is_expr_nonneg(expr.left) and self._is_expr_nonneg(expr.right)
        return False

    def _is_expr_pos(self, expr: Expr, rel: Optional[_IntRelation] = None) -> bool:
        """Return True iff `expr` is statically provably `>= 1`."""
        r = rel if rel is not None else self._eval_int_rel(expr)
        if r.kind == "const" and r.val >= 1:
            return True
        if isinstance(expr, IdentExpr) and expr.name in self.pos_vars:
            return True
        if isinstance(expr, CastExpr):
            return self._is_expr_pos(expr.expr)
        if isinstance(expr, BinExpr):
            if expr.op == "+":
                return (
                    (self._is_expr_pos(expr.left) and self._is_expr_nonneg(expr.right))
                    or (self._is_expr_nonneg(expr.left) and self._is_expr_pos(expr.right))
                )
            if expr.op == "*":
                return self._is_expr_pos(expr.left) and self._is_expr_pos(expr.right)
        return False

    def _extract_pos_vars(
        self, cond: Expr, *, negate: bool = False
    ) -> Set[str]:
        """Extract variables statically proven `>= 1` under `cond` (or `not cond` if `negate`)."""
        out: Set[str] = set()

        def _rhs_is_pos_lb(e: Expr, strict: bool) -> bool:
            r = self._eval_int_rel(e)
            if r.kind == "const":
                return r.val >= (0 if strict else 1)
            if strict:
                return self._is_expr_nonneg(e, r)
            return self._is_expr_pos(e, r)

        def _check_cmp(left: Expr, op: str, right: Expr) -> None:
            if not negate:
                if op in (">=", ">") and isinstance(left, IdentExpr) and _rhs_is_pos_lb(right, op == ">"):
                    out.add(left.name)
                elif op in ("<=", "<") and isinstance(right, IdentExpr) and _rhs_is_pos_lb(left, op == "<"):
                    out.add(right.name)
                elif op == "==":
                    if isinstance(left, IdentExpr) and _rhs_is_pos_lb(right, False):
                        out.add(left.name)
                    if isinstance(right, IdentExpr) and _rhs_is_pos_lb(left, False):
                        out.add(right.name)
            else:
                if op in ("<", "<=") and isinstance(left, IdentExpr) and _rhs_is_pos_lb(right, op == "<="):
                    out.add(left.name)
                elif op in (">", ">=") and isinstance(right, IdentExpr) and _rhs_is_pos_lb(left, op == ">="):
                    out.add(right.name)

        if isinstance(cond, UnaryExpr) and cond.op in ("!", "not"):
            return self._extract_pos_vars(cond.operand, negate=not negate)
        if isinstance(cond, BinExpr):
            if not negate and cond.op in ("&&", "and"):
                out |= self._extract_pos_vars(cond.left, negate=False)
                out |= self._extract_pos_vars(cond.right, negate=False)
                return out
            if negate and cond.op in ("||", "or"):
                out |= self._extract_pos_vars(cond.left, negate=True)
                out |= self._extract_pos_vars(cond.right, negate=True)
                return out
            _check_cmp(cond.left, cond.op, cond.right)
        elif isinstance(cond, ChainedCmpExpr) and not negate:
            for idx_op, op in enumerate(cond.ops):
                _check_cmp(cond.operands[idx_op], op, cond.operands[idx_op + 1])
        return out

    def _extract_rel_guards(
        self, cond: Expr, *, negate: bool = False
    ) -> Set[Tuple[str, str, str]]:
        """Extract simple pairwise integer ordering facts `(a, '<'|'<=', b)` from `cond`."""
        out: Set[Tuple[str, str, str]] = set()

        def _check_cmp(left: Expr, op: str, right: Expr) -> None:
            if not (isinstance(left, IdentExpr) and isinstance(right, IdentExpr)):
                return
            a, b = left.name, right.name
            if not negate:
                if op == "<":
                    out.add((a, "<", b))
                elif op == "<=":
                    out.add((a, "<=", b))
                elif op == ">":
                    out.add((b, "<", a))
                elif op == ">=":
                    out.add((b, "<=", a))
                elif op == "==":
                    out.add((a, "<=", b))
                    out.add((b, "<=", a))
            else:
                if op == ">=":
                    out.add((a, "<", b))
                elif op == ">":
                    out.add((a, "<=", b))
                elif op == "<=":
                    out.add((b, "<", a))
                elif op == "<":
                    out.add((b, "<=", a))

        if isinstance(cond, UnaryExpr) and cond.op in ("!", "not"):
            return self._extract_rel_guards(cond.operand, negate=not negate)
        if isinstance(cond, BinExpr):
            if not negate and cond.op in ("&&", "and"):
                out |= self._extract_rel_guards(cond.left, negate=False)
                out |= self._extract_rel_guards(cond.right, negate=False)
                return out
            if negate and cond.op in ("||", "or"):
                out |= self._extract_rel_guards(cond.left, negate=True)
                out |= self._extract_rel_guards(cond.right, negate=True)
                return out
            _check_cmp(cond.left, cond.op, cond.right)
        elif isinstance(cond, ChainedCmpExpr) and not negate:
            for idx_op, op in enumerate(cond.ops):
                _check_cmp(cond.operands[idx_op], op, cond.operands[idx_op + 1])
        return out

    def _detect_midpoint(self, expr: Expr) -> Optional[Tuple[str, str]]:
        """Detect `lo + (hi - lo) / 2`, `lo + ((hi - lo) >> 1)`, `(lo + hi) / 2`, or `(lo + hi) >> 1`."""
        def _is_half_diff(e: Expr) -> Optional[Tuple[str, str]]:
            if isinstance(e, BinExpr) and (
                (e.op == "/" and isinstance(e.right, LitExpr) and e.right.kind == "int" and e.right.value == 2)
                or (e.op == ">>" and isinstance(e.right, LitExpr) and e.right.kind == "int" and e.right.value == 1)
            ):
                if isinstance(e.left, BinExpr) and e.left.op == "-":
                    if isinstance(e.left.left, IdentExpr) and isinstance(e.left.right, IdentExpr):
                        return (e.left.right.name, e.left.left.name)  # (lo, hi)
            return None

        if isinstance(expr, CastExpr):
            return self._detect_midpoint(expr.expr)
        if isinstance(expr, BinExpr) and expr.op == "+":
            if isinstance(expr.left, IdentExpr):
                hd = _is_half_diff(expr.right)
                if hd is not None and hd[0] == expr.left.name:
                    return hd
            if isinstance(expr.right, IdentExpr):
                hd = _is_half_diff(expr.left)
                if hd is not None and hd[0] == expr.right.name:
                    return hd
        if isinstance(expr, BinExpr) and (
            (expr.op == "/" and isinstance(expr.right, LitExpr) and expr.right.kind == "int" and expr.right.value == 2)
            or (expr.op == ">>" and isinstance(expr.right, LitExpr) and expr.right.kind == "int" and expr.right.value == 1)
        ):
            if isinstance(expr.left, BinExpr) and expr.left.op == "+":
                if isinstance(expr.left.left, IdentExpr) and isinstance(expr.left.right, IdentExpr):
                    a, b = expr.left.left.name, expr.left.right.name
                    if _AaraVerifier._guards_prove_lt(list(self.rel_guards), a, b):
                        return (a, b)
                    if _AaraVerifier._guards_prove_lt(list(self.rel_guards), b, a):
                        return (b, a)
        return None

    def _detect_var_offset(self, expr: Expr) -> Optional[Tuple[str, int]]:
        """Detect `v`, `v + k`, or `v - k` for tracking derived local variables."""
        if isinstance(expr, CastExpr):
            return self._detect_var_offset(expr.expr)
        if isinstance(expr, IdentExpr):
            if expr.name in self.var_offsets:
                return self.var_offsets[expr.name]
            return (expr.name, 0)
        if isinstance(expr, BinExpr) and expr.op in ("+", "-"):
            if isinstance(expr.right, LitExpr) and expr.right.kind == "int" and isinstance(expr.right.value, int):
                b = self._detect_var_offset(expr.left)
                if b is not None:
                    return (b[0], b[1] + (expr.right.value if expr.op == "+" else -expr.right.value))
            if expr.op == "+" and isinstance(expr.left, LitExpr) and expr.left.kind == "int" and isinstance(expr.left.value, int):
                b = self._detect_var_offset(expr.right)
                if b is not None:
                    return (b[0], b[1] + expr.left.value)
        return None

    def _apply_callee_ensures_guards(self, var_name: str, call: CallExpr) -> None:
        """Extract relational guards on `var_name` from `ensures(...)` on the called function."""
        ct = self.tc.call_targets.get(id(call))
        if ct is None or ct.kind != "fn":
            return
        callee_def = self.v.fn_defs.get(ct.name)
        callee_info = self.tc.fns.get(ct.name)
        if callee_def is None or callee_info is None or not callee_def.ensures:
            return
        subst: Dict[str, str] = {"result": var_name}
        for p, arg in zip(callee_info.params, call.args):
            if isinstance(arg, IdentExpr):
                subst[p.name] = arg.name
        for ens in callee_def.ensures:
            for a, op, b in self._extract_rel_guards(ens, negate=False):
                if a in subst and b in subst:
                    self.rel_guards.add((subst[a], op, subst[b]))
            if "result" in self._extract_pos_vars(ens, negate=False):
                self.pos_vars.add(var_name)
                self.nonneg_vars.add(var_name)
            if "result" in self._extract_nonneg_vars(ens, negate=False):
                self.nonneg_vars.add(var_name)

    def _try_rel_to_nonneg_sympoly(self, rel: _IntRelation) -> Optional[_SymPoly]:
        if rel.kind == "const":
            if rel.val < 0:
                return None
            return _SymPoly.const(rel.val)
        if rel.kind in ("param_n", "n_minus_const", "n_half_floor", "n_half_ceil"):
            return _SymPoly.var_n(1)
        if rel.kind == "n_plus_const":
            return _SymPoly.const(rel.val) + _SymPoly.var_n(1)
        if rel.kind in ("poly", "upper_bound") and rel.poly is not None:
            return rel.poly
        return None

    def _extract_upper_bounds(
        self, cond: Expr, *, negate: bool = False
    ) -> List[Tuple[str, _IntRelation]]:
        """Extract sound static upper bounds on variables from branch conditions like `count <= MAX_CAP`."""
        out: List[Tuple[str, _IntRelation]] = []

        def _ub_rel(rhs: Expr, strict: bool) -> Optional[_IntRelation]:
            rr = self._eval_int_rel(rhs)
            sp = self._try_rel_to_nonneg_sympoly(rr)
            if sp is None:
                return None
            cval = sp.const_val()
            if cval is not None:
                v = max(0, cval - 1) if strict else cval
                return _IntRelation("upper_bound", poly=_SymPoly.const(v))
            return _IntRelation("upper_bound", poly=sp)

        def _check_cmp(left: Expr, op: str, right: Expr) -> None:
            if not negate:
                if op in ("<=", "<") and isinstance(left, IdentExpr):
                    ub = _ub_rel(right, strict=(op == "<"))
                    if ub is not None:
                        out.append((left.name, ub))
                elif op in (">=", ">") and isinstance(right, IdentExpr):
                    ub = _ub_rel(left, strict=(op == ">"))
                    if ub is not None:
                        out.append((right.name, ub))
                elif op == "==":
                    if isinstance(left, IdentExpr):
                        ub = _ub_rel(right, strict=False)
                        if ub is not None:
                            out.append((left.name, ub))
                    if isinstance(right, IdentExpr):
                        ub = _ub_rel(left, strict=False)
                        if ub is not None:
                            out.append((right.name, ub))
            else:
                if op in (">", ">=") and isinstance(left, IdentExpr):
                    ub = _ub_rel(right, strict=(op == ">="))
                    if ub is not None:
                        out.append((left.name, ub))
                elif op in ("<", "<=") and isinstance(right, IdentExpr):
                    ub = _ub_rel(left, strict=(op == "<="))
                    if ub is not None:
                        out.append((right.name, ub))

        if isinstance(cond, UnaryExpr) and cond.op in ("!", "not"):
            return self._extract_upper_bounds(cond.operand, negate=not negate)
        if isinstance(cond, BinExpr):
            if not negate and cond.op in ("&&", "and"):
                out.extend(self._extract_upper_bounds(cond.left, negate=False))
                out.extend(self._extract_upper_bounds(cond.right, negate=False))
                return out
            if negate and cond.op in ("||", "or"):
                out.extend(self._extract_upper_bounds(cond.left, negate=True))
                out.extend(self._extract_upper_bounds(cond.right, negate=True))
                return out
            _check_cmp(cond.left, cond.op, cond.right)
        elif isinstance(cond, ChainedCmpExpr) and not negate:
            for idx_op, op in enumerate(cond.ops):
                _check_cmp(cond.operands[idx_op], op, cond.operands[idx_op + 1])
        return out

    def _extract_nonneg_vars(
        self, cond: Expr, *, negate: bool = False
    ) -> Set[str]:
        """Extract variables statically proven `>= 0` under `cond` (or `not cond` if `negate`)."""
        out: Set[str] = set()

        def _rhs_is_nonneg_lb(e: Expr, strict: bool) -> bool:
            r = self._eval_int_rel(e)
            if r.kind == "const":
                return r.val >= (-1 if strict else 0)
            return self._is_expr_nonneg(e, r)

        def _check_cmp(left: Expr, op: str, right: Expr) -> None:
            if not negate:
                if op in (">=", ">") and isinstance(left, IdentExpr) and _rhs_is_nonneg_lb(right, op == ">"):
                    out.add(left.name)
                elif op in ("<=", "<") and isinstance(right, IdentExpr) and _rhs_is_nonneg_lb(left, op == "<"):
                    out.add(right.name)
                elif op == "==":
                    if isinstance(left, IdentExpr) and _rhs_is_nonneg_lb(right, False):
                        out.add(left.name)
                    if isinstance(right, IdentExpr) and _rhs_is_nonneg_lb(left, False):
                        out.add(right.name)
            else:
                if op in ("<", "<=") and isinstance(left, IdentExpr) and _rhs_is_nonneg_lb(right, op == "<="):
                    out.add(left.name)
                elif op in (">", ">=") and isinstance(right, IdentExpr) and _rhs_is_nonneg_lb(left, op == ">="):
                    out.add(right.name)

        if isinstance(cond, UnaryExpr) and cond.op in ("!", "not"):
            return self._extract_nonneg_vars(cond.operand, negate=not negate)
        if isinstance(cond, BinExpr):
            if not negate and cond.op in ("&&", "and"):
                out |= self._extract_nonneg_vars(cond.left, negate=False)
                out |= self._extract_nonneg_vars(cond.right, negate=False)
                return out
            if negate and cond.op in ("||", "or"):
                out |= self._extract_nonneg_vars(cond.left, negate=True)
                out |= self._extract_nonneg_vars(cond.right, negate=True)
                return out
            _check_cmp(cond.left, cond.op, cond.right)
        elif isinstance(cond, ChainedCmpExpr) and not negate:
            for idx_op, op in enumerate(cond.ops):
                _check_cmp(cond.operands[idx_op], op, cond.operands[idx_op + 1])
        return out

    def _apply_upper_bounds(self, cond: Expr, *, negate: bool = False) -> None:
        for vname, ub_rel in self._extract_upper_bounds(cond, negate=negate):
            cur = self.int_rels.get(vname)
            if cur is None or cur.kind == "unknown":
                self.int_rels[vname] = ub_rel
            elif (
                cur.kind == "param_n"
                and ub_rel.poly is not None
                and ub_rel.poly.const_val() is not None
                and not self._has_rec_call
            ):
                self.int_rels[vname] = ub_rel
            elif (
                cur.kind == "upper_bound"
                and cur.poly is not None
                and ub_rel.poly is not None
            ):
                c_cur = cur.poly.const_val()
                c_new = ub_rel.poly.const_val()
                if c_cur is not None and c_new is not None and c_new < c_cur:
                    self.int_rels[vname] = ub_rel
        for vname in self._extract_nonneg_vars(cond, negate=negate):
            self.nonneg_vars.add(vname)
        for vname in self._extract_pos_vars(cond, negate=negate):
            self.pos_vars.add(vname)
            self.nonneg_vars.add(vname)
        self.rel_guards |= self._extract_rel_guards(cond, negate=negate)

    def _rel_to_nonneg_sympoly(
        self, rel: _IntRelation, span: SourceSpan, *, record_neg_cap: bool = False
    ) -> Optional[_SymPoly]:
        if rel.kind == "const":
            if rel.val < 0:
                if record_neg_cap and self.negative_vararray_cap_span is None:
                    self.negative_vararray_cap_span = span
                return None
            return _SymPoly.const(rel.val)
        if rel.kind == "param_n":
            return _SymPoly.var_n(1)
        if rel.kind == "n_minus_const":
            return _SymPoly.var_n(1)
        if rel.kind == "n_plus_const":
            return _SymPoly.const(rel.val) + _SymPoly.var_n(1)
        if rel.kind in ("n_half_floor", "n_half_ceil"):
            return _SymPoly.var_n(1)
        if rel.kind in ("poly", "upper_bound") and rel.poly is not None:
            return rel.poly
        return None

    def _cond_guards_gt_one(self, cond: Expr) -> bool:
        """True if `cond` is a base-case check like `n <= 1` or `n <= 0` or `n < 2`."""
        if self.size_param is None or not isinstance(cond, BinExpr):
            return False
        if isinstance(cond.left, IdentExpr) and cond.left.name == self.size_param:
            r = self._eval_int_rel(cond.right)
            if r.kind == "const":
                if cond.op == "<=" and r.val >= 0:
                    return True
                if cond.op == "<" and r.val >= 1:
                    return True
                if cond.op == "==" and r.val >= 0:
                    return True
        return False

    def _block_always_returns(self, b: Block) -> bool:
        for st in b.stmts:
            if isinstance(st, ReturnStmt):
                return True
            if isinstance(st, ExprStmt) and self._expr_always_returns(st.expr):
                return True
        if b.tail_expr is not None:
            return self._expr_always_returns(b.tail_expr)
        return False

    def _expr_always_returns(self, e: Expr) -> bool:
        if isinstance(e, Block):
            return self._block_always_returns(e)
        if isinstance(e, (RegionExpr, RawBlockExpr)):
            return self._block_always_returns(e.body)
        if isinstance(e, IfExpr) and e.else_branch is not None:
            tb = self._block_always_returns(e.then_block)
            eb = (
                self._block_always_returns(e.else_branch)
                if isinstance(e.else_branch, Block)
                else self._expr_always_returns(e.else_branch)
            )
            return tb and eb
        if isinstance(e, MatchExpr):
            return all(self._expr_always_returns(a.body) for a in e.arms)
        return False

    def _invalidate_vars(self, names: Set[str]) -> None:
        for mv in names:
            self.int_rels.pop(mv, None)
            self.nonneg_vars.discard(mv)
            self.pos_vars.discard(mv)
            self.arr_caps.pop(mv, None)
            self.struct_sizes.pop(mv, None)
            self.midpoints.pop(mv, None)
            self.var_offsets.pop(mv, None)
        if names:
            self.rel_guards = {
                (a, op, b) for (a, op, b) in self.rel_guards if a not in names and b not in names
            }
            self.midpoints = {
                m: (lo, hi) for m, (lo, hi) in self.midpoints.items()
                if m not in names and lo not in names and hi not in names
            }
            self.var_offsets = {
                v: (b, d) for v, (b, d) in self.var_offsets.items()
                if v not in names and b not in names
            }

    def _collect_mutated_outer_vars(
        self, node: Union[Block, Expr, Stmt], *, local_decls: Optional[Set[str]] = None
    ) -> Set[str]:
        """Collect all variable names assigned inside `node` that are not locally shadowed there."""
        mutated: Set[str] = set()

        def _bind_names(bind: LetBind) -> Set[str]:
            if isinstance(bind, IdentBind):
                return {bind.name}
            if isinstance(bind, TupleBind):
                res: Set[str] = set()
                for el in bind.elems:
                    res |= _bind_names(el)
                return res
            return set()

        def _pat_names(pat: Pattern) -> Set[str]:
            if isinstance(pat, VarPat):
                return {pat.name} if id(pat) not in self.tc.varpat_ctors else set()
            if isinstance(pat, CtorPat):
                res: Set[str] = set()
                for a in pat.args:
                    res |= _pat_names(a)
                return res
            if isinstance(pat, TuplePat):
                res = set()
                for el in pat.elems:
                    res |= _pat_names(el)
                return res
            return set()

        def _scan_b(b: Block, decls: Set[str]) -> None:
            bdecls = set(decls)
            for st in b.stmts:
                _scan_s(st, bdecls)
            if b.tail_expr is not None:
                _scan_e(b.tail_expr, bdecls)

        def _scan_s(st: Stmt, decls: Set[str]) -> None:
            if isinstance(st, LetStmt):
                if st.init is not None:
                    _scan_e(st.init, decls)
                decls |= _bind_names(st.bind)
            elif isinstance(st, BlockYieldStmt):
                if st.value is not None:
                    _scan_e(st.value, decls)
            elif isinstance(st, AssignStmt):
                _scan_e(st.target, decls)
                _scan_e(st.value, decls)
                if isinstance(st.target, IdentExpr) and st.target.name not in decls:
                    mutated.add(st.target.name)
            elif isinstance(st, (ForStmt, ParForStmt)):
                _scan_e(st.start, decls)
                _scan_e(st.end, decls)
                _scan_b(st.body, decls | {st.var})
            elif isinstance(st, WhileStmt):
                wdecls = set(decls)
                for ci in st.cond_inits:
                    _scan_e(ci.init, wdecls)
                    if ci.is_decl:
                        wdecls.add(ci.name)
                    elif ci.name not in wdecls:
                        mutated.add(ci.name)
                _scan_e(st.cond, wdecls)
                _scan_b(st.body, wdecls)
            elif isinstance(st, ReturnStmt):
                if st.value is not None:
                    _scan_e(st.value, decls)
            elif isinstance(st, ExprStmt):
                _scan_e(st.expr, decls)

        def _scan_e(e: Expr, decls: Set[str]) -> None:
            if isinstance(e, Block):
                _scan_b(e, decls)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _scan_b(e.body, decls)
            elif isinstance(e, IfExpr):
                idecls = set(decls)
                for ci in e.cond_inits:
                    _scan_e(ci.init, idecls)
                    if ci.is_decl:
                        idecls.add(ci.name)
                    elif ci.name not in idecls:
                        mutated.add(ci.name)
                _scan_e(e.cond, idecls)
                _scan_b(e.then_block, idecls)
                if isinstance(e.else_branch, Block):
                    _scan_b(e.else_branch, decls)
                elif e.else_branch is not None:
                    _scan_e(e.else_branch, decls)
            elif isinstance(e, MatchExpr):
                _scan_e(e.scrutinee, decls)
                for a in e.arms:
                    _scan_e(a.body, decls | _pat_names(a.pattern))
            elif isinstance(e, ParallelExpr):
                _scan_e(e.shared, decls)
                _scan_e(e.left, decls)
                _scan_e(e.right, decls)
            elif isinstance(e, ParReduceExpr):
                _scan_e(e.start, decls)
                _scan_e(e.end, decls)
                _scan_b(e.body, decls | {e.var})
            elif isinstance(e, BinExpr):
                _scan_e(e.left, decls)
                _scan_e(e.right, decls)
            elif isinstance(e, UnaryExpr):
                _scan_e(e.operand, decls)
            elif isinstance(e, TernaryExpr):
                _scan_e(e.cond, decls)
                _scan_e(e.then_expr, decls)
                _scan_e(e.else_expr, decls)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _scan_e(opnd, decls)
            elif isinstance(e, CallExpr):
                _scan_e(e.callee, decls)
                for a in e.args:
                    _scan_e(a, decls)
            elif isinstance(e, IndexExpr):
                _scan_e(e.target, decls)
                _scan_e(e.index, decls)
            elif isinstance(e, SubSliceExpr):
                _scan_e(e.target, decls)
                _scan_e(e.start, decls)
                _scan_e(e.end, decls)
            elif isinstance(e, (FieldExpr, TupleIndexExpr)):
                _scan_e(e.target, decls)
            elif isinstance(e, CastExpr):
                _scan_e(e.expr, decls)
            elif isinstance(e, TryExpr):
                _scan_e(e.expr, decls)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _scan_e(fe, decls)
            elif isinstance(e, (TupleExpr, ArrayLitExpr, VarArrayLitExpr)):
                for el in e.elems:
                    _scan_e(el, decls)
            elif isinstance(e, ArrayRepeatExpr):
                _scan_e(e.value, decls)
            elif isinstance(e, VarArrayNewExpr):
                _scan_e(e.cap, decls)
            elif isinstance(e, ChanNewExpr):
                if e.producers is not None:
                    _scan_e(e.producers, decls)
                _scan_e(e.cap, decls)

        init_decls = set(local_decls) if local_decls is not None else set()
        if isinstance(node, Block):
            _scan_b(node, init_decls)
        elif isinstance(node, Stmt):
            _scan_s(node, init_decls)
        else:
            _scan_e(node, init_decls)
        return mutated

    def _walk_block(
        self, block: Block, *, is_region: bool
    ) -> Tuple[_SymTrace, bool]:
        saved_int = dict(self.int_rels)
        saved_nonneg = set(self.nonneg_vars)
        saved_pos = set(self.pos_vars)
        saved_rel_guards = set(self.rel_guards)
        saved_midpoints = dict(self.midpoints)
        saved_var_offsets = dict(self.var_offsets)
        saved_arr = dict(self.arr_caps)
        saved_struct = dict(self.struct_sizes)
        saved_sub = dict(self.subterm_of)
        saved_guard = self._in_halving_guard
        saved_live = self._live_net

        acc = _SymTrace.empty()
        always_ret = False

        for st in block.stmts:
            rec_before = len(self.rec_calls)
            st_trace, st_ret = self._walk_stmt(st)
            acc = acc.seq(st_trace)
            # Update live net for subsequent statements in same block
            max_st_net = st_trace.net_vecs[0]
            for nv in st_trace.net_vecs[1:]:
                if nv.dominates(max_st_net):
                    max_st_net = nv
            self._live_net = self._live_net + max_st_net
            # If recursive calls happened in this statement and net was produced after them, charge it
            if len(self.rec_calls) > rec_before and not max_st_net.is_zero():
                for idx_rc in range(rec_before, len(self.rec_calls)):
                    rc = self.rec_calls[idx_rc]
                    if rc.frame_overhead == saved_live:
                        self.rec_calls[idx_rc] = _RecCallRecord(
                            callee=rc.callee,
                            arg_rels=rc.arg_rels,
                            frame_overhead=rc.frame_overhead + max_st_net,
                            local_net_before=rc.local_net_before,
                            is_in_halving_guard=rc.is_in_halving_guard,
                            span=rc.span,
                            arg_exprs=rc.arg_exprs,
                            active_guards=rc.active_guards,
                            active_midpoints=rc.active_midpoints,
                            active_var_offsets=rc.active_var_offsets,
                            active_pos_vars=rc.active_pos_vars,
                        )
            if st_ret:
                always_ret = True
                break

        if not always_ret and block.tail_expr is not None:
            rec_before = len(self.rec_calls)
            t_tail, tail_ret = self._walk_expr(block.tail_expr)
            acc = acc.seq(t_tail)
            always_ret = tail_ret
            if len(self.rec_calls) > rec_before:
                max_tail_net = t_tail.net_vecs[0]
                for nv in t_tail.net_vecs[1:]:
                    if nv.dominates(max_tail_net):
                        max_tail_net = nv
                if not max_tail_net.is_zero():
                    for idx_rc in range(rec_before, len(self.rec_calls)):
                        rc = self.rec_calls[idx_rc]
                        if rc.frame_overhead.is_zero():
                            self.rec_calls[idx_rc] = _RecCallRecord(
                                callee=rc.callee,
                                arg_rels=rc.arg_rels,
                                frame_overhead=rc.frame_overhead + max_tail_net,
                                local_net_before=rc.local_net_before,
                                is_in_halving_guard=rc.is_in_halving_guard,
                                span=rc.span,
                                arg_exprs=rc.arg_exprs,
                                active_guards=rc.active_guards,
                                active_midpoints=rc.active_midpoints,
                                active_var_offsets=rc.active_var_offsets,
                                active_pos_vars=rc.active_pos_vars,
                            )

        mutated_outer = self._collect_mutated_outer_vars(block)
        self.int_rels = saved_int
        self.nonneg_vars = saved_nonneg
        self.pos_vars = saved_pos
        self.rel_guards = saved_rel_guards
        self.midpoints = saved_midpoints
        self.var_offsets = saved_var_offsets
        self.arr_caps = saved_arr
        self.struct_sizes = saved_struct
        self.subterm_of = saved_sub
        self._in_halving_guard = saved_guard
        self._live_net = saved_live
        if not always_ret and mutated_outer:
            self._invalidate_vars(mutated_outer)

        if is_region:
            return _SymTrace.scoped(
                _SymPoly.const(_REGION_FRAME_BYTES), acc, reclaim_body_net=True
            ), always_ret
        return acc, always_ret

    def _walk_stmt(self, stmt: Stmt) -> Tuple[_SymTrace, bool]:
        if isinstance(stmt, LetStmt):
            if id(stmt) in self.v.elided_let_ids:
                return _SymTrace.empty(), False
            if stmt.init is None or isinstance(stmt.init, UninitExpr):
                if isinstance(stmt.bind, IdentBind):
                    for a in stmt.attrs:
                        if a.name == "storage" and a.args and a.args[0].value == "vm":
                            self.vm_arrs.add(stmt.bind.name)
                return _SymTrace.empty(), False
            t_init, ret = self._walk_expr(stmt.init)
            if isinstance(stmt.bind, IdentBind):
                name = stmt.bind.name
                # Check VM storage hint
                for a in stmt.attrs:
                    if a.name == "storage" and a.args and a.args[0].value == "vm":
                        self.vm_arrs.add(name)
                if isinstance(stmt.init, VarArrayNewExpr):
                    rel = self._eval_int_rel(stmt.init.cap)
                    sp = self._rel_to_nonneg_sympoly(rel, stmt.init.span, record_neg_cap=True)
                    if sp is not None:
                        self.arr_caps[name] = sp
                elif isinstance(stmt.init, VarArrayLitExpr):
                    self.arr_caps[name] = _SymPoly.const(len(stmt.init.elems))
                else:
                    rel = self._eval_int_rel(stmt.init)
                    self.int_rels[name] = rel
                    if self._is_expr_pos(stmt.init, rel):
                        self.pos_vars.add(name)
                        self.nonneg_vars.add(name)
                    elif self._is_expr_nonneg(stmt.init, rel):
                        self.pos_vars.discard(name)
                        self.nonneg_vars.add(name)
                    else:
                        self.pos_vars.discard(name)
                        self.nonneg_vars.discard(name)
                    mp = self._detect_midpoint(stmt.init)
                    if mp is not None:
                        self.midpoints[name] = mp
                        self.rel_guards.add((mp[0], "<=", name))
                        if _AaraVerifier._guards_prove_lt(list(self.rel_guards), mp[0], mp[1]):
                            self.rel_guards.add((name, "<", mp[1]))
                    else:
                        self.midpoints.pop(name, None)
                    voff = self._detect_var_offset(stmt.init)
                    if voff is not None and voff[0] != name:
                        self.var_offsets[name] = voff
                    else:
                        self.var_offsets.pop(name, None)
                    if isinstance(stmt.init, CallExpr):
                        self._apply_callee_ensures_guards(name, stmt.init)
                    ssz = self._eval_struct_size(stmt.init)
                    if ssz is not None:
                        self.struct_sizes[name] = ssz
                    if isinstance(stmt.init, IdentExpr) and stmt.init.name in self.subterm_of:
                        self.subterm_of[name] = self.subterm_of[stmt.init.name]
            return t_init, ret

        if isinstance(stmt, BlockYieldStmt):
            if stmt.value is not None:
                t_val, _ = self._walk_expr(stmt.value)
                return t_val, False
            return _SymTrace.empty(), False

        if isinstance(stmt, AssignStmt):
            t_val, ret = self._walk_expr(stmt.value)
            if isinstance(stmt.target, IdentExpr):
                tname = stmt.target.name
                stay_pos = False
                stay_nonneg = False
                if stmt.op == "+":
                    if tname in self.pos_vars and self._is_expr_nonneg(stmt.value):
                        stay_pos = True
                        stay_nonneg = True
                    elif tname in self.nonneg_vars and self._is_expr_pos(stmt.value):
                        stay_pos = True
                        stay_nonneg = True
                    elif tname in self.nonneg_vars and self._is_expr_nonneg(stmt.value):
                        stay_nonneg = True
                elif stmt.op == "*":
                    if tname in self.pos_vars and self._is_expr_pos(stmt.value):
                        stay_pos = True
                        stay_nonneg = True
                    elif tname in self.nonneg_vars and self._is_expr_nonneg(stmt.value):
                        stay_nonneg = True
                elif stmt.op is None:
                    if self._is_expr_pos(stmt.value):
                        stay_pos = True
                        stay_nonneg = True
                    elif self._is_expr_nonneg(stmt.value):
                        stay_nonneg = True
                self._invalidate_vars({tname})
                if stay_pos:
                    self.pos_vars.add(tname)
                if stay_nonneg:
                    self.nonneg_vars.add(tname)
            return t_val, ret

        if isinstance(stmt, ReturnStmt):
            if stmt.value is not None:
                t_val, _ = self._walk_expr(stmt.value)
                return t_val, True
            return _SymTrace.empty(), True

        if isinstance(stmt, ExprStmt):
            # Detect early-return guard `if n <= 1 { return ...; };` or `if count <= MAX_CAP { ... }`
            if isinstance(stmt.expr, IfExpr) and stmt.expr.else_branch is None:
                t_init = _SymTrace.empty()
                cond_init_mut: Set[str] = set()
                cond_init_decls: Set[str] = set()
                for ci in stmt.expr.cond_inits:
                    ti, _ = self._walk_expr(ci.init)
                    t_init = t_init.seq(ti)
                    if ci.is_decl:
                        cond_init_decls.add(ci.name)
                    else:
                        cond_init_mut.add(ci.name)
                if cond_init_mut:
                    self._invalidate_vars(cond_init_mut)
                t_cond, _ = self._walk_expr(stmt.expr.cond)
                t_cond = t_init.seq(t_cond)
                saved_int_if = dict(self.int_rels)
                saved_nonneg_if = set(self.nonneg_vars)
                saved_pos_if = set(self.pos_vars)
                saved_rg_if = set(self.rel_guards)
                self._apply_upper_bounds(stmt.expr.cond, negate=False)
                t_then, then_ret = self._walk_block(stmt.expr.then_block, is_region=False)
                self.int_rels = saved_int_if
                self.nonneg_vars = saved_nonneg_if
                self.pos_vars = saved_pos_if
                self.rel_guards = saved_rg_if
                if then_ret:
                    if self._cond_guards_gt_one(stmt.expr.cond):
                        self._in_halving_guard = True
                    if not self._block_has_rec_call(stmt.expr.then_block):
                        self.has_base_case = True
                    self._apply_upper_bounds(stmt.expr.cond, negate=True)
                else:
                    mut_then = self._collect_mutated_outer_vars(
                        stmt.expr.then_block, local_decls=cond_init_decls
                    )
                    if mut_then:
                        self._invalidate_vars(mut_then)
                return t_cond.seq(t_then.branch(_SymTrace.empty())), False
            return self._walk_expr(stmt.expr)

        if isinstance(stmt, (ForStmt, ParForStmt)):
            return self._walk_for(stmt), False

        if isinstance(stmt, WhileStmt):
            return self._walk_while(stmt), False

        return _SymTrace.empty(), False

    def _walk_for(self, stmt: Union[ForStmt, ParForStmt, ParReduceExpr]) -> _SymTrace:
        t_start, _ = self._walk_expr(stmt.start)
        t_end, _ = self._walk_expr(stmt.end)
        r_start = self._eval_int_rel(stmt.start)
        r_end = self._eval_int_rel(stmt.end)

        # Determine iteration count symbolically
        iters: Optional[_SymPoly] = None
        start_unbounded_low = False
        start_is_nonneg = (
            (r_start.kind == "const" and r_start.val >= 0)
            or self._is_expr_nonneg(stmt.start, r_start)
        )
        inc_extra = 1 if getattr(stmt, "inclusive", False) else 0
        if r_start.kind == "const" and r_end.kind == "const":
            cnt = max(0, r_end.val - r_start.val + inc_extra)
            iters = _SymPoly.const(cnt)
        elif r_start.kind == "const":
            sp_end = self._rel_to_nonneg_sympoly(r_end, stmt.end.span)
            if sp_end is not None:
                if r_start.val >= 0:
                    c_end = sp_end.const_val()
                    if c_end is not None:
                        iters = _SymPoly.const(max(0, c_end - r_start.val + inc_extra))
                    else:
                        iters = sp_end + (_SymPoly.const(1) if inc_extra else _SymPoly.zero())
                else:
                    iters = sp_end + _SymPoly.const(-r_start.val + inc_extra)
        elif start_is_nonneg:
            sp_end = self._rel_to_nonneg_sympoly(r_end, stmt.end.span)
            if sp_end is not None:
                iters = sp_end
        else:
            if self._try_rel_to_nonneg_sympoly(r_end) is not None:
                start_unbounded_low = True

        saved_int = dict(self.int_rels)
        saved_nonneg = set(self.nonneg_vars)
        saved_pos = set(self.pos_vars)
        saved_rg = set(self.rel_guards)
        # Invalidate outer vars mutated inside loop body before walking body
        mut_body = self._collect_mutated_outer_vars(stmt.body, local_decls={stmt.var})
        preserved_pos = {
            v for v in (self.pos_vars & mut_body)
            if self._all_assigns_preserve_pos(stmt.body, v, self.pos_vars, self.nonneg_vars)
        }
        preserved_nonneg = {
            v for v in (self.nonneg_vars & mut_body)
            if self._all_assigns_preserve_pos(stmt.body, v, self.pos_vars, self.nonneg_vars, allow_zero_init=True)
        }
        if mut_body:
            self._invalidate_vars(mut_body)
            self.pos_vars |= preserved_pos
            self.nonneg_vars |= preserved_pos | preserved_nonneg
        # Inside `for i in start..end`, `i` is bounded by `iters` (or `n`) and >= 0 if `start >= 0`
        if iters is not None and not iters.is_const():
            self.int_rels[stmt.var] = _IntRelation("poly", poly=iters)
        else:
            self.int_rels[stmt.var] = _IntRelation("unknown")
        if r_start.kind == "const" and r_start.val >= 1:
            self.pos_vars.add(stmt.var)
            self.nonneg_vars.add(stmt.var)
        elif start_is_nonneg:
            self.pos_vars.discard(stmt.var)
            self.nonneg_vars.add(stmt.var)
        else:
            self.pos_vars.discard(stmt.var)
            self.nonneg_vars.discard(stmt.var)

        t_body, _ = self._walk_block(stmt.body, is_region=False)
        self.int_rels = saved_int
        self.nonneg_vars = saved_nonneg
        self.pos_vars = saved_pos
        self.rel_guards = saved_rg
        if mut_body:
            self._invalidate_vars(mut_body)
            self.pos_vars |= preserved_pos
            self.nonneg_vars |= preserved_pos | preserved_nonneg

        if iters is None:
            has_nonzero_net = any(not nv.is_zero() for nv in t_body.net_vecs)
            if has_nonzero_net and self.unbounded_loop_span is None:
                start_str = _format_expr_short(stmt.start)
                end_str = _format_expr_short(stmt.end)
                self.unbounded_loop_span = stmt.span
                if start_unbounded_low:
                    self.unbounded_loop_expr = start_str
                    self.unbounded_loop_reason = (
                        f"loop start `{start_str}` in `for {stmt.var} in {start_str}..{end_str}` "
                        "has no static lower bound >= 0"
                    )
                    self.unbounded_loop_fix = (
                        f"Fix: add a lower-bound guard 'if {start_str} >= 0 {{ ... }}' "
                        f"or start from '0..{end_str}'"
                    )
                else:
                    self.unbounded_loop_expr = end_str
                    self.unbounded_loop_reason = (
                        f"loop bound `{end_str}` in `for {stmt.var} in {start_str}..{end_str}` "
                        "depends on runtime/unbounded value with no static upper cap"
                    )
                    self.unbounded_loop_fix = (
                        f"Fix: clamp the bound with '{start_str}..min({end_str}, MAX_CAP)' "
                        f"or add a guard 'if {end_str} <= MAX_CAP {{ ... }}'"
                    )
                step_cost = _SymPoly.const(_FRAME_CALL_BYTES)
                for nv in t_body.net_vecs:
                    if not nv.is_zero() and nv.dominates(step_cost):
                        step_cost = nv
                self.unbounded_loop_cost = step_cost
            loop_trace = t_body
        else:
            c_iters = iters.const_val()
            if c_iters is not None:
                if c_iters == 0:
                    loop_trace = _SymTrace.empty()
                else:
                    hwms: List[_SymPoly] = []
                    nets: List[_SymPoly] = []
                    for h in t_body.hwm_reqs:
                        for n_vec in t_body.net_vecs:
                            hwms.append(n_vec.scale(c_iters - 1) + h)
                    for n_vec in t_body.net_vecs:
                        nets.append(n_vec.scale(c_iters))
                    loop_trace = _SymTrace(_dedup_polys(hwms), _dedup_polys(nets))
            else:
                # Symbolic iteration count `iters` (e.g. `0..n`)
                # Check if `t_body` depends on loop var `i` (triangular loop sum_{i=0}^{n-1} ...)
                hwms = []
                nets = []
                for h in t_body.hwm_reqs:
                    hwms.append(h)
                for n_vec in t_body.net_vecs:
                    if n_vec.is_zero():
                        continue
                    # Sum over i in 0..iters: if n_vec depends on n, multiply conservatively by iters
                    # or if constant c, sum is c * iters; if linear in i (c * n), triangular sum is c * C(n, 2)
                    if n_vec.max_binom_deg() >= 1 and iters == _SymPoly.var_n(1):
                        # Triangular/higher sum over 0..n: sum_{i=0}^{n-1} P(i) <= sum_0_to_n_minus_1
                        summed = n_vec.sum_0_to_n_minus_1()
                        hwms.append(summed)
                        nets.append(summed)
                    else:
                        total_n = n_vec.mul_poly(iters)
                        hwms.append(total_n)
                        nets.append(total_n)
                for h in t_body.hwm_reqs:
                    for n_vec in nets:
                        hwms.append(n_vec + h)
                if not nets:
                    nets = [_SymPoly.zero()]
                loop_trace = _SymTrace(_dedup_polys(hwms), _dedup_polys(nets))

        return t_start.seq(t_end).seq(loop_trace)

    def _walk_while(self, stmt: WhileStmt) -> _SymTrace:
        t_init = _SymTrace.empty()
        w_decls: Set[str] = set()
        w_init_mut: Set[str] = set()
        for ci in stmt.cond_inits:
            ti, _ = self._walk_expr(ci.init)
            t_init = t_init.seq(ti)
            if ci.is_decl:
                w_decls.add(ci.name)
            else:
                w_init_mut.add(ci.name)
        t_cond, _ = self._walk_expr(stmt.cond)
        t_cond = t_init.seq(t_cond)
        saved_int = dict(self.int_rels)
        saved_nonneg = set(self.nonneg_vars)
        saved_pos = set(self.pos_vars)
        saved_rg = set(self.rel_guards)
        # Invalidate loop-modified vars when walking body, preserving provably-positive invariants
        mut_outer = self._collect_mutated_outer_vars(stmt.body, local_decls=w_decls) | w_init_mut
        assigned = self._collect_assigned_vars(stmt.body) | mut_outer
        for ci in stmt.cond_inits:
            assigned.add(ci.name)
        preserved_pos = {
            v for v in (self.pos_vars & assigned)
            if v not in w_init_mut
            and self._all_assigns_preserve_pos(stmt.body, v, self.pos_vars, self.nonneg_vars)
        }
        preserved_nonneg = {
            v for v in (self.nonneg_vars & assigned)
            if v not in w_init_mut
            and self._all_assigns_preserve_pos(stmt.body, v, self.pos_vars, self.nonneg_vars, allow_zero_init=True)
        }
        step_pos_vars = {
            v for v in self.pos_vars if (v not in assigned) or (v in preserved_pos)
        }
        self._invalidate_vars(assigned)
        self.pos_vars |= preserved_pos
        self.nonneg_vars |= preserved_pos | preserved_nonneg
        t_body, _ = self._walk_block(stmt.body, is_region=False)
        self.int_rels = saved_int
        self.nonneg_vars = saved_nonneg
        self.pos_vars = saved_pos
        self.rel_guards = saved_rg

        zero_net_body = (
            all(nv.is_zero() for nv in t_body.net_vecs)
            and not self._block_has_rec_call(stmt.body)
        )
        self._wrap_guard: Optional[Expr] = None
        variant = self._check_while_variant(
            stmt.cond,
            stmt.body,
            loop_label=stmt.label,
            allow_untracked_slice_len=zero_net_body,
            mutated_in_body=assigned,
            step_pos_vars=step_pos_vars,
            has_cond_inits=bool(stmt.cond_inits),
        )
        if mut_outer:
            self._invalidate_vars(mut_outer)
            self.pos_vars |= (preserved_pos & mut_outer)
            self.nonneg_vars |= ((preserved_pos | preserved_nonneg) & mut_outer)
        if variant is not None and variant[0] in (
            {ci.name for ci in stmt.cond_inits}
            | _written_by_calls(self.tc, (stmt.cond, stmt.cond_inits, stmt.body))
        ):
            variant = None  # the condition or a callee may set the counter back
        if stmt.repeat_guard and zero_net_body and not self._runs_on_gpu():
            state = _repeat_state(self.tc, stmt)
            if state is not None:
                object.__setattr__(stmt, "repeat_state", state)
                return t_cond.seq(_SymTrace(_dedup_polys(t_body.hwm_reqs), [_SymPoly.zero()]))
        if variant is not None and stmt.decreases is None and self._wrap_guard is not None:
            if self._runs_on_gpu():
                variant = None  # a shader cannot trap, so the counter must be safe
            else:
                # The code generator traps when the counter fails to progress.
                object.__setattr__(stmt, "wrap_guard", self._wrap_guard)
        if variant is None:
            # A written `decreases` ends the loop: either the contract verifier proved
            # it, or the generated code checks it every iteration and traps. It gives
            # no iteration count, so the body must not grow memory.
            if (
                zero_net_body
                and stmt.decreases is not None
                and not self._block_has_rec_call(stmt.body)
                and (not self._runs_on_gpu() or self._loop_clauses_proved(stmt))
            ):
                return t_cond.seq(_SymTrace(_dedup_polys(t_body.hwm_reqs), [_SymPoly.zero()]))
            if (
                stmt.cond_inits
                and all(nv.is_zero() for nv in t_body.net_vecs)
                and all(nv.is_zero() for nv in t_cond.net_vecs)
                and not self._block_has_rec_call(stmt.body)
            ):
                if not any(a.name == "may_not_end" for a in stmt.attrs):
                    self._warn_unproved_end(stmt)
                return t_cond.seq(_SymTrace(_dedup_polys(t_body.hwm_reqs), [_SymPoly.zero()]))
            if (
                zero_net_body
                and stmt.decreases is None
                and not self._runs_on_gpu()
                and _remainder_descent(self.tc, stmt)
            ):
                return t_cond.seq(_SymTrace(_dedup_polys(t_body.hwm_reqs), [_SymPoly.zero()]))
            if zero_net_body and stmt.decreases is None and self._can_infer_decreases(stmt):
                return t_cond.seq(_SymTrace(_dedup_polys(t_body.hwm_reqs), [_SymPoly.zero()]))
            if zero_net_body and stmt.decreases is None and not self._runs_on_gpu():
                links = stored_walk_loop(self.tc, stmt)
                if links is not None:
                    # Following stored indices: the code generator counts the turns.
                    object.__setattr__(stmt, "walk_slice", links)
                    return t_cond.seq(_SymTrace(_dedup_polys(t_body.hwm_reqs), [_SymPoly.zero()]))
            if self.unbounded_loop_span is None:
                cond_str = _format_expr_short(stmt.cond)
                why = (
                    "; `decreases(_)` needs a loop that changes only plain integer or bool "
                    "variables, with no call and no inner `while`"
                    if stmt.repeat_guard
                    else ""
                )
                self.unbounded_loop_span = stmt.span
                self.unbounded_loop_expr = cond_str
                self.unbounded_loop_reason = (
                    f"unbounded `while {cond_str}` loop without provably decreasing variant{why}"
                )
                self.unbounded_loop_fix = (
                    "Fix: rewrite as a statically bounded 'for i in 0..min(count, MAX_CAP)' "
                    "or ensure the loop counter strictly progresses toward a static upper cap"
                )
                step_cost = _SymPoly.const(_FRAME_CALL_BYTES)
                for h in t_body.hwm_reqs:
                    if h.dominates(step_cost):
                        step_cost = h
                self.unbounded_loop_cost = step_cost
            return t_cond.seq(t_body)

        var_name, dec_kind, bound_poly = variant
        if dec_kind == "halving":
            iters_poly = _SymPoly.term_H(1)
        else:
            iters_poly = bound_poly if bound_poly is not None else _SymPoly.var_n(1)

        hwms = list(t_body.hwm_reqs)
        nets: List[_SymPoly] = []
        for n_vec in t_body.net_vecs:
            if not n_vec.is_zero():
                total_n = n_vec.mul_poly(iters_poly)
                hwms.append(total_n)
                nets.append(total_n)
        for h in t_body.hwm_reqs:
            for nv in nets:
                hwms.append(nv + h)
        if not nets:
            nets = [_SymPoly.zero()]
        return t_cond.seq(_SymTrace(_dedup_polys(hwms), _dedup_polys(nets)))

    def _runs_on_gpu(self) -> bool:
        """Shaders carry no run-time checks, so they still need a proof."""
        if any(attr.name == "gpu_kernel" for attr in self.fdef.attrs):
            return True
        stack: List[Any] = [self.fdef.body]
        while stack:
            node = stack.pop()
            if isinstance(node, ParForStmt) and node.exec_space.startswith("gpu"):
                return True
            if isinstance(node, (tuple, list)):
                stack.extend(node)
            elif is_dataclass(node):
                stack.extend(getattr(node, f.name) for f in fields(node))
        return False

    def _loop_clauses_proved(self, stmt: WhileStmt) -> bool:
        """True iff `decreases` and every `invariant` of this loop are statically proved."""
        if self.v._proved_clauses is None:
            from zclang.contract_verifier import verify_contracts

            self.v._proved_clauses = verify_contracts(self.v.prog, self.tc, strict=False).proved_expr_ids
        return all(id(e) in self.v._proved_clauses for e in (stmt.decreases, *stmt.invariants))

    def _warn_unproved_end(self, stmt: WhileStmt) -> None:
        """A loop whose condition assigns a variable is accepted to drain
        streams, so nothing shows that it ends: say so."""
        cond = _format_expr_short(stmt.cond)
        self.v.unended_loops[stmt.span] = Diagnostic(
            code="W5001",
            severity="warning",
            message=f"nothing proves that `while {cond}` ends (its condition assigns a variable)",
            span=stmt.span,
            hint=(
                "add `decreases(...)`, or write `#[may_not_end]` above the loop "
                "if it is meant to run as long as the stream does"
            ),
            kind="loop_end_unproved",
            facts={"fn": self.fdef.name},
        )

    def _can_infer_decreases(self, stmt: WhileStmt) -> bool:
        """True iff a variant read off the loop condition is statically proved.

        Each candidate is tried as if the programmer had written it. Only a full
        proof counts, so inference never adds a run-time check or a new trap.
        """
        from zclang.contract_verifier import TIER_PROVED, _ContractVerifier

        written = stmt.invariants
        positive = _grown_counters(stmt.cond, stmt.body)
        for cand in _variant_candidates(stmt.cond):
            # A counter that doubles only moves if it is positive, so that is
            # offered as an invariant, to be proved like the variant itself.
            for extra in ((), positive) if positive else ((),):
                # The AST is frozen; the clauses are set only for the duration of the proof.
                object.__setattr__(stmt, "decreases", cand)
                object.__setattr__(stmt, "invariants", (*written, *extra))
                try:
                    # Only the enclosing function: nothing else decides this loop.
                    verifier = _ContractVerifier(self.v.prog, self.tc, strict=False)
                    verifier._verify_fn(self.fdef)
                finally:
                    object.__setattr__(stmt, "decreases", None)
                    object.__setattr__(stmt, "invariants", written)
                # Every obligation of every clause: an invariant whose step holds
                # but which is false on entry is recorded under the same id.
                ids = {id(e) for e in (cand, *written, *extra)}
                if ids <= verifier.proved_expr_ids and all(
                    r.status == TIER_PROVED for r in verifier.records if r.expr_id in ids
                ):
                    return True
        return False

    @staticmethod
    def _collect_assigned_vars(block: Block) -> Set[str]:
        out: Set[str] = set()

        def _scan_b(b: Block) -> None:
            for st in b.stmts:
                if isinstance(st, AssignStmt) and isinstance(st.target, IdentExpr):
                    out.add(st.target.name)
                elif isinstance(st, WhileStmt):
                    _scan_b(st.body)
                elif isinstance(st, (ForStmt, ParForStmt)):
                    _scan_b(st.body)
                elif isinstance(st, ExprStmt):
                    _scan_e(st.expr)
            if b.tail_expr is not None:
                _scan_e(b.tail_expr)

        def _scan_e(e: Expr) -> None:
            if isinstance(e, Block):
                _scan_b(e)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _scan_b(e.body)
            elif isinstance(e, IfExpr):
                for ci in e.cond_inits:
                    if not ci.is_decl:
                        out.add(ci.name)
                _scan_b(e.then_block)
                if isinstance(e.else_branch, Block):
                    _scan_b(e.else_branch)
                elif e.else_branch is not None:
                    _scan_e(e.else_branch)
            elif isinstance(e, MatchExpr):
                for a in e.arms:
                    _scan_e(a.body)

        _scan_b(block)
        return out

    def _check_while_variant(
        self,
        cond: Expr,
        body: Block,
        *,
        loop_label: Optional[str] = None,
        allow_untracked_slice_len: bool = False,
        mutated_in_body: Optional[Set[str]] = None,
        step_pos_vars: Optional[Set[str]] = None,
        has_cond_inits: bool = False,
    ) -> Optional[Tuple[str, str, Optional[_SymPoly]]]:
        """Return `(var_name, 'linear'|'halving', bound_poly)` iff `while` strictly decreases."""
        # Extract candidate `(var, direction, bound)` from `cond`
        candidates: List[Tuple[str, str, Optional[_SymPoly]]] = []
        mut_set = mutated_in_body or set()
        valid_pos_steps = step_pos_vars if step_pos_vars is not None else set()

        def _is_invariant_slice_len(e: Expr) -> bool:
            if not allow_untracked_slice_len:
                return False
            recv: Optional[Expr] = None
            if isinstance(e, FieldExpr) and e.field == "len":
                recv = e.target
            elif isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None and ct.kind == "method" and ct.name in ("len", "cap") and isinstance(e.callee, FieldExpr):
                    recv = e.callee.target
                elif ct is not None and ct.kind == "builtin" and ct.name in ("len", "cap") and e.args:
                    recv = e.args[0]
            if recv is None:
                return False
            if isinstance(recv, IdentExpr) and recv.name in mut_set:
                return False
            rty = self.tc.type_of(recv)
            return isinstance(rty, (SliceTy, FixedArrayTy))

        def _is_invariant_int(e: Expr) -> bool:
            """An integer variable the loop neither assigns nor lends to a callee.
            Its value is unknown, so it only bounds a loop that allocates nothing."""
            if not allow_untracked_slice_len or has_cond_inits:
                return False
            if not isinstance(e, IdentExpr) or e.name in mut_set or e.name in self.tc.consts:
                return False
            ty = self.tc.type_of(e)
            return ty is not None and is_int_type(ty) and e.name not in _written_by_calls(self.tc, (cond, body))

        def _extract_cmp(op: str, lhs: Expr, rhs: Expr) -> None:
            if isinstance(lhs, IdentExpr):
                vname = lhs.name
                if op in (">", ">="):
                    r = self._eval_int_rel(rhs)
                    if r.kind == "const" and r.val >= 0:
                        bp = self.int_rels.get(vname)
                        bpoly = bp.poly if bp is not None else None
                        candidates.append((vname, "down", bpoly))
                elif op in ("<", "<="):
                    r = self._eval_int_rel(rhs)
                    bpoly = self._rel_to_nonneg_sympoly(r, rhs.span)
                    if bpoly is not None:
                        candidates.append((vname, "up", bpoly))
                    elif _is_invariant_slice_len(rhs) or _is_invariant_int(rhs):
                        candidates.append((vname, "up", None))
            elif (
                op in ("<", "<=")
                and isinstance(lhs, BinExpr)
                and lhs.op == "+"
                and not is_unsigned_int_type(self.tc.type_of(lhs))
            ):
                lhs_v: Optional[str] = None
                lhs_k: Optional[int] = None
                if isinstance(lhs.left, IdentExpr):
                    rk = self._eval_int_rel(lhs.right)
                    if rk.kind == "const" and rk.val >= 0:
                        lhs_v = lhs.left.name
                        lhs_k = rk.val
                elif isinstance(lhs.right, IdentExpr):
                    rk = self._eval_int_rel(lhs.left)
                    if rk.kind == "const" and rk.val >= 0:
                        lhs_v = lhs.right.name
                        lhs_k = rk.val
                if lhs_v is not None and lhs_k is not None:
                    r = self._eval_int_rel(rhs)
                    bpoly = self._rel_to_nonneg_sympoly(r, rhs.span)
                    if bpoly is not None:
                        candidates.append((lhs_v, "up", bpoly))
                    elif _is_invariant_slice_len(rhs):
                        candidates.append((lhs_v, "up", None))
            elif (
                op in ("<", "<=")
                and isinstance(lhs, BinExpr)
                and lhs.op == "*"
                and not is_unsigned_int_type(self.tc.type_of(lhs))
            ):
                # Support `while p * p < n` (or `while p * c < n` with const c >= 1) when `p >= 0`
                lhs_v2: Optional[str] = None
                if (
                    isinstance(lhs.left, IdentExpr)
                    and isinstance(lhs.right, IdentExpr)
                    and lhs.left.name == lhs.right.name
                    and (lhs.left.name in self.nonneg_vars or lhs.left.name in self.pos_vars)
                ):
                    lhs_v2 = lhs.left.name
                elif isinstance(lhs.left, IdentExpr) and (
                    lhs.left.name in self.nonneg_vars or lhs.left.name in self.pos_vars
                ):
                    rk = self._eval_int_rel(lhs.right)
                    if rk.kind == "const" and rk.val >= 1:
                        lhs_v2 = lhs.left.name
                elif isinstance(lhs.right, IdentExpr) and (
                    lhs.right.name in self.nonneg_vars or lhs.right.name in self.pos_vars
                ):
                    rk = self._eval_int_rel(lhs.left)
                    if rk.kind == "const" and rk.val >= 1:
                        lhs_v2 = lhs.right.name
                if lhs_v2 is not None:
                    r = self._eval_int_rel(rhs)
                    bpoly = self._rel_to_nonneg_sympoly(r, rhs.span)
                    if bpoly is not None:
                        candidates.append((lhs_v2, "up", bpoly))
                    elif _is_invariant_slice_len(rhs):
                        candidates.append((lhs_v2, "up", None))

        def _extract_cond(c: Expr) -> None:
            if isinstance(c, ChainedCmpExpr):
                for k, op in enumerate(c.ops):
                    _extract_cmp(op, c.operands[k], c.operands[k + 1])
                return
            if isinstance(c, BinExpr):
                if c.op == "&&":
                    _extract_cond(c.left)
                    _extract_cond(c.right)
                    return
                _extract_cmp(c.op, c.left, c.right)

        _extract_cond(cond)
        if not candidates:
            return None

        self._entered = _entered_loops(self.tc, cond, body)
        for vname, direction, bpoly in candidates:
            # Verify `vname` is strictly moved in `direction` on ALL non-returning paths of `body`
            res = self._verify_var_progress_block(
                body,
                vname,
                direction,
                loop_label=loop_label,
                pos_step_vars=valid_pos_steps,
            )
            if res is not None and res != "BAD":
                if _counter_can_stall(self.tc, cond, body, vname, direction):
                    self._wrap_guard = _counter_expr(cond, vname)
                return (vname, res, bpoly)

        # Fallback: Asymmetric Multi-Branch Weighted Potential Ranking (`_synthesize_decoupled_ranking`)
        if not has_cond_inits:
            decoupled = self._synthesize_decoupled_ranking(
                cond,
                body,
                loop_label=loop_label,
                allow_untracked_slice_len=allow_untracked_slice_len,
                mutated_in_body=mut_set,
            )
            if decoupled is not None:
                return decoupled
        return None

    def _synthesize_decoupled_ranking(
        self,
        cond: Expr,
        body: Block,
        *,
        loop_label: Optional[str] = None,
        allow_untracked_slice_len: bool = False,
        mutated_in_body: Optional[Set[str]] = None,
    ) -> Optional[Tuple[str, str, Optional[_SymPoly]]]:
        """Synthesize exact integer weighted potential `Phi(x) = sum w_i * x_i` for multi-branch loops.

        Handles `while` loops whose body has `if`/`else` branches mutating 2+ integer variables
        (dual-counter, token-bucket, alternating stride) where no single counter strictly decreases
        on every branch. Strictly fail-closed on violating branches, aliasing, shadowing, and
        unsigned wraparound.
        """
        mut_set = set(mutated_in_body or ())
        if not mut_set:
            return None

        _MAX_PATHS = 32
        _MAX_DNF = 16

        # Collect variable types and detect address-taken variables across function body
        var_types: Dict[str, Type] = {}
        addr_taken: Set[str] = set()

        def _collect_types_and_addrs(node: Any) -> None:
            if node is None:
                return
            if isinstance(node, IdentExpr):
                ty = self.tc.type_of(node)
                if ty is not None and node.name not in var_types:
                    var_types[node.name] = ty
                return
            if isinstance(node, UnaryExpr):
                if node.op in ("&", "&mut") and isinstance(node.operand, IdentExpr):
                    addr_taken.add(node.operand.name)
                _collect_types_and_addrs(node.operand)
                return
            if isinstance(node, BinExpr):
                _collect_types_and_addrs(node.left)
                _collect_types_and_addrs(node.right)
                return
            if isinstance(node, ChainedCmpExpr):
                for opnd in node.operands:
                    _collect_types_and_addrs(opnd)
                return
            if isinstance(node, Block):
                for st in node.stmts:
                    _collect_types_and_addrs(st)
                _collect_types_and_addrs(node.tail_expr)
                return
            if isinstance(node, AssignStmt):
                _collect_types_and_addrs(node.target)
                _collect_types_and_addrs(node.value)
                return
            if isinstance(node, LetStmt):
                _collect_types_and_addrs(node.init)
                return
            if isinstance(node, ExprStmt):
                _collect_types_and_addrs(node.expr)
                return
            if isinstance(node, ReturnStmt):
                _collect_types_and_addrs(node.value)
                return
            if isinstance(node, IfExpr):
                for ci in node.cond_inits:
                    _collect_types_and_addrs(ci.init)
                _collect_types_and_addrs(node.cond)
                _collect_types_and_addrs(node.then_block)
                _collect_types_and_addrs(node.else_branch)
                return
            if isinstance(node, WhileStmt):
                for ci in node.cond_inits:
                    _collect_types_and_addrs(ci.init)
                _collect_types_and_addrs(node.cond)
                _collect_types_and_addrs(node.body)
                return
            if isinstance(node, (ForStmt, ParForStmt)):
                _collect_types_and_addrs(node.start)
                _collect_types_and_addrs(node.end)
                _collect_types_and_addrs(node.body)
                return
            if isinstance(node, (RegionExpr, RawBlockExpr)):
                _collect_types_and_addrs(node.body)
                return
            if isinstance(node, MatchExpr):
                _collect_types_and_addrs(node.scrutinee)
                for arm in node.arms:
                    _collect_types_and_addrs(arm.body)
                return
            if isinstance(node, CallExpr):
                _collect_types_and_addrs(node.callee)
                for arg in node.args:
                    _collect_types_and_addrs(arg)
                return
            if isinstance(node, IndexExpr):
                _collect_types_and_addrs(node.target)
                _collect_types_and_addrs(node.index)
                return
            if isinstance(node, FieldExpr):
                _collect_types_and_addrs(node.target)
                return
            if isinstance(node, CastExpr):
                _collect_types_and_addrs(node.expr)
                return
            if isinstance(node, TernaryExpr):
                _collect_types_and_addrs(node.cond)
                _collect_types_and_addrs(node.then_expr)
                _collect_types_and_addrs(node.else_expr)
                return

        _collect_types_and_addrs(self.fdef.body)
        finfo = self.tc.fns.get(self.fdef.name)
        if finfo is not None:
            for p in finfo.params:
                if p.name not in var_types:
                    var_types[p.name] = p.ty

        # Affine representation: (dict[var -> int], const_int)
        AffT = Tuple[Dict[str, int], int]
        # Linear inequality: sum(coeffs[v] * v) >= rhs
        IneqGeT = Tuple[Dict[str, int], int]

        def _aff_const(k_val: int) -> AffT:
            return ({}, int(k_val))

        def _aff_var(v: str) -> AffT:
            return ({v: 1}, 0)

        def _aff_add(a: AffT, b: AffT) -> AffT:
            d = dict(a[0])
            for k_v, val in b[0].items():
                nv = d.get(k_v, 0) + val
                if nv == 0:
                    d.pop(k_v, None)
                else:
                    d[k_v] = nv
            return (d, a[1] + b[1])

        def _aff_neg(a: AffT) -> AffT:
            return ({k_v: -val for k_v, val in a[0].items()}, -a[1])

        def _aff_sub(a: AffT, b: AffT) -> AffT:
            return _aff_add(a, _aff_neg(b))

        def _aff_scale(a: AffT, s: int) -> AffT:
            if s == 0:
                return ({}, 0)
            return ({k_v: val * s for k_v, val in a[0].items()}, a[1] * s)

        def _lin_arith(
            e: Expr,
            env: Dict[str, Optional[AffT]],
            unsigned_ops: Optional[List[Tuple[AffT, Type]]] = None,
        ) -> Optional[AffT]:
            if isinstance(e, LitExpr):
                if e.kind == "int" and isinstance(e.value, int):
                    return _aff_const(e.value)
                return None
            if isinstance(e, IdentExpr):
                if e.name in env:
                    return env[e.name]
                cinfo = self.tc.consts.get(e.name)
                if cinfo is not None and cinfo.int_val is not None:
                    return _aff_const(cinfo.int_val)
                ty = var_types.get(e.name) or self.tc.type_of(e)
                if ty is not None and is_int_type(ty):
                    return _aff_var(e.name)
                return None
            if isinstance(e, UnaryExpr) and e.op == "-":
                sub = _lin_arith(e.operand, env, unsigned_ops)
                return _aff_neg(sub) if sub is not None else None
            if isinstance(e, BinExpr) and e.op in ("+", "-", "*"):
                l = _lin_arith(e.left, env, unsigned_ops)
                r = _lin_arith(e.right, env, unsigned_ops)
                if l is None or r is None:
                    return None
                if e.op == "+":
                    res_a = _aff_add(l, r)
                elif e.op == "-":
                    res_a = _aff_sub(l, r)
                else:
                    if not l[0]:
                        res_a = _aff_scale(r, l[1])
                    elif not r[0]:
                        res_a = _aff_scale(l, r[1])
                    else:
                        return None
                ety = self.tc.type_of(e) or self.tc.type_of(e.left) or self.tc.type_of(e.right)
                if ety is not None and is_unsigned_int_type(ety) and unsigned_ops is not None:
                    unsigned_ops.append((res_a, ety))
                return res_a
            return None

        def _cmp_ge_dnf(op: str, lhs: AffT, rhs: AffT, negated: bool) -> List[List[IneqGeT]]:
            eff = op
            if negated:
                eff = {
                    "<": ">=",
                    "<=": ">",
                    ">": "<=",
                    ">=": "<",
                    "==": "!=",
                    "!=": "==",
                }[op]
            diff = _aff_sub(lhs, rhs)
            # diff >= c  <=>  diff_lin >= c - diff_const
            if eff == ">=":
                return [[(diff[0], -diff[1])]]
            if eff == ">":
                return [[(diff[0], 1 - diff[1])]]
            if eff == "<=":
                nd = _aff_neg(diff)
                return [[(nd[0], -nd[1])]]
            if eff == "<":
                nd = _aff_neg(diff)
                return [[(nd[0], 1 - nd[1])]]
            if eff == "==":
                nd = _aff_neg(diff)
                return [[(diff[0], -diff[1]), (nd[0], -nd[1])]]
            # !=
            nd = _aff_neg(diff)
            return [[(diff[0], 1 - diff[1])], [(nd[0], 1 - nd[1])]]

        def _lin_bool_dnf(
            e: Expr,
            env: Dict[str, Optional[AffT]],
            *,
            negated: bool = False,
            allow_drop_unknown_conj: bool = False,
            unsigned_ops: Optional[List[Tuple[AffT, Type]]] = None,
        ) -> Optional[List[List[IneqGeT]]]:
            if isinstance(e, LitExpr) and e.kind == "bool":
                v = bool(e.value)
                if negated:
                    v = not v
                return [[]] if v else []
            if isinstance(e, UnaryExpr) and e.op in ("!", "not"):
                return _lin_bool_dnf(
                    e.operand,
                    env,
                    negated=not negated,
                    allow_drop_unknown_conj=False,
                    unsigned_ops=unsigned_ops,
                )
            if isinstance(e, ChainedCmpExpr):
                pairs: List[Expr] = [
                    BinExpr(op=op, left=e.operands[i], right=e.operands[i + 1], span=e.span)
                    for i, op in enumerate(e.ops)
                ]
                cur_e: Expr = pairs[0]
                for nxt_e in pairs[1:]:
                    cur_e = BinExpr(op="&&", left=cur_e, right=nxt_e, span=e.span)
                return _lin_bool_dnf(
                    cur_e,
                    env,
                    negated=negated,
                    allow_drop_unknown_conj=allow_drop_unknown_conj,
                    unsigned_ops=unsigned_ops,
                )
            if isinstance(e, BinExpr):
                if e.op in ("&&", "and"):
                    if not negated:
                        l = _lin_bool_dnf(
                            e.left,
                            env,
                            negated=False,
                            allow_drop_unknown_conj=allow_drop_unknown_conj,
                            unsigned_ops=unsigned_ops,
                        )
                        r = _lin_bool_dnf(
                            e.right,
                            env,
                            negated=False,
                            allow_drop_unknown_conj=allow_drop_unknown_conj,
                            unsigned_ops=unsigned_ops,
                        )
                        if l is None and allow_drop_unknown_conj:
                            l = [[]]
                        if r is None and allow_drop_unknown_conj:
                            r = [[]]
                        if l is None or r is None:
                            return None
                        out = [x + y for x in l for y in r]
                        return out if len(out) <= _MAX_DNF else None
                    l = _lin_bool_dnf(e.left, env, negated=True, allow_drop_unknown_conj=False, unsigned_ops=unsigned_ops)
                    r = _lin_bool_dnf(e.right, env, negated=True, allow_drop_unknown_conj=False, unsigned_ops=unsigned_ops)
                    if l is None or r is None:
                        return None
                    out = l + r
                    return out if len(out) <= _MAX_DNF else None
                if e.op in ("||", "or"):
                    if not negated:
                        l = _lin_bool_dnf(e.left, env, negated=False, allow_drop_unknown_conj=False, unsigned_ops=unsigned_ops)
                        r = _lin_bool_dnf(e.right, env, negated=False, allow_drop_unknown_conj=False, unsigned_ops=unsigned_ops)
                        if l is None or r is None:
                            return None
                        out = l + r
                        return out if len(out) <= _MAX_DNF else None
                    l = _lin_bool_dnf(
                        e.left,
                        env,
                        negated=True,
                        allow_drop_unknown_conj=allow_drop_unknown_conj,
                        unsigned_ops=unsigned_ops,
                    )
                    r = _lin_bool_dnf(
                        e.right,
                        env,
                        negated=True,
                        allow_drop_unknown_conj=allow_drop_unknown_conj,
                        unsigned_ops=unsigned_ops,
                    )
                    if l is None and allow_drop_unknown_conj:
                        l = [[]]
                    if r is None and allow_drop_unknown_conj:
                        r = [[]]
                    if l is None or r is None:
                        return None
                    out = [x + y for x in l for y in r]
                    return out if len(out) <= _MAX_DNF else None
                if e.op in ("<", "<=", ">", ">=", "==", "!="):
                    la = _lin_arith(e.left, env, unsigned_ops)
                    ra = _lin_arith(e.right, env, unsigned_ops)
                    if la is None or ra is None:
                        return None
                    return _cmp_ge_dnf(e.op, la, ra, negated)
            return None

        # Candidate tracked variables: integer mutated vars (not address-taken) + guard integer vars
        init_env: Dict[str, Optional[AffT]] = {}
        cond_uops: List[Tuple[AffT, Type]] = []
        guard_dnf = _lin_bool_dnf(
            cond,
            init_env,
            negated=False,
            allow_drop_unknown_conj=True,
            unsigned_ops=cond_uops,
        )
        # Fail-closed on unsigned arithmetic inside loop guard `cond` (prevents circular wrap assumptions)
        if cond_uops or not guard_dnf or any(len(disj) == 0 for disj in guard_dnf):
            return None

        tracked_vars_set: Set[str] = set()
        for v in mut_set:
            ty = var_types.get(v)
            if ty is not None and is_int_type(ty) and v not in addr_taken:
                tracked_vars_set.add(v)
        for disj in guard_dnf:
            for coeffs, _ in disj:
                for v in coeffs:
                    if v not in addr_taken:
                        tracked_vars_set.add(v)
        if not (tracked_vars_set & mut_set):
            return None

        # Path state: (env, branch_guards, unsigned_checks)
        PathStateT = Tuple[
            Dict[str, Optional[AffT]],
            List[IneqGeT],
            List[Tuple[AffT, Type]],
        ]
        back_edge_paths: List[PathStateT] = []
        aborted = False

        def _has_nested_mutation_or_continue(expr: Expr) -> bool:
            for v in tracked_vars_set:
                if self._mentions_assign(expr, v):
                    return True
            if self._contains_continue(expr, target_label=loop_label):
                return True
            return False

        def _exec_block(blk: Block, states: List[PathStateT]) -> List[PathStateT]:
            nonlocal aborted
            cur_states = states
            for st in blk.stmts:
                if aborted or not cur_states:
                    return []
                cur_states = _exec_stmt(st, cur_states)
                if len(cur_states) > _MAX_PATHS:
                    aborted = True
                    return []
            if not aborted and blk.tail_expr is not None and cur_states:
                cur_states = _exec_tail_expr(blk.tail_expr, cur_states)
                if len(cur_states) > _MAX_PATHS:
                    aborted = True
                    return []
            return cur_states

        def _exec_tail_expr(e: Expr, states: List[PathStateT]) -> List[PathStateT]:
            nonlocal aborted
            if isinstance(e, IfExpr):
                return _exec_if(e, states)
            if isinstance(e, Block):
                return _exec_block(e, states)
            if isinstance(e, RegionExpr):
                return _exec_block(e.body, states)
            if _has_nested_mutation_or_continue(e):
                aborted = True
                return []
            return states

        def _exec_if(ife: IfExpr, states: List[PathStateT]) -> List[PathStateT]:
            nonlocal aborted
            if ife.cond_inits or _has_nested_mutation_or_continue(ife.cond):
                aborted = True
                return []
            out: List[PathStateT] = []
            for env, bguards, uops in states:
                t_cond_uops: List[Tuple[AffT, Type]] = []
                f_cond_uops: List[Tuple[AffT, Type]] = []
                t_dnf = _lin_bool_dnf(
                    ife.cond,
                    env,
                    negated=False,
                    allow_drop_unknown_conj=True,
                    unsigned_ops=t_cond_uops,
                )
                f_dnf = _lin_bool_dnf(
                    ife.cond,
                    env,
                    negated=True,
                    allow_drop_unknown_conj=False,
                    unsigned_ops=f_cond_uops,
                )
                # Soundly drop branch guard if `ife.cond` contains unsigned arithmetic (no circular wrap assumptions)
                t_branches = (
                    t_dnf
                    if (not t_cond_uops and t_dnf is not None and len(t_dnf) > 0)
                    else [[]]
                )
                f_branches = (
                    f_dnf
                    if (not f_cond_uops and f_dnf is not None and len(f_dnf) > 0)
                    else [[]]
                )
                t_in: List[PathStateT] = [
                    (dict(env), bguards + g, list(uops)) for g in t_branches
                ]
                f_in: List[PathStateT] = [
                    (dict(env), bguards + g, list(uops)) for g in f_branches
                ]
                out.extend(_exec_block(ife.then_block, t_in))
                if aborted:
                    return []
                if ife.else_branch is None:
                    out.extend(f_in)
                elif isinstance(ife.else_branch, Block):
                    out.extend(_exec_block(ife.else_branch, f_in))
                elif isinstance(ife.else_branch, IfExpr):
                    out.extend(_exec_if(ife.else_branch, f_in))
                else:
                    aborted = True
                    return []
                if len(out) > _MAX_PATHS:
                    aborted = True
                    return []
            return out

        def _exec_stmt(st: Stmt, states: List[PathStateT]) -> List[PathStateT]:
            nonlocal aborted
            if isinstance(st, (ReturnStmt, BreakStmt)):
                # Exits this loop (non-back-edge)
                return []
            if isinstance(st, ContinueStmt):
                if st.label is None or st.label == loop_label:
                    back_edge_paths.extend(states)
                return []
            if isinstance(st, LetStmt):
                # Reject shadowing of any tracked loop variable (fail-closed)
                if isinstance(st.bind, IdentBind) and st.bind.name in tracked_vars_set:
                    aborted = True
                    return []
                if st.init is not None and _has_nested_mutation_or_continue(st.init):
                    aborted = True
                    return []
                if isinstance(st.bind, IdentBind) and st.init is not None:
                    nxt: List[PathStateT] = []
                    for env, bguards, uops in states:
                        ne = dict(env)
                        nu = list(uops)
                        ne[st.bind.name] = _lin_arith(st.init, env, nu)
                        nxt.append((ne, bguards, nu))
                    return nxt
                return states
            if isinstance(st, AssignStmt):
                if _has_nested_mutation_or_continue(st.value):
                    aborted = True
                    return []
                if isinstance(st.target, IdentExpr):
                    tname = st.target.name
                    tty = var_types.get(tname) or self.tc.type_of(st.target)
                    nxt = []
                    for env, bguards, uops in states:
                        ne = dict(env)
                        nu = list(uops)
                        rhs_a = _lin_arith(st.value, env, nu)
                        cur_a = env.get(tname)
                        if st.op is None:
                            new_a = rhs_a
                        elif st.op == "+":
                            new_a = (
                                _aff_add(cur_a, rhs_a)
                                if (cur_a is not None and rhs_a is not None)
                                else None
                            )
                        elif st.op == "-":
                            new_a = (
                                _aff_sub(cur_a, rhs_a)
                                if (cur_a is not None and rhs_a is not None)
                                else None
                            )
                        elif st.op == "*":
                            if cur_a is not None and rhs_a is not None and not rhs_a[0]:
                                new_a = _aff_scale(cur_a, rhs_a[1])
                            else:
                                new_a = None
                        else:
                            new_a = None
                        if (
                            new_a is not None
                            and tty is not None
                            and is_unsigned_int_type(tty)
                        ):
                            nu.append((new_a, tty))
                        ne[tname] = new_a
                        nxt.append((ne, bguards, nu))
                    return nxt
                # Non-ident target (e.g. *p = ..., arr[i] = ...)
                if isinstance(st.target, UnaryExpr) and st.target.op == "*":
                    aborted = True
                    return []
                if _has_nested_mutation_or_continue(st.target):
                    aborted = True
                    return []
                return states
            if isinstance(st, ExprStmt):
                return _exec_tail_expr(st.expr, states)
            if isinstance(st, (WhileStmt, ForStmt, ParForStmt)):
                # Inner loop: fail-closed if it mutates any tracked var or continues this loop
                for v in tracked_vars_set:
                    if self._mentions_assign(st.body, v) or (
                        isinstance(st, WhileStmt) and self._mentions_assign(st.cond, v)
                    ):
                        aborted = True
                        return []
                if self._contains_continue(st.body, target_label=loop_label, in_inner_loop=True):
                    aborted = True
                    return []
                return states
            aborted = True
            return []

        start_env: Dict[str, Optional[AffT]] = {
            v: _aff_var(v) for v in sorted(tracked_vars_set)
        }
        fallthrough = _exec_block(body, [(start_env, [], list(cond_uops))])
        if aborted:
            return None
        back_edge_paths.extend(fallthrough)
        if not back_edge_paths or len(back_edge_paths) > _MAX_PATHS:
            return None

        # Fixed-point filter of clean tracked variables (none havoc'd and none depending on havoc'd)
        active_set: Set[str] = set(tracked_vars_set)
        changed = True
        while changed:
            changed = False
            for v in list(active_set):
                for env, _, _ in back_edge_paths:
                    av = env.get(v)
                    if av is None or any(dep not in active_set for dep in av[0]):
                        active_set.discard(v)
                        changed = True
                        break
        if not (active_set & mut_set):
            return None

        var_order = sorted(active_set)
        v_idx = {v: i for i, v in enumerate(var_order)}
        k = len(var_order)

        def _ineq_to_row(inq: IneqGeT) -> Optional[Tuple[List[int], int]]:
            coeffs, rhs = inq
            if any(v not in v_idx for v in coeffs):
                return None
            row = [0] * k
            for v, c_val in coeffs.items():
                row[v_idx[v]] = c_val
            return (row, rhs)

        # Build DNF guard disjuncts restricted to active_vars (+ unsigned type bounds [0, u_max])
        type_bound_rows: List[Tuple[List[int], int]] = []
        for idx_v, v in enumerate(var_order):
            ty = var_types.get(v)
            if ty is not None and is_unsigned_int_type(ty):
                bounds = int_type_bounds(ty)
                if bounds is not None:
                    lo_u, hi_u = bounds
                    r_lo = [0] * k
                    r_lo[idx_v] = 1
                    type_bound_rows.append((r_lo, lo_u))
                    r_hi = [0] * k
                    r_hi[idx_v] = -1
                    type_bound_rows.append((r_hi, -hi_u))

        guard_disjuncts: List[Tuple[List[List[int]], List[int]]] = []
        for disj in guard_dnf:
            G_t: List[List[int]] = []
            g_t: List[int] = []
            for inq in disj:
                conv = _ineq_to_row(inq)
                if conv is not None:
                    G_t.append(conv[0])
                    g_t.append(conv[1])
            if not G_t:
                return None
            guard_disjuncts.append((G_t, g_t))

        # Build branch transitions across every (guard_disjunct, back_edge_path) pair
        branch_transitions: List[
            Tuple[List[List[int]], List[int], List[List[int]], List[int]]
        ] = []
        uop_checks_per_branch: List[
            Tuple[List[List[int]], List[int], List[Tuple[AffT, Type]]]
        ] = []

        for G_t, g_t in guard_disjuncts:
            for env, bguards, uops in back_edge_paths:
                M_r: List[List[int]] = [[0] * k for _ in range(k)]
                d_r: List[int] = [0] * k
                for i, v in enumerate(var_order):
                    av = env[v]
                    assert av is not None
                    for dep, coef in av[0].items():
                        M_r[i][v_idx[dep]] = coef
                    d_r[i] = av[1]
                H_r: List[List[int]] = [list(r) for r in G_t]
                h_r: List[int] = list(g_t)
                for tb_r, tb_h in type_bound_rows:
                    H_r.append(list(tb_r))
                    h_r.append(tb_h)
                for bg in bguards:
                    conv = _ineq_to_row(bg)
                    if conv is not None:
                        H_r.append(conv[0])
                        h_r.append(conv[1])
                branch_transitions.append((M_r, d_r, H_r, h_r))
                uop_checks_per_branch.append((H_r, h_r, uops))

        if len(branch_transitions) > _MAX_PATHS * 2:
            return None

        # Strict unsigned wraparound check on EVERY branch before trusting linear transitions!
        for H_r, h_r, uops in uop_checks_per_branch:
            for aff_u, uty in uops:
                bounds = int_type_bounds(uty)
                if bounds is None:
                    return None
                lo_u, hi_u = bounds
                if any(v not in v_idx for v in aff_u[0]):
                    return None
                c_vec = [0] * k
                for v, coef in aff_u[0].items():
                    c_vec[v_idx[v]] = coef
                c0 = aff_u[1]
                # Prove lo_u <= c_vec^T x + c0 <= hi_u under H_r x >= h_r
                if not _farkas_implies_ge(H_r, h_r, c_vec, c0 - lo_u):
                    return None
                if not _farkas_implies_ge(H_r, h_r, [-v for v in c_vec], hi_u - c0):
                    return None

        cert = synthesize_decoupled_ranking_lp(
            var_order, guard_disjuncts, branch_transitions
        )
        if cert is None:
            return None

        # Compute symbolic iteration bound `Phi(x_0) - L + 1` in `_SymPoly`
        bound_poly = _SymPoly.zero()
        bound_complete = True
        for v, w_i in zip(cert.var_names, cert.weights):
            if w_i == 0:
                continue
            rel = self.int_rels.get(v)
            if w_i > 0:
                sp = (
                    self._rel_to_nonneg_sympoly(rel, cond.span)
                    if rel is not None
                    else None
                )
                if sp is None:
                    bound_complete = False
                else:
                    bound_poly = bound_poly + sp.scale(w_i)
            else:
                # w_i < 0: need lower bound lo_i on v at entry so w_i * v <= (-w_i) * (-lo_i)
                lo_i: Optional[int] = None
                if rel is not None and rel.kind == "const":
                    lo_i = rel.val
                elif v in self.pos_vars:
                    lo_i = 1
                elif v in self.nonneg_vars:
                    lo_i = 0
                if lo_i is None:
                    bound_complete = False
                else:
                    contrib = w_i * lo_i
                    if contrib > 0:
                        bound_poly = bound_poly + _SymPoly.const(contrib)
        if bound_complete:
            extra_c = 1 - cert.lower_bound
            if extra_c > 0:
                bound_poly = bound_poly + _SymPoly.const(extra_c)
            eff_bound: Optional[_SymPoly] = bound_poly
        else:
            if not allow_untracked_slice_len:
                # Loop has non-zero net allocation per iteration: require symbolic bound!
                return None
            eff_bound = None

        self.decoupled_rankings.append(cert.to_json_dict())
        return (f"decoupled_phi({','.join(cert.var_names)})", "linear", eff_bound)

    def _verify_var_progress_block(
        self,
        block: Block,
        vname: str,
        direction: str,
        *,
        already_progressed: bool = False,
        loop_label: Optional[str] = None,
        pos_step_vars: Optional[Set[str]] = None,
    ) -> Optional[str]:
        """Return `'linear'`, `'halving'`, `'BAD'`, or `None`.

        Returns `'linear'` / `'halving'` iff `vname` strictly progresses on every
        non-exiting path; `'BAD'` if any path resets `vname` or executes `continue`
        before `vname` has progressed; `None` if `vname` is untouched on some path.
        """
        progress: Optional[str] = None
        for st in block.stmts:
            eff_prog = already_progressed or (progress is not None)
            if isinstance(st, (ReturnStmt, BreakStmt)):
                return "linear"  # Early return/break exits loop
            if isinstance(st, ContinueStmt):
                if st.label is not None and st.label != loop_label:
                    # Continues an outer loop, exiting this loop iteration
                    return "linear"
                if progress is not None:
                    return progress
                return "linear" if already_progressed else "BAD"
            if isinstance(st, AssignStmt) and isinstance(st.target, IdentExpr) and st.target.name == vname:
                if self._mentions_assign(st.value, vname) or (
                    not eff_prog and self._contains_continue(st.value, target_label=loop_label)
                ):
                    return "BAD"
                kind = self._classify_assign_progress(
                    st.value, vname, direction, op=st.op, pos_step_vars=pos_step_vars
                )
                if kind is None:
                    if self._holds_ground(st, direction):
                        continue
                    return "BAD"
                progress = kind
            elif isinstance(st, AssignStmt):
                if (
                    self._mentions_assign(st.target, vname)
                    or self._mentions_assign(st.value, vname)
                    or (
                        not eff_prog
                        and (
                            self._contains_continue(st.target, target_label=loop_label)
                            or self._contains_continue(st.value, target_label=loop_label)
                        )
                    )
                ):
                    return "BAD"
            elif isinstance(st, LetStmt):
                if st.init is not None and (
                    self._mentions_assign(st.init, vname)
                    or (
                        not eff_prog
                        and self._contains_continue(st.init, target_label=loop_label)
                    )
                ):
                    return "BAD"
            elif isinstance(st, (WhileStmt, ForStmt, ParForStmt)):
                # Inner loop mutating the outer variant variable is only sound if every assignment
                # to `vname` inside it moves monotonically in `direction` (never resets/reverses it).
                if self._mentions_assign(st.body, vname) and not self._all_assigns_monotone(
                    st.body, vname, direction, pos_step_vars=pos_step_vars
                ):
                    return "BAD"
                if isinstance(st, WhileStmt) and self._mentions_assign(st.cond, vname):
                    return "BAD"
                if (
                    not eff_prog
                    and loop_label is not None
                    and self._contains_continue(
                        st.body, target_label=loop_label, in_inner_loop=True
                    )
                ):
                    return "BAD"
                if (
                    progress is None
                    and id(st) in self._entered
                    and not any(isinstance(n, (BreakStmt, ContinueStmt)) for n in _nodes(st.body))
                ):
                    # It runs at least once: what each of its turns does, the loop does.
                    inner = self._verify_var_progress_block(
                        st.body, vname, direction, pos_step_vars=pos_step_vars
                    )
                    if inner != "BAD":
                        progress = inner
            elif isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr):
                p_if = self._verify_if_progress(
                    st.expr,
                    vname,
                    direction,
                    already_progressed=eff_prog,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
                if p_if == "BAD":
                    return "BAD"
                if p_if is not None and progress is None:
                    progress = p_if
            elif isinstance(st, ExprStmt) and isinstance(st.expr, MatchExpr):
                p_m = self._verify_match_progress(
                    st.expr,
                    vname,
                    direction,
                    already_progressed=eff_prog,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
                if p_m == "BAD":
                    return "BAD"
                if p_m is not None and progress is None:
                    progress = p_m
            elif isinstance(st, ExprStmt) and isinstance(st.expr, (RegionExpr, RawBlockExpr)):
                p_r = self._verify_var_progress_block(
                    st.expr.body,
                    vname,
                    direction,
                    already_progressed=eff_prog,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
                if p_r == "BAD":
                    return "BAD"
                if p_r is not None and progress is None:
                    progress = p_r
            elif isinstance(st, ExprStmt) and isinstance(st.expr, Block):
                p_b = self._verify_var_progress_block(
                    st.expr,
                    vname,
                    direction,
                    already_progressed=eff_prog,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
                if p_b == "BAD":
                    return "BAD"
                if p_b is not None and progress is None:
                    progress = p_b
            elif isinstance(st, ExprStmt):
                if self._mentions_assign(st.expr, vname) or (
                    not eff_prog and self._contains_continue(st.expr, target_label=loop_label)
                ):
                    return "BAD"
        if block.tail_expr is not None:
            te = block.tail_expr
            eff_prog = already_progressed or (progress is not None)
            if isinstance(te, IfExpr):
                p_if = self._verify_if_progress(
                    te,
                    vname,
                    direction,
                    already_progressed=eff_prog,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
                if p_if == "BAD":
                    return "BAD"
                if p_if is not None and progress is None:
                    progress = p_if
            elif isinstance(te, MatchExpr):
                p_m = self._verify_match_progress(
                    te,
                    vname,
                    direction,
                    already_progressed=eff_prog,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
                if p_m == "BAD":
                    return "BAD"
                if p_m is not None and progress is None:
                    progress = p_m
            elif isinstance(te, (RegionExpr, RawBlockExpr)):
                p_r = self._verify_var_progress_block(
                    te.body,
                    vname,
                    direction,
                    already_progressed=eff_prog,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
                if p_r == "BAD":
                    return "BAD"
                if p_r is not None and progress is None:
                    progress = p_r
            elif isinstance(te, Block):
                p_b = self._verify_var_progress_block(
                    te,
                    vname,
                    direction,
                    already_progressed=eff_prog,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
                if p_b == "BAD":
                    return "BAD"
                if p_b is not None and progress is None:
                    progress = p_b
            elif self._mentions_assign(te, vname) or (
                not eff_prog and self._contains_continue(te, target_label=loop_label)
            ):
                return "BAD"
        return progress

    def _verify_match_progress(
        self,
        me: MatchExpr,
        vname: str,
        direction: str,
        *,
        already_progressed: bool = False,
        loop_label: Optional[str] = None,
        pos_step_vars: Optional[Set[str]] = None,
    ) -> Optional[str]:
        if self._mentions_assign(me.scrutinee, vname) or (
            not already_progressed
            and self._contains_continue(me.scrutinee, target_label=loop_label)
        ):
            return "BAD"
        arm_progs: List[Optional[str]] = []
        for arm in me.arms:
            if isinstance(arm.body, Block):
                p = self._verify_var_progress_block(
                    arm.body,
                    vname,
                    direction,
                    already_progressed=already_progressed,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
            elif isinstance(arm.body, (RegionExpr, RawBlockExpr)):
                p = self._verify_var_progress_block(
                    arm.body.body,
                    vname,
                    direction,
                    already_progressed=already_progressed,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
            elif isinstance(arm.body, IfExpr):
                p = self._verify_if_progress(
                    arm.body,
                    vname,
                    direction,
                    already_progressed=already_progressed,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
            elif isinstance(arm.body, MatchExpr):
                p = self._verify_match_progress(
                    arm.body,
                    vname,
                    direction,
                    already_progressed=already_progressed,
                    loop_label=loop_label,
                    pos_step_vars=pos_step_vars,
                )
            else:
                p = None
            if p == "BAD":
                return "BAD"
            if p is None and (
                self._may_set_back(arm.body, vname, direction, pos_step_vars)
                or (
                    not already_progressed
                    and self._contains_continue(arm.body, target_label=loop_label)
                )
            ):
                return "BAD"
            arm_progs.append(p)
        if arm_progs and all(p is not None for p in arm_progs):
            return arm_progs[0]
        return None

    @staticmethod
    def _contains_continue(
        node: Expr,
        *,
        target_label: Optional[str] = None,
        in_inner_loop: bool = False,
    ) -> bool:
        if isinstance(node, Block):
            for s in node.stmts:
                if isinstance(s, ContinueStmt):
                    if not in_inner_loop:
                        if s.label is None or (target_label is not None and s.label == target_label):
                            return True
                    else:
                        if target_label is not None and s.label == target_label:
                            return True
                elif isinstance(s, (WhileStmt, ForStmt, ParForStmt)):
                    if target_label is not None and _FnBodyWalker._contains_continue(
                        s.body, target_label=target_label, in_inner_loop=True
                    ):
                        return True
                elif isinstance(s, ExprStmt) and _FnBodyWalker._contains_continue(
                    s.expr, target_label=target_label, in_inner_loop=in_inner_loop
                ):
                    return True
                elif isinstance(s, LetStmt) and s.init is not None and _FnBodyWalker._contains_continue(
                    s.init, target_label=target_label, in_inner_loop=in_inner_loop
                ):
                    return True
                elif isinstance(s, AssignStmt) and (
                    _FnBodyWalker._contains_continue(
                        s.target, target_label=target_label, in_inner_loop=in_inner_loop
                    )
                    or _FnBodyWalker._contains_continue(
                        s.value, target_label=target_label, in_inner_loop=in_inner_loop
                    )
                ):
                    return True
            if node.tail_expr is not None:
                return _FnBodyWalker._contains_continue(
                    node.tail_expr, target_label=target_label, in_inner_loop=in_inner_loop
                )
            return False
        if isinstance(node, IfExpr):
            return (
                any(
                    _FnBodyWalker._contains_continue(
                        ci.init, target_label=target_label, in_inner_loop=in_inner_loop
                    )
                    for ci in node.cond_inits
                )
                or _FnBodyWalker._contains_continue(
                    node.cond, target_label=target_label, in_inner_loop=in_inner_loop
                )
                or _FnBodyWalker._contains_continue(
                    node.then_block, target_label=target_label, in_inner_loop=in_inner_loop
                )
                or (
                    node.else_branch is not None
                    and _FnBodyWalker._contains_continue(
                        node.else_branch, target_label=target_label, in_inner_loop=in_inner_loop
                    )
                )
            )
        if isinstance(node, (RegionExpr, RawBlockExpr)):
            return _FnBodyWalker._contains_continue(
                node.body, target_label=target_label, in_inner_loop=in_inner_loop
            )
        if isinstance(node, MatchExpr):
            return _FnBodyWalker._contains_continue(
                node.scrutinee, target_label=target_label, in_inner_loop=in_inner_loop
            ) or any(
                _FnBodyWalker._contains_continue(
                    a.body, target_label=target_label, in_inner_loop=in_inner_loop
                )
                for a in node.arms
            )
        return False

    def _holds_ground(self, st: AssignStmt, direction: str) -> bool:
        """`pc += i64(x & 3u64)`: no progress, but nothing undone either. A signed
        counter that overflows traps."""
        return (
            direction == "up"
            and st.op == "+"
            and _never_negative(self.tc, st.value)
            and not is_unsigned_int_type(self.tc.type_of(st.target))
        )

    def _may_set_back(self, node: Any, vname: str, direction: str, pos_step_vars: Optional[Set[str]]) -> bool:
        """True unless every write to `vname` under `node` is a step in `direction`.

        A branch that only steps on some of its paths (an inner scanning loop) then
        leaves the progress already made in place.
        """
        if not self._mentions_assign(node, vname):
            return False
        for n in _nodes(node):
            if isinstance(n, AssignStmt) and isinstance(n.target, IdentExpr) and n.target.name == vname:
                if self._classify_assign_progress(
                    n.value, vname, direction, op=n.op, pos_step_vars=pos_step_vars
                ) is None and not self._holds_ground(n, direction):
                    return True
            if any(not ci.is_decl and ci.name == vname for ci in getattr(n, "cond_inits", ())):
                return True
        return False

    def _verify_if_progress(
        self,
        ife: IfExpr,
        vname: str,
        direction: str,
        *,
        already_progressed: bool = False,
        loop_label: Optional[str] = None,
        pos_step_vars: Optional[Set[str]] = None,
    ) -> Optional[str]:
        if (
            any(
                (not ci.is_decl and ci.name == vname)
                or self._mentions_assign(ci.init, vname)
                for ci in ife.cond_inits
            )
            or self._mentions_assign(ife.cond, vname)
            or (
                not already_progressed
                and self._contains_continue(ife.cond, target_label=loop_label)
            )
        ):
            return "BAD"
        p_then = self._verify_var_progress_block(
            ife.then_block,
            vname,
            direction,
            already_progressed=already_progressed,
            loop_label=loop_label,
            pos_step_vars=pos_step_vars,
        )
        if p_then == "BAD":
            return "BAD"
        if ife.else_branch is None:
            # One-armed if: if it modifies vname negatively or continues without progressing, reject
            if p_then is None and (
                self._may_set_back(ife.then_block, vname, direction, pos_step_vars)
                or (
                    not already_progressed
                    and self._contains_continue(ife.then_block, target_label=loop_label)
                )
            ):
                return "BAD"
            return None
        if isinstance(ife.else_branch, Block):
            p_else = self._verify_var_progress_block(
                ife.else_branch,
                vname,
                direction,
                already_progressed=already_progressed,
                loop_label=loop_label,
                pos_step_vars=pos_step_vars,
            )
        elif isinstance(ife.else_branch, IfExpr):
            p_else = self._verify_if_progress(
                ife.else_branch,
                vname,
                direction,
                already_progressed=already_progressed,
                loop_label=loop_label,
                pos_step_vars=pos_step_vars,
            )
        else:
            p_else = None
        if p_else == "BAD":
            return "BAD"
        if p_then is not None and p_else is not None:
            return p_then
        if (
            p_then is None
            and (
                self._may_set_back(ife.then_block, vname, direction, pos_step_vars)
                or (
                    not already_progressed
                    and self._contains_continue(ife.then_block, target_label=loop_label)
                )
            )
        ) or (
            p_else is None
            and (
                self._may_set_back(ife.else_branch, vname, direction, pos_step_vars)
                or (
                    not already_progressed
                    and self._contains_continue(ife.else_branch, target_label=loop_label)
                )
            )
        ):
            return "BAD"
        return None

    @staticmethod
    def _mentions_assign(node: Expr, vname: str) -> bool:
        if isinstance(node, Block):
            for s in node.stmts:
                if isinstance(s, AssignStmt):
                    if isinstance(s.target, IdentExpr) and s.target.name == vname:
                        return True
                    if _FnBodyWalker._mentions_assign(s.target, vname) or _FnBodyWalker._mentions_assign(
                        s.value, vname
                    ):
                        return True
                elif isinstance(s, ExprStmt) and _FnBodyWalker._mentions_assign(s.expr, vname):
                    return True
                elif isinstance(s, LetStmt) and s.init is not None and _FnBodyWalker._mentions_assign(s.init, vname):
                    return True
                elif isinstance(s, WhileStmt) and (
                    _FnBodyWalker._mentions_assign(s.cond, vname)
                    or _FnBodyWalker._mentions_assign(s.body, vname)
                ):
                    return True
                elif isinstance(s, (ForStmt, ParForStmt)) and (
                    _FnBodyWalker._mentions_assign(s.start, vname)
                    or _FnBodyWalker._mentions_assign(s.end, vname)
                    or _FnBodyWalker._mentions_assign(s.body, vname)
                ):
                    return True
            if node.tail_expr is not None:
                return _FnBodyWalker._mentions_assign(node.tail_expr, vname)
            return False
        if isinstance(node, (RegionExpr, RawBlockExpr)):
            return _FnBodyWalker._mentions_assign(node.body, vname)
        if isinstance(node, IfExpr):
            return (
                any(
                    (not ci.is_decl and ci.name == vname)
                    or _FnBodyWalker._mentions_assign(ci.init, vname)
                    for ci in node.cond_inits
                )
                or _FnBodyWalker._mentions_assign(node.cond, vname)
                or _FnBodyWalker._mentions_assign(node.then_block, vname)
                or (
                    node.else_branch is not None
                    and _FnBodyWalker._mentions_assign(node.else_branch, vname)
                )
            )
        if isinstance(node, MatchExpr):
            return _FnBodyWalker._mentions_assign(node.scrutinee, vname) or any(
                _FnBodyWalker._mentions_assign(a.body, vname) for a in node.arms
            )
        return False

    @staticmethod
    def _all_assigns_monotone(
        node: Expr,
        vname: str,
        direction: str,
        *,
        pos_step_vars: Optional[Set[str]] = None,
    ) -> bool:
        if isinstance(node, Block):
            for s in node.stmts:
                if isinstance(s, AssignStmt):
                    if isinstance(s.target, IdentExpr) and s.target.name == vname:
                        if (
                            _FnBodyWalker._classify_assign_progress(
                                s.value, vname, direction, op=s.op, pos_step_vars=pos_step_vars
                            )
                            is None
                        ):
                            return False
                    if not _FnBodyWalker._all_assigns_monotone(
                        s.target, vname, direction, pos_step_vars=pos_step_vars
                    ) or not _FnBodyWalker._all_assigns_monotone(
                        s.value, vname, direction, pos_step_vars=pos_step_vars
                    ):
                        return False
                elif isinstance(s, ExprStmt):
                    if not _FnBodyWalker._all_assigns_monotone(s.expr, vname, direction, pos_step_vars=pos_step_vars):
                        return False
                elif isinstance(s, LetStmt):
                    if s.init is not None and not _FnBodyWalker._all_assigns_monotone(s.init, vname, direction, pos_step_vars=pos_step_vars):
                        return False
                elif isinstance(s, WhileStmt):
                    if not _FnBodyWalker._all_assigns_monotone(
                        s.cond, vname, direction, pos_step_vars=pos_step_vars
                    ) or not _FnBodyWalker._all_assigns_monotone(
                        s.body, vname, direction, pos_step_vars=pos_step_vars
                    ):
                        return False
                elif isinstance(s, (ForStmt, ParForStmt)):
                    if (
                        not _FnBodyWalker._all_assigns_monotone(s.start, vname, direction, pos_step_vars=pos_step_vars)
                        or not _FnBodyWalker._all_assigns_monotone(s.end, vname, direction, pos_step_vars=pos_step_vars)
                        or not _FnBodyWalker._all_assigns_monotone(s.body, vname, direction, pos_step_vars=pos_step_vars)
                    ):
                        return False
            if node.tail_expr is not None:
                return _FnBodyWalker._all_assigns_monotone(node.tail_expr, vname, direction, pos_step_vars=pos_step_vars)
            return True
        if isinstance(node, (RegionExpr, RawBlockExpr)):
            return _FnBodyWalker._all_assigns_monotone(node.body, vname, direction, pos_step_vars=pos_step_vars)
        if isinstance(node, IfExpr):
            return (
                all(
                    (ci.is_decl or ci.name != vname)
                    and _FnBodyWalker._all_assigns_monotone(ci.init, vname, direction, pos_step_vars=pos_step_vars)
                    for ci in node.cond_inits
                )
                and _FnBodyWalker._all_assigns_monotone(node.cond, vname, direction, pos_step_vars=pos_step_vars)
                and _FnBodyWalker._all_assigns_monotone(node.then_block, vname, direction, pos_step_vars=pos_step_vars)
                and (
                    node.else_branch is None
                    or _FnBodyWalker._all_assigns_monotone(node.else_branch, vname, direction, pos_step_vars=pos_step_vars)
                )
            )
        if isinstance(node, MatchExpr):
            return _FnBodyWalker._all_assigns_monotone(node.scrutinee, vname, direction, pos_step_vars=pos_step_vars) and all(
                _FnBodyWalker._all_assigns_monotone(a.body, vname, direction, pos_step_vars=pos_step_vars) for a in node.arms
            )
        return True

    @staticmethod
    def _all_assigns_preserve_pos(
        node: Expr,
        vname: str,
        pos_vars: Set[str],
        nonneg_vars: Set[str],
        *,
        allow_zero_init: bool = False,
    ) -> bool:
        """Return True iff every assignment to `vname` in `node` preserves `vname >= 1` (or `>= 0` if `allow_zero_init`)."""
        def _is_nonneg_lit_or_var(e: Expr) -> bool:
            if isinstance(e, CastExpr):
                return _is_nonneg_lit_or_var(e.expr)
            if isinstance(e, LitExpr) and e.kind == "int" and isinstance(e.value, int):
                return e.value >= 0
            if isinstance(e, IdentExpr):
                return e.name in nonneg_vars or e.name in pos_vars or e.name == vname
            if isinstance(e, BinExpr) and e.op in ("+", "*"):
                return _is_nonneg_lit_or_var(e.left) and _is_nonneg_lit_or_var(e.right)
            return False

        def _is_pos_lit_or_var(e: Expr) -> bool:
            if isinstance(e, CastExpr):
                return _is_pos_lit_or_var(e.expr)
            if isinstance(e, LitExpr) and e.kind == "int" and isinstance(e.value, int):
                return e.value >= 1
            if isinstance(e, IdentExpr):
                return e.name in pos_vars or (not allow_zero_init and e.name == vname)
            if isinstance(e, BinExpr):
                if e.op == "+":
                    return (
                        (_is_pos_lit_or_var(e.left) and _is_nonneg_lit_or_var(e.right))
                        or (_is_nonneg_lit_or_var(e.left) and _is_pos_lit_or_var(e.right))
                    )
                if e.op == "*":
                    return _is_pos_lit_or_var(e.left) and _is_pos_lit_or_var(e.right)
            return False

        def _assign_ok(st: AssignStmt) -> bool:
            if st.op == "+":
                return _is_nonneg_lit_or_var(st.value)
            if st.op == "*":
                return _is_nonneg_lit_or_var(st.value) if allow_zero_init else _is_pos_lit_or_var(st.value)
            if st.op is None:
                return _is_nonneg_lit_or_var(st.value) if allow_zero_init else _is_pos_lit_or_var(st.value)
            return False

        if isinstance(node, Block):
            for s in node.stmts:
                if isinstance(s, AssignStmt):
                    if isinstance(s.target, IdentExpr) and s.target.name == vname:
                        if not _assign_ok(s):
                            return False
                elif isinstance(s, ExprStmt):
                    if not _FnBodyWalker._all_assigns_preserve_pos(s.expr, vname, pos_vars, nonneg_vars, allow_zero_init=allow_zero_init):
                        return False
                elif isinstance(s, WhileStmt):
                    if not _FnBodyWalker._all_assigns_preserve_pos(s.body, vname, pos_vars, nonneg_vars, allow_zero_init=allow_zero_init):
                        return False
                elif isinstance(s, (ForStmt, ParForStmt)):
                    if not _FnBodyWalker._all_assigns_preserve_pos(s.body, vname, pos_vars, nonneg_vars, allow_zero_init=allow_zero_init):
                        return False
            if node.tail_expr is not None:
                return _FnBodyWalker._all_assigns_preserve_pos(node.tail_expr, vname, pos_vars, nonneg_vars, allow_zero_init=allow_zero_init)
            return True
        if isinstance(node, (RegionExpr, RawBlockExpr)):
            return _FnBodyWalker._all_assigns_preserve_pos(node.body, vname, pos_vars, nonneg_vars, allow_zero_init=allow_zero_init)
        if isinstance(node, IfExpr):
            return (
                all(ci.is_decl or ci.name != vname for ci in node.cond_inits)
                and _FnBodyWalker._all_assigns_preserve_pos(node.then_block, vname, pos_vars, nonneg_vars, allow_zero_init=allow_zero_init)
                and (
                    node.else_branch is None
                    or _FnBodyWalker._all_assigns_preserve_pos(node.else_branch, vname, pos_vars, nonneg_vars, allow_zero_init=allow_zero_init)
                )
            )
        if isinstance(node, MatchExpr):
            return all(
                _FnBodyWalker._all_assigns_preserve_pos(a.body, vname, pos_vars, nonneg_vars, allow_zero_init=allow_zero_init)
                for a in node.arms
            )
        return True

    @staticmethod
    def _is_step_expr_pos(e: Expr, pos_step_vars: Optional[Set[str]]) -> bool:
        if isinstance(e, CastExpr):
            return _FnBodyWalker._is_step_expr_pos(e.expr, pos_step_vars)
        if isinstance(e, LitExpr) and e.kind == "int" and isinstance(e.value, int):
            return e.value >= 1
        if pos_step_vars and isinstance(e, IdentExpr) and e.name in pos_step_vars:
            return True
        if isinstance(e, BinExpr):
            if e.op == "*":
                return (
                    _FnBodyWalker._is_step_expr_pos(e.left, pos_step_vars)
                    and _FnBodyWalker._is_step_expr_pos(e.right, pos_step_vars)
                )
            if e.op == "+":
                l_pos = _FnBodyWalker._is_step_expr_pos(e.left, pos_step_vars)
                r_pos = _FnBodyWalker._is_step_expr_pos(e.right, pos_step_vars)
                l_nn = l_pos or (isinstance(e.left, LitExpr) and e.left.kind == "int" and isinstance(e.left.value, int) and e.left.value >= 0)
                r_nn = r_pos or (isinstance(e.right, LitExpr) and e.right.kind == "int" and isinstance(e.right.value, int) and e.right.value >= 0)
                return (l_pos and r_nn) or (l_nn and r_pos)
        return False

    @staticmethod
    def _classify_assign_progress(
        rhs: Expr,
        vname: str,
        direction: str,
        *,
        op: Optional[str] = None,
        pos_step_vars: Optional[Set[str]] = None,
    ) -> Optional[str]:
        if op is not None:
            if isinstance(rhs, LitExpr) and rhs.kind == "int" and isinstance(rhs.value, int):
                k = rhs.value
                if direction == "down":
                    if op == "-" and k >= 1:
                        return "linear"
                    if op == "/" and k >= 2:
                        return "halving"
                    if op == ">>" and k >= 1:
                        return "halving"
                elif direction == "up":
                    if op == "+" and k >= 1:
                        return "linear"
            elif _FnBodyWalker._is_step_expr_pos(rhs, pos_step_vars):
                if direction == "up" and op == "+":
                    return "linear"
                if direction == "down" and op == "-":
                    return "linear"
            return None
        if isinstance(rhs, BinExpr) and isinstance(rhs.left, IdentExpr) and rhs.left.name == vname:
            if isinstance(rhs.right, LitExpr) and rhs.right.kind == "int" and isinstance(rhs.right.value, int):
                k = rhs.right.value
                if direction == "down":
                    if rhs.op == "-" and k >= 1:
                        return "linear"
                    if rhs.op == "/" and k >= 2:
                        return "halving"
                    if rhs.op == ">>" and k >= 1:
                        return "halving"
                elif direction == "up":
                    if rhs.op == "+" and k >= 1:
                        return "linear"
            elif _FnBodyWalker._is_step_expr_pos(rhs.right, pos_step_vars):
                if direction == "up" and rhs.op == "+":
                    return "linear"
                if direction == "down" and rhs.op == "-":
                    return "linear"
        elif (
            isinstance(rhs, BinExpr)
            and rhs.op == "+"
            and direction == "up"
            and isinstance(rhs.right, IdentExpr)
            and rhs.right.name == vname
            and _FnBodyWalker._is_step_expr_pos(rhs.left, pos_step_vars)
        ):
            return "linear"
        return None

    def _walk_expr(self, expr: Expr) -> Tuple[_SymTrace, bool]:
        if isinstance(expr, LitExpr):
            return _SymTrace.empty(), False

        if isinstance(expr, IdentExpr):
            return _SymTrace.empty(), False

        if isinstance(expr, PathExpr):
            # 0-ary enum constructor
            return self._ctor_alloc_trace(self.tc.type_of(expr), expr.span), False

        if isinstance(expr, Block):
            return self._walk_block(expr, is_region=False)

        if isinstance(expr, RegionExpr):
            return self._walk_block(expr.body, is_region=True)

        if isinstance(expr, RawBlockExpr):
            return self._walk_block(expr.body, is_region=False)

        if isinstance(expr, SizeofExpr):
            return _SymTrace.empty(), False

        if isinstance(expr, ChainedCmpExpr):
            acc = _SymTrace.empty()
            for opnd in expr.operands:
                to, _ = self._walk_expr(opnd)
                acc = acc.seq(to)
            return acc, False

        if isinstance(expr, TernaryExpr):
            tc, _ = self._walk_expr(expr.cond)
            tt, _ = self._walk_expr(expr.then_expr)
            te, _ = self._walk_expr(expr.else_expr)
            return tc.seq(tt).seq(te), False

        if isinstance(expr, IfExpr):
            t_init = _SymTrace.empty()
            cond_init_mut: Set[str] = set()
            cond_init_decls: Set[str] = set()
            for ci in expr.cond_inits:
                ti, _ = self._walk_expr(ci.init)
                t_init = t_init.seq(ti)
                if ci.is_decl:
                    cond_init_decls.add(ci.name)
                else:
                    cond_init_mut.add(ci.name)
            if cond_init_mut:
                self._invalidate_vars(cond_init_mut)
            t_cond, _ = self._walk_expr(expr.cond)
            t_cond = t_init.seq(t_cond)
            saved_guard = self._in_halving_guard
            # Inside then-branch: refine any static upper-bound guard `if count <= MAX_CAP { ... }`
            saved_int_if = dict(self.int_rels)
            saved_nonneg_if = set(self.nonneg_vars)
            saved_pos_if = set(self.pos_vars)
            saved_rg_if = set(self.rel_guards)
            self._apply_upper_bounds(expr.cond, negate=False)
            t_then, then_ret = self._walk_block(expr.then_block, is_region=False)
            self.int_rels = saved_int_if
            self.nonneg_vars = saved_nonneg_if
            self.pos_vars = saved_pos_if
            self.rel_guards = saved_rg_if
            mut_then = (
                set()
                if then_ret
                else self._collect_mutated_outer_vars(expr.then_block, local_decls=cond_init_decls)
            )
            if expr.else_branch is None:
                if then_ret and not self._block_has_rec_call(expr.then_block):
                    self.has_base_case = True
                if mut_then:
                    self._invalidate_vars(mut_then)
                return t_cond.seq(t_then.branch(_SymTrace.empty())), False
            if not self._block_has_rec_call(expr.then_block):
                self.has_base_case = True
            if self._cond_guards_gt_one(expr.cond):
                self._in_halving_guard = True
            saved_int_else = dict(self.int_rels)
            saved_nonneg_else = set(self.nonneg_vars)
            saved_pos_else = set(self.pos_vars)
            saved_rg_else = set(self.rel_guards)
            self._apply_upper_bounds(expr.cond, negate=True)
            if isinstance(expr.else_branch, Block):
                t_else, else_ret = self._walk_block(expr.else_branch, is_region=False)
            else:
                t_else, else_ret = self._walk_expr(expr.else_branch)
            self.int_rels = saved_int_else
            self.nonneg_vars = saved_nonneg_else
            self.pos_vars = saved_pos_else
            self.rel_guards = saved_rg_else
            self._in_halving_guard = saved_guard
            mut_else = (
                set()
                if else_ret
                else self._collect_mutated_outer_vars(expr.else_branch)
            )
            if mut_then or mut_else:
                self._invalidate_vars(mut_then | mut_else)
            if not self._block_has_rec_call(expr.else_branch):
                self.has_base_case = True
            return t_cond.seq(t_then.branch(t_else)), (then_ret and else_ret)

        if isinstance(expr, MatchExpr):
            t_scrut, _ = self._walk_expr(expr.scrutinee)
            scrut_root: Optional[str] = None
            if isinstance(expr.scrutinee, IdentExpr):
                sname = expr.scrutinee.name
                scrut_root = self.subterm_of.get(sname, sname)

            arm_traces: List[_SymTrace] = []
            all_ret = True
            mut_arms: Set[str] = set()
            for arm in expr.arms:
                saved_sub = dict(self.subterm_of)
                saved_int = dict(self.int_rels)
                saved_nonneg = set(self.nonneg_vars)
                if scrut_root is not None:
                    self._bind_pattern_subterms(arm.pattern, scrut_root)
                t_arm, arm_ret = self._walk_expr(arm.body)
                if not self._block_has_rec_call(arm.body):
                    self.has_base_case = True
                if not arm_ret:
                    mut_arms |= self._collect_mutated_outer_vars(arm.body)
                arm_traces.append(t_arm)
                all_ret = all_ret and arm_ret
                self.subterm_of = saved_sub
                self.int_rels = saved_int
                self.nonneg_vars = saved_nonneg

            if mut_arms:
                self._invalidate_vars(mut_arms)
            if not arm_traces:
                return t_scrut, False
            merged = arm_traces[0]
            for at in arm_traces[1:]:
                merged = merged.branch(at)
            return t_scrut.seq(merged), all_ret

        if isinstance(expr, ParallelExpr):
            t_sh, _ = self._walk_expr(expr.shared)
            t_l, _ = self._walk_expr(expr.left)
            t_r, _ = self._walk_expr(expr.right)
            return t_sh.seq(t_l.parallel(t_r)), False

        if isinstance(expr, ParReduceExpr):
            return self._walk_for(expr), False

        if isinstance(expr, ClosureExpr):
            # Allocation of closure environment AND conservative walk of closure body
            # so unbounded loops or large stack allocations inside closures cannot bypass AARA!
            ty = self.tc.type_of(expr)
            c_sz = max(_CLOSURE_MIN_BYTES, c_size_estimate(ty, self.tc.enums, self.tc.structs))
            body_tr, _ = self._walk_expr(expr.body)
            env_tr = _SymTrace.alloc(_SymPoly.const(c_sz))
            return env_tr.seq(_SymTrace.scoped(_SymPoly.const(_FRAME_CALL_BYTES), body_tr, reclaim_body_net=True)), False

        if isinstance(expr, VarArrayNewExpr):
            t_cap, _ = self._walk_expr(expr.cap)
            ty = self.tc.type_of(expr)
            elem_sz = 8
            if isinstance(ty, VarArrayTy):
                elem_sz = max(1, c_size_estimate(ty.elem, self.tc.enums, self.tc.structs))
            rel = self._eval_int_rel(expr.cap)
            sp = self._rel_to_nonneg_sympoly(rel, expr.span, record_neg_cap=True)
            if sp is None:
                if self.negative_vararray_cap_span is not None:
                    if self.negative_vararray_cap_expr is None:
                        self.negative_vararray_cap_expr = _format_expr_short(expr.cap)
                elif self.invalid_poly_span is None:
                    self.invalid_poly_span = expr.span
                    self.invalid_poly_expr = _format_expr_short(expr.cap)
                    self.invalid_poly_kind = "VarArray"
                return t_cap, False
            if sp.c_H == 0 and sp.c_B == 0 and sp.max_binom_deg() == 0:
                raw_b = sp.binom[0] * elem_sz
                aligned_b = ((raw_b + 31) // 32) * 32
                alloc_bytes = _SymPoly.const(_VARARRAY_HDR_BYTES + aligned_b)
            else:
                alloc_bytes = _SymPoly.const(_VARARRAY_HDR_BYTES + _ALIGN32_PAD_BYTES) + sp.scale(elem_sz)
            return t_cap.seq(_SymTrace.alloc(alloc_bytes)), False

        if isinstance(expr, ArrayRepeatExpr):
            tv, _ = self._walk_expr(expr.value)
            return tv, False

        if isinstance(expr, ArrayFillExpr):
            acc = _SymTrace.empty()
            for pe in expr.prefix:
                tp, _ = self._walk_expr(pe)
                acc = acc.seq(tp)
            for ent in expr.entries:
                ts, _ = self._walk_expr(ent.start)
                acc = acc.seq(ts)
                if ent.end is not None:
                    te, _ = self._walk_expr(ent.end)
                    acc = acc.seq(te)
                tv, _ = self._walk_expr(ent.value)
                acc = acc.seq(tv)
            if expr.fill is not None:
                tf, _ = self._walk_expr(expr.fill)
                acc = acc.seq(tf)
            return acc, False

        if isinstance(expr, RangeExpr):
            ts, _ = self._walk_expr(expr.start)
            te, _ = self._walk_expr(expr.end)
            return ts.seq(te), False

        if isinstance(expr, UninitExpr):
            return _SymTrace.empty(), False

        if isinstance(expr, ArrayLitExpr):
            acc = _SymTrace.empty()
            for el in expr.elems:
                te, _ = self._walk_expr(el)
                acc = acc.seq(te)
            return acc, False

        if isinstance(expr, VarArrayLitExpr):
            acc = _SymTrace.empty()
            for el in expr.elems:
                te, _ = self._walk_expr(el)
                acc = acc.seq(te)
            ty = self.tc.type_of(expr)
            elem_sz = 8
            if isinstance(ty, VarArrayTy):
                elem_sz = max(1, c_size_estimate(ty.elem, self.tc.enums, self.tc.structs))
            raw_b = len(expr.elems) * elem_sz
            aligned_b = ((raw_b + 31) // 32) * 32
            alloc_bytes = _SymPoly.const(_VARARRAY_HDR_BYTES + aligned_b)
            return acc.seq(_SymTrace.alloc(alloc_bytes)), False

        if isinstance(expr, ChanNewExpr):
            acc = _SymTrace.empty()
            if expr.producers is not None:
                tp, _ = self._walk_expr(expr.producers)
                acc = acc.seq(tp)
            tc_e, _ = self._walk_expr(expr.cap)
            acc = acc.seq(tc_e)
            ty = self.tc.type_of(expr)
            elem_sz = 8
            if isinstance(ty, ChanTy):
                elem_sz = max(8, c_size_estimate(ty.elem, self.tc.enums, self.tc.structs))
            rel = self._eval_int_rel(expr.cap)
            sp = self._rel_to_nonneg_sympoly(rel, expr.span, record_neg_cap=True)
            if sp is None:
                if self.invalid_poly_span is None:
                    self.invalid_poly_span = expr.span
                    self.invalid_poly_expr = _format_expr_short(expr.cap)
                    self.invalid_poly_kind = "chan"
                return acc, False
            alloc_bytes = _SymPoly.const(_CHANNEL_HDR_BYTES) + sp.scale(elem_sz)
            return acc.seq(_SymTrace.alloc(alloc_bytes)), False

        if isinstance(expr, CallExpr):
            ct = self.tc.call_targets.get(id(expr))
            if ct is not None and ct.kind in ("run_phases", "run_until_idle"):
                # Each phase is a call that gives its memory back on return, so
                # repeating them (the scheduler's rounds) adds nothing.
                trace = _SymTrace.empty()
                for call in self.tc.run_phases_calls[id(expr)].calls:
                    trace = trace.seq(self._walk_call(call))
                return trace, False
            return self._walk_call(expr), False

        if isinstance(expr, (BinExpr, IndexExpr)):
            l = expr.left if isinstance(expr, BinExpr) else expr.target
            r = expr.right if isinstance(expr, BinExpr) else expr.index
            tl, _ = self._walk_expr(l)
            tr, _ = self._walk_expr(r)
            return tl.seq(tr), False

        if isinstance(expr, SubSliceExpr):
            tt, _ = self._walk_expr(expr.target)
            ts, _ = self._walk_expr(expr.start)
            te, _ = self._walk_expr(expr.end)
            return tt.seq(ts).seq(te), False

        if isinstance(expr, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
            sub = (
                expr.operand
                if isinstance(expr, UnaryExpr)
                else (expr.expr if isinstance(expr, CastExpr) else expr.target)
            )
            ts, _ = self._walk_expr(sub)
            return ts, False

        if isinstance(expr, TupleExpr):
            acc = _SymTrace.empty()
            for el in expr.elems:
                te, _ = self._walk_expr(el)
                acc = acc.seq(te)
            return acc, False

        if isinstance(expr, StructLitExpr):
            acc = _SymTrace.empty()
            for _, fe in expr.fields:
                te, _ = self._walk_expr(fe)
                acc = acc.seq(te)
            return acc, False

        if isinstance(expr, TryExpr):
            te, _ = self._walk_expr(expr.expr)
            return te, False

        return _SymTrace.empty(), False

    def _walk_call(self, expr: CallExpr) -> _SymTrace:
        acc = _SymTrace.empty()
        for a in expr.args:
            ta, _ = self._walk_expr(a)
            acc = acc.seq(ta)
        # What was known about a variable no longer holds once a callee wrote it.
        self._invalidate_vars(_written_by_calls(self.tc, expr))

        ct = self.tc.call_targets.get(id(expr))
        if ct is None:
            return acc

        if ct.kind == "ctor" or ct.kind == "option_some":
            ty = self.tc.type_of(expr)
            return acc.seq(self._ctor_alloc_trace(ty, expr.span))

        if ct.kind == "builtin":
            if ct.name == "push" and len(expr.args) >= 1 and isinstance(expr.args[0], IdentExpr):
                arr_name = expr.args[0].name
                if arr_name in self.vm_arrs:
                    arr_ty = self.tc.type_of(expr.args[0])
                    esz = 8
                    if isinstance(arr_ty, VarArrayTy):
                        esz = max(1, c_size_estimate(arr_ty.elem, self.tc.enums, self.tc.structs))
                    return acc.seq(_SymTrace.alloc(_SymPoly.const(esz)))
            return acc

        if ct.kind == "extern":
            return acc

        if ct.kind == "fn":
            if ct.name in self.v.fuel_scc:
                # What this frame still holds while the callee runs, as for self-recursion.
                self.v.fuel_live.extend(self._live_net + nv for nv in acc.net_vecs)
                return acc
            if ct.name == self.fdef.name:
                # Self-recursive call: record for recurrence constraint emission
                arg_rels = tuple(self._eval_int_rel(a) for a in expr.args)
                # Overhead held across call is live net in enclosing scope + arg net
                max_ov = self._live_net + acc.net_vecs[0]
                for nv in acc.net_vecs[1:]:
                    cand = self._live_net + nv
                    if cand.dominates(max_ov):
                        max_ov = cand
                self.rec_calls.append(
                    _RecCallRecord(
                        callee=ct.name,
                        arg_rels=arg_rels,
                        frame_overhead=max_ov,
                        local_net_before=max_ov,
                        is_in_halving_guard=self._in_halving_guard,
                        span=expr.span,
                        arg_exprs=tuple(expr.args),
                        active_guards=tuple(sorted(self.rel_guards)),
                        active_midpoints=tuple(
                            (m, lo, hi) for m, (lo, hi) in sorted(self.midpoints.items())
                        ),
                        active_var_offsets=tuple(
                            (v, b, d) for v, (b, d) in sorted(self.var_offsets.items())
                        ),
                        active_pos_vars=tuple(sorted(self.pos_vars)),
                    )
                )
                return acc

            # Non-recursive call to verified callee
            callee_cert = self.v.certs.get(ct.name)
            if callee_cert is not None:
                c_hwm = self._eval_callee_hwm(callee_cert, expr)
                c_net = self.v.fn_return_net_bytes.get(ct.name, _SymPoly.zero())
                call_tr = _SymTrace((c_hwm,), (c_net,))
                return acc.seq(call_tr)

        if ct.kind in ("closure", "local"):
            # Indirect call to an opaque function-pointer parameter cannot be statically stack-bounded under #[aara(budget=K)]
            if (
                self.budget_bytes is not None
                and isinstance(expr.callee, IdentExpr)
                and any(p.name == expr.callee.name for p in self.fdef.params)
            ):
                if self.invalid_poly_span is None:
                    self.invalid_poly_span = expr.span
                    self.invalid_poly_expr = expr.callee.name
                    self.invalid_poly_kind = "indirect_call"
            return acc.seq(
                _SymTrace.scoped(_SymPoly.const(_FRAME_CALL_BYTES), _SymTrace.empty(), reclaim_body_net=True)
            )

        return acc

    def _eval_struct_size(self, expr: Expr) -> Optional[_SymPoly]:
        """Estimate structural size of an algebraic enum/VarArray expression if statically known."""
        if isinstance(expr, PathExpr):
            # 0-ary constructor (e.g. Nil)
            return _SymPoly.const(0)
        if isinstance(expr, IdentExpr):
            if expr.name in self.struct_sizes:
                return self.struct_sizes[expr.name]
            if expr.name in self.arr_caps:
                return self.arr_caps[expr.name]
            return None
        if isinstance(expr, CallExpr):
            ct = self.tc.call_targets.get(id(expr))
            if ct is not None and ct.kind == "ctor":
                total = _SymPoly.const(1)
                for a in expr.args:
                    aty = self.tc.type_of(a)
                    if isinstance(aty, EnumTy) and aty.name in self.tc.enums and self.tc.enums[aty.name].is_recursive:
                        sub = self._eval_struct_size(a)
                        if sub is None:
                            return None
                        total = total + sub
                return total
            if ct is not None and ct.kind == "fn" and ct.name in self.v.fn_size_params:
                _, p_idx, p_kind = self.v.fn_size_params[ct.name]
                if p_idx is not None and p_idx < len(expr.args) and p_kind == "structural":
                    return self._eval_struct_size(expr.args[p_idx])
        return None

    def _eval_callee_hwm(self, cert: FnAaraCertificate, call: CallExpr) -> _SymPoly:
        if cert.size_param is None:
            return _SymPoly.const(cert.hwm_bytes_const)
        _, p_idx, _ = self.v.fn_size_params[cert.fn_name]
        if p_idx is not None and p_idx < len(call.args):
            arg = call.args[p_idx]
            rel = self._eval_int_rel(arg)
            if rel.kind == "const" and rel.val >= 0:
                q_vals = [cert.coeffs_q[k] for k in basis_names_for_degree(cert.degree)]
                val_q = eval_phi_q(q_vals, cert.degree, rel.val)
                return _SymPoly.const(ceil_fraction(val_q))
            ssz = self._eval_struct_size(arg)
            if ssz is not None:
                c_val = ssz.const_val()
                if c_val is not None and c_val >= 0:
                    q_vals = [cert.coeffs_q[k] for k in basis_names_for_degree(cert.degree)]
                    val_q = eval_phi_q(q_vals, cert.degree, c_val)
                    return _SymPoly.const(ceil_fraction(val_q))
        if self.size_param is None:
            # Caller has no size parameter; use call-site constant bound or certified constant HWM
            return _SymPoly.const(cert.hwm_bytes_const)
        # Symbolic argument bound: verify `arg` does not grow super-linearly (e.g., `callee(n * n)`)!
        c0 = ceil_fraction(cert.coeffs_q.get("1", Fraction(0)))
        c1 = ceil_fraction(cert.coeffs_q.get("n", Fraction(0)))
        cH = ceil_fraction(cert.coeffs_q.get("H", Fraction(0)))
        cB = ceil_fraction(cert.coeffs_q.get("B", Fraction(0)))
        b_list = [c0, c1]
        for k in range(2, cert.degree + 1):
            b_list.append(ceil_fraction(cert.coeffs_q.get(f"C{k}", Fraction(0))))
        has_var_growth = (cH > 0) or (cB > 0) or any(x > 0 for x in b_list[1:])
        if has_var_growth and p_idx is not None and p_idx < len(call.args):
            arg_e = call.args[p_idx]
            rel_s = self._eval_int_rel(arg_e)
            if rel_s.kind in ("param_n", "n_minus_const", "n_half_floor", "n_half_ceil", "subterm"):
                pass  # arg <= n: substituting k := n is sound
            elif rel_s.kind == "n_plus_const" and rel_s.val >= 0 and cert.degree <= 1 and cB == 0:
                b_list[0] += (c1 + cH) * rel_s.val
            elif rel_s.kind == "poly" and rel_s.poly is not None:
                ap = rel_s.poly
                if ap.max_binom_deg() == 1 and ap.c_H == 0 and ap.c_B == 0 and cert.degree <= 1 and cB == 0:
                    a_lin = ap.binom[1] if len(ap.binom) > 1 else 1
                    b_lin = ap.binom[0] if len(ap.binom) > 0 else 0
                    b_list[0] += (c1 + cH) * max(0, b_lin)
                    b_list[1] = c1 * max(1, a_lin)
                    cH = cH * max(1, a_lin)
                else:
                    if self.invalid_poly_span is None:
                        self.invalid_poly_span = call.span
                        self.invalid_poly_expr = _format_expr_short(arg_e)
                        self.invalid_poly_kind = "callee_arg"
            else:
                # Unknown/nonlinear argument (e.g., `callee(n * n)`) cannot be bounded by `k := n`!
                if self._eval_struct_size(arg_e) is None:
                    if self.invalid_poly_span is None:
                        self.invalid_poly_span = call.span
                        self.invalid_poly_expr = _format_expr_short(arg_e)
                        self.invalid_poly_kind = "callee_arg"
        return _SymPoly(tuple(b_list), cH, cB)

    def _ctor_alloc_trace(self, ty: Type, span: SourceSpan) -> _SymTrace:
        """Only a recursive enum takes a cell of region memory; any other one is a
        plain value, as a struct is."""
        if isinstance(ty, EnumTy) and ty.name in self.tc.enums and self.tc.enums[ty.name].is_recursive:
            return _SymTrace.alloc(_SymPoly.const(ZC_IM_CELL_BYTES))
        return _SymTrace.empty()

    def _bind_pattern_subterms(self, pat: Pattern, root_param: str) -> None:
        if isinstance(pat, CtorPat):
            for sub in pat.args:
                if isinstance(sub, VarPat) and id(sub) not in self.tc.varpat_ctors:
                    self.subterm_of[sub.name] = root_param
                else:
                    self._bind_pattern_subterms(sub, root_param)
        elif isinstance(pat, TuplePat):
            for sub in pat.elems:
                self._bind_pattern_subterms(sub, root_param)


# ============================================================================
# 9. RaML Polynomial Resource Potential (Degree <= 3) & Non-Monotone RAM HWM
# ============================================================================

RAML_MAX_POLY_DEGREE = 3


def raml_linear_shift(q: Sequence[Union[int, Fraction]]) -> Tuple[Fraction, ...]:
    """RaML exact linear-shift operator C(q_0, ..., q_m) = (q_0+q_1, ..., q_{m-1}+q_m, q_m).

    Satisfies the exact Pascal binomial identity for every integer n >= 0:
      Phi_{q}(n + 1) == Phi_{C(q)}(n) == Phi_{q}(n) + Phi_{Delta(q)}(n).
    """
    qs = [Fraction(v) for v in q]
    if not qs:
        return ()
    out: List[Fraction] = []
    for k in range(len(qs) - 1):
        out.append(qs[k] + qs[k + 1])
    out.append(qs[-1])
    return tuple(out)


def raml_potential_diff(q: Sequence[Union[int, Fraction]]) -> Tuple[Fraction, ...]:
    """RaML exact potential release Delta(q_0, ..., q_m) = (q_1, ..., q_m, 0)."""
    qs = [Fraction(v) for v in q]
    if not qs:
        return ()
    return tuple(qs[1:] + [Fraction(0)])


def raml_eval_binom_poly(q: Sequence[Union[int, Fraction]], n: int) -> Fraction:
    """Evaluate exact binomial polynomial Phi_q(n) = sum_{k=0}^m q_k * C(n, k) (zero floats)."""
    if n < 0:
        raise ValueError(f"raml_eval_binom_poly requires n >= 0, got {n}")
    acc = Fraction(0)
    for k, qk in enumerate(q):
        acc += Fraction(qk) * math.comb(n, k)
    return acc


@dataclass(frozen=True)
class RaMLPolyBound:
    """Certified RaML polynomial potential bound q_0 + q_1*C(n,1) + ... + q_d*C(n,d)."""

    degree: int
    coeffs_q: Tuple[Fraction, ...]
    shifted_q: Tuple[Fraction, ...]
    diff_q: Tuple[Fraction, ...]
    lp_status: str
    dual_verified: bool
    Dp: int
    q_int: Tuple[int, ...]
    Dd: int
    y_int: Tuple[int, ...]

    def eval_at(self, n: int) -> Fraction:
        return raml_eval_binom_poly(self.coeffs_q, n)

    def describe(self) -> str:
        terms: List[str] = []
        for k, qk in enumerate(self.coeffs_q):
            if qk == 0:
                continue
            c_str = str(qk.numerator) if qk.denominator == 1 else f"({qk.numerator}/{qk.denominator})"
            if k == 0:
                terms.append(c_str)
            elif k == 1:
                terms.append(f"{c_str}*n")
            else:
                terms.append(f"{c_str}*C(n,{k})")
        return " + ".join(terms) if terms else "0"


def solve_raml_polynomial_bound(
    step_costs_binom: Sequence[Union[int, Fraction]],
    *,
    base_cost: Union[int, Fraction] = 0,
    extra_point_bounds: Sequence[Tuple[int, Union[int, Fraction]]] = (),
    degree: int = RAML_MAX_POLY_DEGREE,
    n_ref: int = _DEFAULT_N_REF,
) -> RaMLPolyBound:
    """Synthesize a certified degree <= 3 RaML polynomial bound via pure linear Fraction LP.

    Using the linear-shift operator C(q) = q + Delta(q), requiring:
      - Phi_q(0) = q_0 >= base_cost
      - Delta(q)_k = q_{k+1} >= step_costs_binom[k]  (for 0 <= k < degree)
      - Phi_q(n_i) >= req_i  for any extra sample constraints `(n_i, req_i)`
    minimizes Phi_q(n_ref) in exact rational Simplex (`solve_lp_exact_q`) and verifies
    global optimality via cleared-denominator Strong Duality (`check_dual_opt_int`).
    """
    if degree < 0 or degree > RAML_MAX_POLY_DEGREE:
        raise ValueError(f"RaML polynomial degree must be in [0, {RAML_MAX_POLY_DEGREE}], got {degree}")
    if len(step_costs_binom) > degree:
        raise ValueError(
            f"step_costs_binom length {len(step_costs_binom)} exceeds degree {degree}"
        )
    if n_ref < 0:
        raise ValueError(f"n_ref must be >= 0, got {n_ref}")

    ncols = degree + 1
    A_rows: List[List[Fraction]] = []
    b_vals: List[Fraction] = []

    # Base constraint: q_0 >= base_cost
    row_base = [Fraction(0)] * ncols
    row_base[0] = Fraction(1)
    A_rows.append(row_base)
    b_vals.append(Fraction(base_cost))

    # Linear-shift step constraints: (C(q) - q)_k = q_{k+1} >= step_costs_binom[k]
    for k, cost_k in enumerate(step_costs_binom):
        row_s = [Fraction(0)] * ncols
        row_s[k + 1] = Fraction(1)
        A_rows.append(row_s)
        b_vals.append(Fraction(cost_k))

    # Optional concrete point lower bounds: sum_j C(n_i, j) * q_j >= req_i
    for n_pt, req_pt in extra_point_bounds:
        if n_pt < 0:
            raise ValueError(f"extra_point_bounds requires n >= 0, got {n_pt}")
        A_rows.append([Fraction(math.comb(n_pt, j)) for j in range(ncols)])
        b_vals.append(Fraction(req_pt))

    # Objective: minimize Phi_q(n_ref) + slight tie-breaker on higher terms so unused terms = 0
    c_obj = [Fraction(math.comb(n_ref, j)) + Fraction(1) for j in range(ncols)]

    # Clear denominators across A, b, c to run cleared-denominator Strong Duality checker
    row_den_lcm = 1
    for row, bv in zip(A_rows, b_vals):
        row_den_lcm = math.lcm(row_den_lcm, bv.denominator)
        for v in row:
            row_den_lcm = math.lcm(row_den_lcm, v.denominator)
    A_int = [[int(v * row_den_lcm) for v in row] for row in A_rows]
    b_int = [int(bv * row_den_lcm) for bv in b_vals]
    c_int = [int(cv) for cv in c_obj]

    lp_res = solve_lp_exact_q(A_int, b_int, c_int)
    if lp_res.status != "OPTIMAL" or lp_res.x_q is None or lp_res.Dp is None or lp_res.x_int is None:
        raise RuntimeError(f"RaML polynomial LP failed with status {lp_res.status}")
    assert lp_res.Dd is not None and lp_res.y_int is not None

    dual_ok = check_dual_opt_int(
        A_int, b_int, c_int, lp_res.Dp, lp_res.x_int, lp_res.Dd, lp_res.y_int
    )
    coeffs = tuple(lp_res.x_q)
    return RaMLPolyBound(
        degree=degree,
        coeffs_q=coeffs,
        shifted_q=raml_linear_shift(coeffs),
        diff_q=raml_potential_diff(coeffs),
        lp_status=lp_res.status,
        dual_verified=dual_ok,
        Dp=lp_res.Dp,
        q_int=tuple(lp_res.x_int),
        Dd=lp_res.Dd,
        y_int=tuple(lp_res.y_int),
    )


def solve_raml_nested_loop_bound(
    loop_depth: int,
    inner_cost: Union[int, Fraction],
    *,
    base_cost: Union[int, Fraction] = 0,
    triangular: bool = True,
    n_ref: int = _DEFAULT_N_REF,
) -> RaMLPolyBound:
    """Synthesize certified exact RaML polynomial potential for depth 1..3 nested loops.

    - `triangular=True`: loops `0..n`, `0..i`, `0..j` have exact binomial cost `inner * C(n, d)`.
    - `triangular=False`: rectangular loops `(0..n)^d` have exact binomial step-difference:
        d=1: (n+1)^1 - n^1 = 1
        d=2: (n+1)^2 - n^2 = 1 + 2*C(n,1)
        d=3: (n+1)^3 - n^3 = 1 + 6*C(n,1) + 6*C(n,2)
    """
    if loop_depth < 1 or loop_depth > RAML_MAX_POLY_DEGREE:
        raise ValueError(f"loop_depth must be in [1, {RAML_MAX_POLY_DEGREE}], got {loop_depth}")
    ic = Fraction(inner_cost)
    if ic < 0:
        raise ValueError(f"inner_cost must be >= 0, got {inner_cost}")
    if triangular:
        step_costs = [Fraction(0)] * loop_depth
        step_costs[loop_depth - 1] = ic
    else:
        if loop_depth == 1:
            step_costs = [ic]
        elif loop_depth == 2:
            step_costs = [ic, ic * 2]
        else:
            step_costs = [ic, ic * 6, ic * 6]
    return solve_raml_polynomial_bound(
        step_costs,
        base_cost=base_cost,
        degree=loop_depth,
        n_ref=n_ref,
    )


@dataclass(frozen=True)
class NonMonotoneRamPotential:
    """Non-monotone `(q_alloc, q_free)` high-water mark RAM accounting monoid.

    Represents a computation requiring `q_alloc >= 0` peak upfront bytes and returning
    `q_free >= 0` freed/reclaimed bytes available for subsequent allocations.
    Conservation invariant: `net_bytes == q_alloc - q_free`.
    """

    q_alloc: Fraction
    q_free: Fraction

    def __post_init__(self) -> None:
        qa = Fraction(self.q_alloc)
        qf = Fraction(self.q_free)
        if qa < 0 or qf < 0:
            raise ValueError(
                f"NonMonotoneRamPotential requires q_alloc >= 0 and q_free >= 0, got ({qa}, {qf})"
            )
        object.__setattr__(self, "q_alloc", qa)
        object.__setattr__(self, "q_free", qf)

    @property
    def hwm_bytes(self) -> Fraction:
        return self.q_alloc

    @property
    def net_bytes(self) -> Fraction:
        return self.q_alloc - self.q_free

    @classmethod
    def zero(cls) -> NonMonotoneRamPotential:
        return cls(Fraction(0), Fraction(0))

    @classmethod
    def alloc(cls, amount: Union[int, Fraction]) -> NonMonotoneRamPotential:
        return cls(Fraction(amount), Fraction(0))

    @classmethod
    def free(cls, amount: Union[int, Fraction]) -> NonMonotoneRamPotential:
        return cls(Fraction(0), Fraction(amount))

    @classmethod
    def scoped_arena(cls, peak_amount: Union[int, Fraction]) -> NonMonotoneRamPotential:
        """Arena/region that allocates `peak_amount` bytes and releases all on scope exit."""
        amt = Fraction(peak_amount)
        return cls(amt, amt)

    def seq(self, other: NonMonotoneRamPotential) -> NonMonotoneRamPotential:
        """Exact sequential composition `(a1, f1) ; (a2, f2)` reusing freed credit `f1` for `a2`."""
        extra_peak = other.q_alloc - self.q_free
        if extra_peak > 0:
            new_alloc = self.q_alloc + extra_peak
            new_free = other.q_free
        else:
            new_alloc = self.q_alloc
            new_free = other.q_free + (self.q_free - other.q_alloc)
        return NonMonotoneRamPotential(new_alloc, new_free)

    def branch(self, other: NonMonotoneRamPotential) -> NonMonotoneRamPotential:
        """Sound join across `if/else` branches: covers max peak & worst-case net retention."""
        peak = max(self.q_alloc, other.q_alloc)
        worst_net = max(self.net_bytes, other.net_bytes)
        return NonMonotoneRamPotential(peak, peak - worst_net)

    def repeat(self, iters: int) -> NonMonotoneRamPotential:
        """Exact `iters`-fold sequential repetition of a non-monotone body `(a, f)`."""
        if iters < 0:
            raise ValueError(f"repeat requires iters >= 0, got {iters}")
        if iters == 0:
            return NonMonotoneRamPotential.zero()
        if self.q_free >= self.q_alloc:
            # Arena/region resets each iteration: O(1) peak HWM = q_alloc!
            return NonMonotoneRamPotential(
                self.q_alloc,
                self.q_free + (iters - 1) * (self.q_free - self.q_alloc),
            )
        # Net growth per iteration = q_alloc - q_free > 0
        return NonMonotoneRamPotential(
            self.q_alloc + (iters - 1) * (self.q_alloc - self.q_free),
            self.q_free,
        )


def analyze_non_monotone_ram(
    events: Sequence[Tuple[str, Union[int, Fraction]]],
) -> NonMonotoneRamPotential:
    """Fold a trace of `('alloc', k) | ('free', k) | ('arena_scope', k)` into exact `(q_alloc, q_free)`."""
    acc = NonMonotoneRamPotential.zero()
    for kind, amount in events:
        if kind == "alloc":
            eff = NonMonotoneRamPotential.alloc(amount)
        elif kind == "free":
            eff = NonMonotoneRamPotential.free(amount)
        elif kind == "arena_scope":
            eff = NonMonotoneRamPotential.scoped_arena(amount)
        else:
            raise ValueError(f"unknown non-monotone RAM event kind `{kind}`")
        acc = acc.seq(eff)
    return acc


def solve_non_monotone_ram_lp(
    events: Sequence[Tuple[str, Union[int, Fraction]]],
) -> Tuple[NonMonotoneRamPotential, LpResult, bool]:
    """Certify minimal `(q_alloc, q_free)` high-water mark via exact rational Simplex + Strong Duality.

    Variables: `[q_alloc, q_free] >= 0`.
    For every prefix `t` with cumulative live bytes `live_t`:
      - `q_alloc >= live_t`  (covers high-water mark at step `t`)
    And at trace end with final net bytes `net_end`:
      - `q_alloc - q_free >= net_end` and `-q_alloc + q_free >= -net_end` (exact conservation!)
    Minimizes `q_alloc + q_free` (unique minimum is exact `(hwm, hwm - net_end)`!).
    """
    live = Fraction(0)
    prefix_peaks: List[Fraction] = [Fraction(0)]
    for kind, amount in events:
        amt = Fraction(amount)
        if amt < 0:
            raise ValueError(f"event amount must be >= 0, got {amt}")
        if kind == "alloc":
            live += amt
            prefix_peaks.append(live)
        elif kind == "free":
            live -= amt
            prefix_peaks.append(live)
        elif kind == "arena_scope":
            prefix_peaks.append(live + amt)
            prefix_peaks.append(live)
        else:
            raise ValueError(f"unknown non-monotone RAM event kind `{kind}`")

    net_end = live
    # Build LP: min 2*q_alloc + q_free s.t. q_alloc >= peak_t, q_alloc - q_free == net_end
    A_frac: List[List[Fraction]] = []
    b_frac: List[Fraction] = []
    for pk in prefix_peaks:
        A_frac.append([Fraction(1), Fraction(0)])
        b_frac.append(pk)
    A_frac.append([Fraction(1), Fraction(-1)])
    b_frac.append(net_end)
    A_frac.append([Fraction(-1), Fraction(1)])
    b_frac.append(-net_end)

    den = 1
    for bv in b_frac:
        den = math.lcm(den, bv.denominator)
    A_int = [[int(v * den) for v in row] for row in A_frac]
    b_int = [int(bv * den) for bv in b_frac]
    c_int = [2, 1]

    lp_res = solve_lp_exact_q(A_int, b_int, c_int)
    if lp_res.status != "OPTIMAL" or lp_res.x_q is None or lp_res.Dp is None or lp_res.x_int is None:
        raise RuntimeError(f"non-monotone RAM LP failed with status {lp_res.status}")
    assert lp_res.Dd is not None and lp_res.y_int is not None
    dual_ok = check_dual_opt_int(
        A_int, b_int, c_int, lp_res.Dp, lp_res.x_int, lp_res.Dd, lp_res.y_int
    )
    pot = NonMonotoneRamPotential(lp_res.x_q[0], lp_res.x_q[1])
    return pot, lp_res, dual_ok


# ============================================================================
# 10. Public Entrypoint
# ============================================================================


def _name_phases(diag: Diagnostic) -> Diagnostic:
    """Say "phase `P`", not the name of the function that carries it."""

    def fix(text: str) -> str:
        return re.sub(
            rf"(?:function )?`{PHASE_FN_PREFIX}(\w+)`", r"phase `\1`", text
        )

    return replace(
        diag,
        message=fix(diag.message),
        related=tuple(replace(r, label=fix(r.label)) for r in diag.related),
    )


def verify_aara_bounds(
    prog: Program,
    tc: TypeCheckResult,
    qr: QttRegionReport,
    elided_let_ids: Optional[Set[int]] = None,
    static_memory_asked: bool = False,
) -> AaraCertificateReport:
    """Pass 4 entrypoint: verify static AARA `{1, n, H, B, C(n,k)}` stack/region bounds."""
    prog = with_phase_fns(prog, tc)
    verifier = _AaraVerifier(
        prog, tc, qr, elided_let_ids=elided_let_ids, static_memory_asked=static_memory_asked
    )
    try:
        return verifier.verify_all()
    except ZcError as exc:
        raise ZcError([_name_phases(d) for d in exc.diagnostics], exc.exit_code) from None


__all__ = [
    "ZC_AARA_MAX_DEG",
    "ZC_AARA_MAX_ROWS",
    "ZC_AARA_MAX_COLS",
    "RAML_MAX_POLY_DEGREE",
    "logaara_H",
    "logaara_B",
    "basis_names_for_degree",
    "eval_basis_at",
    "eval_phi_q",
    "raml_linear_shift",
    "raml_potential_diff",
    "raml_eval_binom_poly",
    "RaMLPolyBound",
    "solve_raml_polynomial_bound",
    "solve_raml_nested_loop_bound",
    "NonMonotoneRamPotential",
    "analyze_non_monotone_ram",
    "solve_non_monotone_ram_lp",
    "clear_denominators",
    "check_primal_int",
    "check_dual_opt_int",
    "check_farkas_int",
    "check_unbounded_ray_int",
    "check_c11_lp_i64_fit",
    "find_affine_collision_counterexample",
    "LpResult",
    "solve_lp_exact_q",
    "DecoupledRankingCertificate",
    "verify_decoupled_ranking_cert",
    "synthesize_decoupled_ranking_lp",
    "FnAaraCertificate",
    "AaraCertificateReport",
    "verify_aara_bounds",
]
