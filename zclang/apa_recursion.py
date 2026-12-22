"""Wave 6 Pillar 1 — Certified Algebraic Recursion Lifting (APA).

Pure stdlib-only exact algebraic analyzer and portable ISO C11 emitter.
STRICT ZERO-FLOAT AST INVARIANT:
  - 0 float literals
  - 0 `float(...)` calls
  - 0 `/` (`ast.Div`) operators
All compile-time algebra uses arbitrary-precision `int` and `fractions.Fraction`.

Classes implemented:
  1a. Unipotent / Nilpotent Matrix Collapse: `(I + N)^n = sum_{j<k} C(n,j) N^j` -> O(1)
      via 2-adic valuation separation + Hensel `odd_inv_2p64` (exact mod 2^64).
  1b. 2-adic & F_p Chebyshev Collapse (`x_{n+1} = x_n^2 - 2`):
      - Z / 2^64 Z: exact Hensel collapse (`n >= 63 => (x0 & 1) ? UINT64_MAX : 2`, O(1)).
      - F_p (BabyBear / KoalaBear / general odd prime `p`): `SL_2(F_p)` order reduction
        `e = 2^n mod (p - 1)` (QR) or `mod (p + 1)` (NQR), trace of `M^e` in O(log n + log p).
  1c. Constant Semiring Matrix Exponentiation `M^n` -> O(log n):
      - Standard `(+, *)` ring (Fibonacci, Tribonacci, affine, linear state loops,
        and mutual linear recursion).
      - Tropical `(min, +)` and `(max, +)` semirings (zero-annotation DP lifting with
        UBSan-safe saturating infinity guards).
  1d. Solvable Polynomial Loops (DAG-stratified Carleman / Koopman lifting) &
      Projective Riccati `PGL_2` lifting on strictly sound domains:
      - `F_p` (with `q != 0` guard),
      - 2-adic odd-denominator `Z / 2^64 Z` (with `(q & 1) != 0` guard),
      - Renormalized `f64` (projective L1-norm scaling at every multiply; 0 overflow/NaN).
      - Strictly rejects truncating integer `/` and chaotic self-nonlinear recurrences.
  1e. Rank-1 Two-Sided Linear Monoid `(L, R, S)`:
      `X_n = L_n * X_{n-1} * R_n + S_n`, associative composition
      `(L2, R2, S2) o (L1, R1, S1) = (L2*L1, R1*R2, L2*S1*R2 + S2)`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    CallExpr,
    CastExpr,
    Expr,
    ExprStmt,
    FieldExpr,
    FnDef,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    RawBlockExpr,
    ReturnStmt,
    Stmt,
    TernaryExpr,
    UnaryExpr,
    WhileStmt,
)
from zclang.typesys import (
    F64_TY,
    I64_TY,
    U64_TY,
    FnTypeInfo,
    PrimTy,
    SliceTy,
    Type,
    is_unit_or_void,
    is_unsigned_int_type,
)

MOD64: int = 1 << 64
MASK64: int = MOD64 - 1
MAX_COMPANION_ORDER: int = 8
MAX_CARLEMAN_DIM: int = 16


# ============================================================================
# Data Structures
# ============================================================================


@dataclass(frozen=True)
class ApaPlan:
    """Verified algebraic lifting plan + portable C11 body + certificate."""

    kind: str
    complexity: str
    cert: Dict[str, Any]
    c_body_lines: Tuple[str, ...]
    required_helpers: FrozenSet[str]


# ============================================================================
# Exact Arithmetic & Linear/Semiring Algebra (Pure `int` / `Fraction`)
# ============================================================================


def odd_inv_2p64(d: int) -> int:
    """Exact modular inverse `d^{-1} mod 2^64` for odd `d` via 5 Hensel steps."""
    d_mod = d & MASK64
    if (d_mod & 1) == 0:
        raise ValueError("odd_inv_2p64 requires an odd integer")
    x = d_mod
    for _ in range(5):
        x = (x * ((2 - d_mod * x) & MASK64)) & MASK64
    return x


def _ctz_pos(v: int) -> int:
    """Exact 2-adic valuation v_2(v) for positive integer `v`."""
    e = 0
    while (v & 1) == 0:
        v >>= 1
        e += 1
    return e


def binom_mod_2p64(n: int, j: int) -> int:
    """Exact `C(n, j) mod 2^64` via 2-adic valuation separation + `odd_inv_2p64`."""
    if j < 0:
        return 0
    if j == 0:
        return 1
    if n < 0 or n < j:
        return 0
    num_odd = 1
    e2_num = 0
    for i in range(j):
        t = n - i
        if t == 0:
            return 0
        tz = _ctz_pos(t)
        e2_num += tz
        num_odd = (num_odd * ((t >> tz) & MASK64)) & MASK64
    den_odd = 1
    e2_den = 0
    for i in range(1, j + 1):
        tz = _ctz_pos(i)
        e2_den += tz
        den_odd = (den_odd * ((i >> tz) & MASK64)) & MASK64
    shift = e2_num - e2_den
    if shift >= 64:
        return 0
    res = (num_odd * odd_inv_2p64(den_odd)) & MASK64
    return (res << shift) & MASK64


def mat_identity(d: int) -> List[List[int]]:
    return [[1 if i == j else 0 for j in range(d)] for i in range(d)]


def mat_mul_int(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]]) -> List[List[int]]:
    n = len(a)
    m = len(b[0]) if b else 0
    k_len = len(b)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        ai = a[i]
        oi = out[i]
        for k in range(k_len):
            aik = ai[k]
            if aik == 0:
                continue
            bk = b[k]
            for j in range(m):
                oi[j] += aik * bk[j]
    return out


def mat_vec_int(a: Sequence[Sequence[int]], v: Sequence[int]) -> List[int]:
    return [sum(a[i][j] * v[j] for j in range(len(v))) for i in range(len(a))]


def mat_mul_mod(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]], mod: int) -> List[List[int]]:
    n = len(a)
    m = len(b[0]) if b else 0
    k_len = len(b)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        for k in range(k_len):
            aik = a[i][k] % mod
            if aik == 0:
                continue
            for j in range(m):
                out[i][j] = (out[i][j] + aik * (b[k][j] % mod)) % mod
    return out


def mat_pow_mod(mat: Sequence[Sequence[int]], exp: int, mod: int) -> List[List[int]]:
    d = len(mat)
    res = mat_identity(d)
    base = [[x % mod for x in row] for row in mat]
    e = exp
    while e > 0:
        if (e & 1) == 1:
            res = mat_mul_mod(res, base, mod)
        e >>= 1
        if e > 0:
            base = mat_mul_mod(base, base, mod)
    return res


def mat_vec_mod(mat: Sequence[Sequence[int]], vec: Sequence[int], mod: int) -> List[int]:
    return [sum((mat[i][j] % mod) * (vec[j] % mod) for j in range(len(vec))) % mod for i in range(len(mat))]


def nilpotent_index(mat: Sequence[Sequence[int]]) -> int:
    """Return smallest `k >= 1` such that `(M - I)^k == 0`, or `0` if not nilpotent."""
    d = len(mat)
    if d == 0:
        return 0
    n_mat = [[mat[i][j] - (1 if i == j else 0) for j in range(d)] for i in range(d)]
    cur = [row[:] for row in n_mat]
    for k in range(1, d + 1):
        if all(x == 0 for row in cur for x in row):
            return k
        cur = mat_mul_int(cur, n_mat)
    return 0


def unipotent_binomial_coeffs(
    mat: Sequence[Sequence[int]],
    v0: Sequence[int],
    out_row: int = 0,
) -> Optional[Tuple[int, List[int]]]:
    """If `M = I + N` with `N^k = 0`, return `(k, [a_0, ..., a_{k-1}])` where
    `(M^n * v0)[out_row] = sum_{j=0}^{k-1} C(n, j) * a_j`.
    """
    k = nilpotent_index(mat)
    if k == 0:
        return None
    d = len(mat)
    n_mat = [[mat[i][j] - (1 if i == j else 0) for j in range(d)] for i in range(d)]
    cur_v = list(v0)
    coeffs: List[int] = []
    for _ in range(k):
        coeffs.append(cur_v[out_row])
        cur_v = mat_vec_int(n_mat, cur_v)
    return (k, coeffs)


def eval_unipotent_mod_2p64(coeffs: Sequence[int], n: int) -> int:
    """Evaluate `sum_j (a_j mod 2^64) * binom_mod_2p64(n, j) mod 2^64`."""
    acc = 0
    for j, aj in enumerate(coeffs):
        if aj == 0:
            continue
        acc = (acc + (aj & MASK64) * binom_mod_2p64(n, j)) & MASK64
    return acc


# ---------------------------------------------------------------------------
# Class 1b Exact Evaluators (2-adic & F_p Chebyshev)
# ---------------------------------------------------------------------------


def chebyshev_2adic_eval(x0: int, n: int) -> int:
    """Exact 2-adic Chebyshev `x_{k+1} = x_k^2 - 2 (mod 2^64)` in O(1) for `n >= 63`."""
    x = x0 & MASK64
    if n <= 0:
        return x
    if n >= 63:
        return MASK64 if (x & 1) == 1 else 2
    for _ in range(n):
        x = (x * x - 2) & MASK64
    return x


def chebyshev_fp_eval(x0: int, n: int, p: int) -> int:
    """Exact `F_p` Chebyshev `x_{k+1} = (x_k^2 - 2) mod p` in O(log n + log p) via `SL_2(F_p)`."""
    if p < 2:
        raise ValueError("modulus p must be >= 2")
    if n <= 0:
        return x0
    x = x0 % p
    if p == 2:
        return x
    if x == 2:
        return 2
    if x == p - 2:
        return 2
    disc = (x * x - 4) % p
    if disc == 0:
        return 2
    leg = pow(disc, (p - 1) >> 1, p)
    order = (p - 1) if leg == 1 else (p + 1)
    exp = pow(2, n, order)
    m = [[x, p - 1], [1, 0]]
    me = mat_pow_mod(m, exp, p)
    return (me[0][0] + me[1][1]) % p


# ---------------------------------------------------------------------------
# Class 1c Exact Tropical Matrix Algebra (`None` represents ±INF)
# ---------------------------------------------------------------------------


def _trop_add(a: Optional[int], b: Optional[int], mode: str) -> Optional[int]:
    if a is None:
        return b
    if b is None:
        return a
    return a if ((a <= b) if mode == "min" else (a >= b)) else b


def _trop_mul(a: Optional[int], b: Optional[int]) -> Optional[int]:
    if a is None or b is None:
        return None
    return a + b


def mat_mul_trop(
    a: Sequence[Sequence[Optional[int]]],
    b: Sequence[Sequence[Optional[int]]],
    mode: str = "min",
) -> List[List[Optional[int]]]:
    n = len(a)
    m = len(b[0]) if b else 0
    k_len = len(b)
    out: List[List[Optional[int]]] = [[None] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            acc: Optional[int] = None
            for k in range(k_len):
                prod = _trop_mul(a[i][k], b[k][j])
                acc = _trop_add(acc, prod, mode)
            out[i][j] = acc
    return out


def mat_pow_trop(
    mat: Sequence[Sequence[Optional[int]]],
    exp: int,
    mode: str = "min",
) -> List[List[Optional[int]]]:
    d = len(mat)
    res: List[List[Optional[int]]] = [[0 if i == j else None for j in range(d)] for i in range(d)]
    base: List[List[Optional[int]]] = [list(row) for row in mat]
    e = exp
    while e > 0:
        if (e & 1) == 1:
            res = mat_mul_trop(res, base, mode)
        e >>= 1
        if e > 0:
            base = mat_mul_trop(base, base, mode)
    return res


def mat_vec_trop(
    mat: Sequence[Sequence[Optional[int]]],
    vec: Sequence[Optional[int]],
    mode: str = "min",
) -> List[Optional[int]]:
    out: List[Optional[int]] = []
    for row in mat:
        acc: Optional[int] = None
        for mij, vj in zip(row, vec):
            acc = _trop_add(acc, _trop_mul(mij, vj), mode)
        out.append(acc)
    return out


# ---------------------------------------------------------------------------
# Class 1d Exact Carleman Lifting & Projective Riccati `PGL_2`
# ---------------------------------------------------------------------------

Monomial = Tuple[Tuple[str, int], ...]
Poly = Dict[Monomial, int]


def poly_const(c: int) -> Poly:
    return {(): c} if c != 0 else {}


def poly_var(name: str) -> Poly:
    return {((name, 1),): 1}


def _clean_poly(p: Poly) -> Poly:
    return {m: c for m, c in p.items() if c != 0}


def poly_add(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + c
    return _clean_poly(out)


def poly_sub(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) - c
    return _clean_poly(out)


def poly_scale(a: Poly, k: int) -> Poly:
    if k == 0:
        return {}
    return {m: c * k for m, c in a.items()}


def _mul_monomials(m1: Monomial, m2: Monomial) -> Monomial:
    d: Dict[str, int] = dict(m1)
    for v, e in m2:
        d[v] = d.get(v, 0) + e
    return tuple(sorted((v, e) for v, e in d.items() if e > 0))


def poly_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = _mul_monomials(m1, m2)
            out[m] = out.get(m, 0) + c1 * c2
    return _clean_poly(out)


def poly_pow(p: Poly, exp: int) -> Poly:
    if exp == 0:
        return poly_const(1)
    res = poly_const(1)
    base = p
    e = exp
    while e > 0:
        if (e & 1) == 1:
            res = poly_mul(res, base)
        e >>= 1
        if e > 0:
            base = poly_mul(base, base)
    return res


def poly_subst(p: Poly, env: Dict[str, Poly]) -> Poly:
    out: Poly = {}
    for m, coeff in p.items():
        term = poly_const(coeff)
        for v, exp in m:
            term = poly_mul(term, poly_pow(env.get(v, poly_var(v)), exp))
        out = poly_add(out, term)
    return out


def _tarjan_scc(nodes: Sequence[str], adj: Dict[str, Set[str]]) -> List[Set[str]]:
    index = 0
    stack: List[str] = []
    on_stack: Set[str] = set()
    indices: Dict[str, int] = {}
    lowlink: Dict[str, int] = {}
    sccs: List[Set[str]] = []

    def strongconnect(v: str) -> None:
        nonlocal index
        indices[v] = index
        lowlink[v] = index
        index += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj.get(v, ()):
            if w not in indices:
                strongconnect(w)
                if lowlink[w] < lowlink[v]:
                    lowlink[v] = lowlink[w]
            elif w in on_stack:
                if indices[w] < lowlink[v]:
                    lowlink[v] = indices[w]
        if lowlink[v] == indices[v]:
            comp: Set[str] = set()
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.add(w)
                if w == v:
                    break
            sccs.append(comp)

    for n in nodes:
        if n not in indices:
            strongconnect(n)
    return sccs


@dataclass(frozen=True)
class CarlemanLifting:
    basis: Tuple[Monomial, ...]
    matrix: Tuple[Tuple[int, ...], ...]
    nilp_index: int
    is_strictly_nonlinear: bool


def lift_carleman_system(
    var_order: Sequence[str],
    updates: Dict[str, Poly],
    max_dim: int = MAX_CARLEMAN_DIM,
) -> Optional[CarlemanLifting]:
    """Exact DAG-stratified Carleman/Koopman lifting for polynomial recurrences.

    Returns `None` (honest rejection) if any variable has a nonlinear dependence
    within its own SCC (e.g. chaotic `x' = x^2 + c`) or if closure exceeds `max_dim`.
    """
    var_set = set(var_order)
    adj: Dict[str, Set[str]] = {v: set() for v in var_order}
    nonlinear_deps: Dict[str, Set[str]] = {v: set() for v in var_order}
    has_any_nonlinear = False

    for v in var_order:
        rhs = updates.get(v, poly_var(v))
        for mon, coeff in rhs.items():
            if coeff == 0:
                continue
            deg = sum(e for _, e in mon)
            for u, _ in mon:
                if u not in var_set:
                    return None
                adj[v].add(u)
                if deg >= 2:
                    nonlinear_deps[v].add(u)
                    has_any_nonlinear = True

    sccs = _tarjan_scc(var_order, adj)
    scc_id: Dict[str, int] = {}
    for idx, comp in enumerate(sccs):
        for v in comp:
            scc_id[v] = idx

    # Soundness check: NO nonlinear dependence inside the same SCC!
    for v in var_order:
        for u in nonlinear_deps[v]:
            if scc_id[u] == scc_id[v]:
                return None

    # Exact BFS monomial basis closure
    basis_list: List[Monomial] = [((v, 1),) for v in var_order] + [()]
    basis_set: Set[Monomial] = set(basis_list)
    cursor = 0
    rhs_by_mon: Dict[Monomial, Poly] = {}
    while cursor < len(basis_list):
        if len(basis_list) > max_dim:
            return None
        mon = basis_list[cursor]
        cursor += 1
        step_poly = poly_const(1)
        for v, exp in mon:
            step_poly = poly_mul(step_poly, poly_pow(updates[v], exp))
        rhs_by_mon[mon] = step_poly
        for new_m in sorted(step_poly.keys()):
            if new_m not in basis_set:
                basis_set.add(new_m)
                basis_list.append(new_m)
                if len(basis_list) > max_dim:
                    return None

    dim = len(basis_list)
    mon_idx = {m: i for i, m in enumerate(basis_list)}
    mat: List[List[int]] = [[0] * dim for _ in range(dim)]
    for i, mon in enumerate(basis_list):
        for target_m, coeff in rhs_by_mon[mon].items():
            mat[i][mon_idx[target_m]] = coeff

    nilp = nilpotent_index(mat)
    return CarlemanLifting(
        basis=tuple(basis_list),
        matrix=tuple(tuple(row) for row in mat),
        nilp_index=nilp,
        is_strictly_nonlinear=has_any_nonlinear,
    )


def riccati_pgl2_fp(
    x0: int,
    a: int,
    b: int,
    c: int,
    d: int,
    n: int,
    p: int,
) -> Optional[int]:
    """Exact projective `PGL_2(F_p)` Riccati `x_{k+1} = (a*x_k + b)/(c*x_k + d) mod p`."""
    if p < 2:
        return None
    if n <= 0:
        return x0 % p
    m = [[a % p, b % p], [c % p, d % p]]
    mn = mat_pow_mod(m, n, p)
    x = x0 % p
    pn = (mn[0][0] * x + mn[0][1]) % p
    qn = (mn[1][0] * x + mn[1][1]) % p
    if qn == 0:
        return None
    return (pn * pow(qn, p - 2, p)) % p


def riccati_pgl2_2adic(
    x0: int,
    a: int,
    b: int,
    c: int,
    d: int,
    n: int,
) -> Optional[int]:
    """Exact projective `PGL_2(Z/2^64Z)` Riccati with odd-denominator guard."""
    if n <= 0:
        return x0 & MASK64
    m = [[a & MASK64, b & MASK64], [c & MASK64, d & MASK64]]
    mn = mat_pow_mod(m, n, MOD64)
    x = x0 & MASK64
    pn = (mn[0][0] * x + mn[0][1]) & MASK64
    qn = (mn[1][0] * x + mn[1][1]) & MASK64
    if (qn & 1) == 0:
        return None
    return (pn * odd_inv_2p64(qn)) & MASK64


def riccati_pgl2_exact_rational(
    x0: Fraction,
    a: Fraction,
    b: Fraction,
    c: Fraction,
    d: Fraction,
    n: int,
) -> Optional[Fraction]:
    """Exact rational `PGL_2(Q)` Riccati (zero floats, zero `/` operator)."""
    if n <= 0:
        return x0
    r00, r01, r10, r11 = Fraction(1), Fraction(0), Fraction(0), Fraction(1)
    m00, m01, m10, m11 = a, b, c, d
    e = n
    while e > 0:
        if (e & 1) == 1:
            nr00 = r00 * m00 + r01 * m10
            nr01 = r00 * m01 + r01 * m11
            nr10 = r10 * m00 + r11 * m10
            nr11 = r10 * m01 + r11 * m11
            r00, r01, r10, r11 = nr00, nr01, nr10, nr11
        e >>= 1
        if e > 0:
            nm00 = m00 * m00 + m01 * m10
            nm01 = m00 * m01 + m01 * m11
            nm10 = m10 * m00 + m11 * m10
            nm11 = m10 * m01 + m11 * m11
            m00, m01, m10, m11 = nm00, nm01, nm10, nm11
    pn = r00 * x0 + r01
    qn = r10 * x0 + r11
    if qn == 0:
        return None
    return Fraction(pn.numerator * qn.denominator, pn.denominator * qn.numerator)


# ---------------------------------------------------------------------------
# Class 1e Exact Rank-1 Two-Sided Linear Monoid `(L, R, S)`
# ---------------------------------------------------------------------------


def twosided_compose_scalar(
    elem2: Tuple[int, int, int],
    elem1: Tuple[int, int, int],
    mod: int = MOD64,
) -> Tuple[int, int, int]:
    """`(L2, R2, S2) o (L1, R1, S1) = (L2*L1, R1*R2, L2*S1*R2 + S2) (mod m)`."""
    l2, r2, s2 = elem2
    l1, r1, s1 = elem1
    return (
        (l2 * l1) % mod,
        (r1 * r2) % mod,
        (l2 * s1 * r2 + s2) % mod,
    )


def twosided_pow_scalar(
    elem: Tuple[int, int, int],
    n: int,
    mod: int = MOD64,
) -> Tuple[int, int, int]:
    res = (1 % mod, 1 % mod, 0)
    base = (elem[0] % mod, elem[1] % mod, elem[2] % mod)
    e = n
    while e > 0:
        if (e & 1) == 1:
            res = twosided_compose_scalar(base, res, mod)
        e >>= 1
        if e > 0:
            base = twosided_compose_scalar(base, base, mod)
    return res


def twosided_apply_scalar(
    elem: Tuple[int, int, int],
    x0: int,
    mod: int = MOD64,
) -> int:
    l_val, r_val, s_val = elem
    return (l_val * (x0 % mod) * r_val + s_val) % mod


def twosided_compose_mat(
    elem2: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    elem1: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    mod: int = MOD64,
) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """Non-commutative matrix `(L2, R2, S2) o (L1, R1, S1) = (L2*L1, R1*R2, L2*S1*R2 + S2)`."""
    l2, r2, s2 = elem2
    l1, r1, s1 = elem1
    d = len(l2)
    nl = mat_mul_mod(l2, l1, mod)
    nr = mat_mul_mod(r1, r2, mod)
    lsr = mat_mul_mod(mat_mul_mod(l2, s1, mod), r2, mod)
    ns = [[(lsr[i][j] + s2[i][j]) % mod for j in range(d)] for i in range(d)]
    return (nl, nr, ns)


def twosided_pow_mat(
    elem: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    n: int,
    mod: int = MOD64,
) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    d = len(elem[0])
    zero = [[0] * d for _ in range(d)]
    res = (mat_identity(d), mat_identity(d), zero)
    base = elem
    e = n
    while e > 0:
        if (e & 1) == 1:
            res = twosided_compose_mat(base, res, mod)
        e >>= 1
        if e > 0:
            base = twosided_compose_mat(base, base, mod)
    return res


def twosided_apply_mat(
    elem: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    x0: List[List[int]],
    mod: int = MOD64,
) -> List[List[int]]:
    l_mat, r_mat, s_mat = elem
    d = len(l_mat)
    lxr = mat_mul_mod(mat_mul_mod(l_mat, x0, mod), r_mat, mod)
    return [[(lxr[i][j] + s_mat[i][j]) % mod for j in range(d)] for i in range(d)]


# ============================================================================
# Portable ISO C11 Helper Library (Zero __int128, Zero 0b, Zero malloc)
# ============================================================================


def emit_apa_c11_helpers(required: FrozenSet[str]) -> List[str]:
    """Emit only the static inline C11 helpers actually required by APA-lifted functions."""
    lines: List[str] = []
    if not required:
        return lines

    lines.append("/* === [ZC Wave 6 APA] Certified Algebraic Recursion Lifting Helpers === */")

    need_odd_inv = (
        "binom_2p64" in required
        or "odd_inv_2p64" in required
        or "riccati_2adic" in required
    )
    need_mul_mod = (
        "mul_mod_u64" in required
        or "cheb_fp" in required
        or "riccati_fp" in required
        or "mat_pow_mod" in required
    )

    if need_odd_inv:
        lines.extend(
            [
                "ZC_MAYBE_UNUSED static inline uint64_t zc_apa_odd_inv_2p64(uint64_t zc_apa_d) {",
                "    uint64_t zc_apa_x = zc_apa_d;",
                "    zc_apa_x *= UINT64_C(2) - zc_apa_d * zc_apa_x;",
                "    zc_apa_x *= UINT64_C(2) - zc_apa_d * zc_apa_x;",
                "    zc_apa_x *= UINT64_C(2) - zc_apa_d * zc_apa_x;",
                "    zc_apa_x *= UINT64_C(2) - zc_apa_d * zc_apa_x;",
                "    zc_apa_x *= UINT64_C(2) - zc_apa_d * zc_apa_x;",
                "    return zc_apa_x;",
                "}",
            ]
        )

    if "binom_2p64" in required:
        lines.extend(
            [
                "ZC_MAYBE_UNUSED static inline uint32_t zc_apa_ctz64(uint64_t zc_apa_v) {",
                "    uint32_t zc_apa_c = 0u;",
                "    if ((zc_apa_v & UINT64_C(0xFFFFFFFF)) == UINT64_C(0)) { zc_apa_c += 32u; zc_apa_v >>= 32; }",
                "    if ((zc_apa_v & UINT64_C(0xFFFF)) == UINT64_C(0)) { zc_apa_c += 16u; zc_apa_v >>= 16; }",
                "    if ((zc_apa_v & UINT64_C(0xFF)) == UINT64_C(0)) { zc_apa_c += 8u; zc_apa_v >>= 8; }",
                "    if ((zc_apa_v & UINT64_C(0xF)) == UINT64_C(0)) { zc_apa_c += 4u; zc_apa_v >>= 4; }",
                "    if ((zc_apa_v & UINT64_C(0x3)) == UINT64_C(0)) { zc_apa_c += 2u; zc_apa_v >>= 2; }",
                "    if ((zc_apa_v & UINT64_C(0x1)) == UINT64_C(0)) { zc_apa_c += 1u; }",
                "    return zc_apa_c;",
                "}",
                "ZC_MAYBE_UNUSED static inline uint64_t zc_apa_binom_mod_2p64(uint64_t zc_apa_n, uint32_t zc_apa_j) {",
                "    if (zc_apa_j == 0u) { return UINT64_C(1); }",
                "    if (zc_apa_n < (uint64_t)zc_apa_j) { return UINT64_C(0); }",
                "    uint64_t zc_apa_num_odd = UINT64_C(1);",
                "    uint64_t zc_apa_den_odd = UINT64_C(1);",
                "    uint32_t zc_apa_e2_num = 0u;",
                "    uint32_t zc_apa_e2_den = 0u;",
                "    for (uint32_t zc_apa_i = 0u; zc_apa_i < zc_apa_j; ++zc_apa_i) {",
                "        uint64_t zc_apa_t = zc_apa_n - (uint64_t)zc_apa_i;",
                "        if (zc_apa_t == UINT64_C(0)) { return UINT64_C(0); }",
                "        uint32_t zc_apa_tz = zc_apa_ctz64(zc_apa_t);",
                "        zc_apa_e2_num += zc_apa_tz;",
                "        zc_apa_num_odd *= (zc_apa_t >> zc_apa_tz);",
                "        uint64_t zc_apa_d = (uint64_t)(zc_apa_i + 1u);",
                "        uint32_t zc_apa_dz = zc_apa_ctz64(zc_apa_d);",
                "        zc_apa_e2_den += zc_apa_dz;",
                "        zc_apa_den_odd *= (zc_apa_d >> zc_apa_dz);",
                "    }",
                "    uint32_t zc_apa_sh = zc_apa_e2_num - zc_apa_e2_den;",
                "    if (zc_apa_sh >= 64u) { return UINT64_C(0); }",
                "    return (zc_apa_num_odd * zc_apa_odd_inv_2p64(zc_apa_den_odd)) << zc_apa_sh;",
                "}",
            ]
        )

    if need_mul_mod:
        lines.extend(
            [
                "ZC_MAYBE_UNUSED static inline uint64_t zc_apa_add_mod_u64(uint64_t zc_apa_a, uint64_t zc_apa_b, uint64_t zc_apa_mod) {",
                "    zc_apa_a %= zc_apa_mod;",
                "    zc_apa_b %= zc_apa_mod;",
                "    return (zc_apa_a >= zc_apa_mod - zc_apa_b) ? (zc_apa_a - (zc_apa_mod - zc_apa_b)) : (zc_apa_a + zc_apa_b);",
                "}",
                "ZC_MAYBE_UNUSED static inline uint64_t zc_apa_mul_mod_u64(uint64_t zc_apa_a, uint64_t zc_apa_b, uint64_t zc_apa_mod) {",
                "    zc_apa_a %= zc_apa_mod;",
                "    zc_apa_b %= zc_apa_mod;",
                "    if (zc_apa_mod <= UINT64_C(4294967295)) {",
                "        return (zc_apa_a * zc_apa_b) % zc_apa_mod;",
                "    }",
                "    uint64_t zc_apa_res = UINT64_C(0);",
                "    while (zc_apa_b > UINT64_C(0)) {",
                "        if ((zc_apa_b & UINT64_C(1)) != UINT64_C(0)) {",
                "            zc_apa_res = (zc_apa_res >= zc_apa_mod - zc_apa_a) ? (zc_apa_res - (zc_apa_mod - zc_apa_a)) : (zc_apa_res + zc_apa_a);",
                "        }",
                "        zc_apa_b >>= 1;",
                "        if (zc_apa_b > UINT64_C(0)) {",
                "            zc_apa_a = (zc_apa_a >= zc_apa_mod - zc_apa_a) ? (zc_apa_a - (zc_apa_mod - zc_apa_a)) : (zc_apa_a + zc_apa_a);",
                "        }",
                "    }",
                "    return zc_apa_res;",
                "}",
                "ZC_MAYBE_UNUSED static inline uint64_t zc_apa_pow_mod_u64(uint64_t zc_apa_base, uint64_t zc_apa_exp, uint64_t zc_apa_mod) {",
                "    if (zc_apa_mod <= UINT64_C(1)) { return UINT64_C(0); }",
                "    uint64_t zc_apa_res = UINT64_C(1);",
                "    uint64_t zc_apa_b = zc_apa_base % zc_apa_mod;",
                "    while (zc_apa_exp > UINT64_C(0)) {",
                "        if ((zc_apa_exp & UINT64_C(1)) != UINT64_C(0)) {",
                "            zc_apa_res = zc_apa_mul_mod_u64(zc_apa_res, zc_apa_b, zc_apa_mod);",
                "        }",
                "        zc_apa_exp >>= 1;",
                "        if (zc_apa_exp > UINT64_C(0)) {",
                "            zc_apa_b = zc_apa_mul_mod_u64(zc_apa_b, zc_apa_b, zc_apa_mod);",
                "        }",
                "    }",
                "    return zc_apa_res;",
                "}",
            ]
        )

    if "cheb_fp" in required or "riccati_fp" in required:
        lines.extend(
            [
                "ZC_MAYBE_UNUSED static inline int zc_apa_is_prime_u64(uint64_t zc_apa_n) {",
                "    if (zc_apa_n < UINT64_C(2)) { return 0; }",
                "    static const uint64_t zc_apa_small[12] = { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };",
                "    for (int zc_apa_i = 0; zc_apa_i < 12; ++zc_apa_i) {",
                "        if (zc_apa_n == zc_apa_small[zc_apa_i]) { return 1; }",
                "        if ((zc_apa_n % zc_apa_small[zc_apa_i]) == UINT64_C(0)) { return 0; }",
                "    }",
                "    uint64_t zc_apa_d = zc_apa_n - UINT64_C(1);",
                "    unsigned zc_apa_s = 0u;",
                "    while ((zc_apa_d & UINT64_C(1)) == UINT64_C(0)) { zc_apa_d >>= 1; zc_apa_s++; }",
                "    static const uint64_t zc_apa_bases[7] = { 2u, 325u, 9375u, 28178u, 450775u, 9780504u, 1795265022u };",
                "    for (int zc_apa_i = 0; zc_apa_i < 7; ++zc_apa_i) {",
                "        uint64_t zc_apa_a = zc_apa_bases[zc_apa_i] % zc_apa_n;",
                "        if (zc_apa_a == UINT64_C(0)) { continue; }",
                "        uint64_t zc_apa_x = zc_apa_pow_mod_u64(zc_apa_a, zc_apa_d, zc_apa_n);",
                "        if (zc_apa_x == UINT64_C(1) || zc_apa_x == zc_apa_n - UINT64_C(1)) { continue; }",
                "        int zc_apa_comp = 1;",
                "        for (unsigned zc_apa_r = 1u; zc_apa_r < zc_apa_s; ++zc_apa_r) {",
                "            zc_apa_x = zc_apa_mul_mod_u64(zc_apa_x, zc_apa_x, zc_apa_n);",
                "            if (zc_apa_x == zc_apa_n - UINT64_C(1)) { zc_apa_comp = 0; break; }",
                "        }",
                "        if (zc_apa_comp) { return 0; }",
                "    }",
                "    return 1;",
                "}",
                "ZC_MAYBE_UNUSED static inline void zc_apa_mat2_mul_mod(",
                "    const uint64_t zc_apa_a[4], const uint64_t zc_apa_b[4], uint64_t zc_apa_out[4], uint64_t zc_apa_mod) {",
                "    uint64_t zc_apa_t0 = zc_apa_add_mod_u64(zc_apa_mul_mod_u64(zc_apa_a[0], zc_apa_b[0], zc_apa_mod), zc_apa_mul_mod_u64(zc_apa_a[1], zc_apa_b[2], zc_apa_mod), zc_apa_mod);",
                "    uint64_t zc_apa_t1 = zc_apa_add_mod_u64(zc_apa_mul_mod_u64(zc_apa_a[0], zc_apa_b[1], zc_apa_mod), zc_apa_mul_mod_u64(zc_apa_a[1], zc_apa_b[3], zc_apa_mod), zc_apa_mod);",
                "    uint64_t zc_apa_t2 = zc_apa_add_mod_u64(zc_apa_mul_mod_u64(zc_apa_a[2], zc_apa_b[0], zc_apa_mod), zc_apa_mul_mod_u64(zc_apa_a[3], zc_apa_b[2], zc_apa_mod), zc_apa_mod);",
                "    uint64_t zc_apa_t3 = zc_apa_add_mod_u64(zc_apa_mul_mod_u64(zc_apa_a[2], zc_apa_b[1], zc_apa_mod), zc_apa_mul_mod_u64(zc_apa_a[3], zc_apa_b[3], zc_apa_mod), zc_apa_mod);",
                "    zc_apa_out[0] = zc_apa_t0; zc_apa_out[1] = zc_apa_t1; zc_apa_out[2] = zc_apa_t2; zc_apa_out[3] = zc_apa_t3;",
                "}",
                "ZC_MAYBE_UNUSED static inline void zc_apa_mat2_pow_mod(",
                "    const uint64_t zc_apa_m[4], uint64_t zc_apa_exp, uint64_t zc_apa_out[4], uint64_t zc_apa_mod) {",
                "    uint64_t zc_apa_res[4] = { UINT64_C(1), UINT64_C(0), UINT64_C(0), UINT64_C(1) };",
                "    uint64_t zc_apa_base[4] = { zc_apa_m[0] % zc_apa_mod, zc_apa_m[1] % zc_apa_mod, zc_apa_m[2] % zc_apa_mod, zc_apa_m[3] % zc_apa_mod };",
                "    while (zc_apa_exp > UINT64_C(0)) {",
                "        if ((zc_apa_exp & UINT64_C(1)) != UINT64_C(0)) {",
                "            zc_apa_mat2_mul_mod(zc_apa_res, zc_apa_base, zc_apa_res, zc_apa_mod);",
                "        }",
                "        zc_apa_exp >>= 1;",
                "        if (zc_apa_exp > UINT64_C(0)) {",
                "            zc_apa_mat2_mul_mod(zc_apa_base, zc_apa_base, zc_apa_base, zc_apa_mod);",
                "        }",
                "    }",
                "    zc_apa_out[0] = zc_apa_res[0]; zc_apa_out[1] = zc_apa_res[1]; zc_apa_out[2] = zc_apa_res[2]; zc_apa_out[3] = zc_apa_res[3];",
                "}",
            ]
        )

    if "cheb_fp" in required:
        lines.extend(
            [
                "ZC_MAYBE_UNUSED static inline uint64_t zc_apa_cheb_fp(uint64_t zc_apa_x0, uint64_t zc_apa_n, uint64_t zc_apa_p) {",
                "    if (zc_apa_n == UINT64_C(0)) { return zc_apa_x0; }",
                "    if (zc_apa_p == UINT64_C(0)) { return UINT64_C(0); }",
                "    if (zc_apa_p <= UINT64_C(2) || !zc_apa_is_prime_u64(zc_apa_p)) {",
                "        uint64_t zc_apa_cur = zc_apa_x0;",
                "        uint64_t zc_apa_two = UINT64_C(2) % zc_apa_p;",
                "        for (uint64_t zc_apa_i = UINT64_C(0); zc_apa_i < zc_apa_n; ++zc_apa_i) {",
                "            uint64_t zc_apa_sq = zc_apa_mul_mod_u64(zc_apa_cur, zc_apa_cur, zc_apa_p);",
                "            zc_apa_cur = (zc_apa_sq >= zc_apa_two) ? (zc_apa_sq - zc_apa_two) : (zc_apa_p - (zc_apa_two - zc_apa_sq));",
                "        }",
                "        return zc_apa_cur;",
                "    }",
                "    uint64_t zc_apa_x = zc_apa_x0 % zc_apa_p;",
                "    if (zc_apa_x == UINT64_C(2) || zc_apa_x == zc_apa_p - UINT64_C(2)) { return UINT64_C(2) % zc_apa_p; }",
                "    uint64_t zc_apa_x2 = zc_apa_mul_mod_u64(zc_apa_x, zc_apa_x, zc_apa_p);",
                "    uint64_t zc_apa_four = UINT64_C(4) % zc_apa_p;",
                "    uint64_t zc_apa_disc = (zc_apa_x2 >= zc_apa_four) ? (zc_apa_x2 - zc_apa_four) : (zc_apa_p - (zc_apa_four - zc_apa_x2));",
                "    if (zc_apa_disc == UINT64_C(0)) { return UINT64_C(2) % zc_apa_p; }",
                "    uint64_t zc_apa_leg = zc_apa_pow_mod_u64(zc_apa_disc, (zc_apa_p - UINT64_C(1)) >> 1, zc_apa_p);",
                "    uint64_t zc_apa_ord = (zc_apa_leg == UINT64_C(1)) ? (zc_apa_p - UINT64_C(1)) : (zc_apa_p + UINT64_C(1));",
                "    uint64_t zc_apa_e = zc_apa_pow_mod_u64(UINT64_C(2), zc_apa_n, zc_apa_ord);",
                "    uint64_t zc_apa_m[4] = { zc_apa_x, zc_apa_p - UINT64_C(1), UINT64_C(1), UINT64_C(0) };",
                "    uint64_t zc_apa_me[4];",
                "    zc_apa_mat2_pow_mod(zc_apa_m, zc_apa_e, zc_apa_me, zc_apa_p);",
                "    return zc_apa_add_mod_u64(zc_apa_me[0], zc_apa_me[3], zc_apa_p);",
                "}",
            ]
        )

    if "trop_min" in required:
        lines.extend(
            [
                "ZC_MAYBE_UNUSED static inline int64_t zc_apa_trop_min_add(int64_t zc_apa_a, int64_t zc_apa_b) {",
                "    if (zc_apa_a == INT64_MAX || zc_apa_b == INT64_MAX) { return INT64_MAX; }",
                "    if (zc_apa_b > INT64_C(0) && zc_apa_a > INT64_MAX - zc_apa_b) { return INT64_MAX; }",
                "    if (zc_apa_b < INT64_C(0) && zc_apa_a < INT64_MIN - zc_apa_b) { return INT64_MIN; }",
                "    return zc_apa_a + zc_apa_b;",
                "}",
            ]
        )

    if "trop_max" in required:
        lines.extend(
            [
                "ZC_MAYBE_UNUSED static inline int64_t zc_apa_trop_max_add(int64_t zc_apa_a, int64_t zc_apa_b) {",
                "    if (zc_apa_a == INT64_MIN || zc_apa_b == INT64_MIN) { return INT64_MIN; }",
                "    if (zc_apa_b < INT64_C(0) && zc_apa_a < INT64_MIN - zc_apa_b) { return INT64_MIN; }",
                "    if (zc_apa_b > INT64_C(0) && zc_apa_a > INT64_MAX - zc_apa_b) { return INT64_MAX; }",
                "    return zc_apa_a + zc_apa_b;",
                "}",
            ]
        )

    if "riccati_f64" in required:
        lines.extend(
            [
                "ZC_MAYBE_UNUSED static inline double zc_apa_abs_f64(double zc_apa_v) {",
                "    return (zc_apa_v < 0.0) ? -zc_apa_v : zc_apa_v;",
                "}",
                "ZC_MAYBE_UNUSED static inline void zc_apa_mat2_mul_renorm_f64(",
                "    const double zc_apa_a[4], const double zc_apa_b[4], double zc_apa_out[4]) {",
                "    double zc_apa_t0 = zc_apa_a[0] * zc_apa_b[0] + zc_apa_a[1] * zc_apa_b[2];",
                "    double zc_apa_t1 = zc_apa_a[0] * zc_apa_b[1] + zc_apa_a[1] * zc_apa_b[3];",
                "    double zc_apa_t2 = zc_apa_a[2] * zc_apa_b[0] + zc_apa_a[3] * zc_apa_b[2];",
                "    double zc_apa_t3 = zc_apa_a[2] * zc_apa_b[1] + zc_apa_a[3] * zc_apa_b[3];",
                "    double zc_apa_sc = zc_apa_abs_f64(zc_apa_t0) + zc_apa_abs_f64(zc_apa_t1) + zc_apa_abs_f64(zc_apa_t2) + zc_apa_abs_f64(zc_apa_t3);",
                "    if (zc_apa_sc > 0.0) {",
                "        zc_apa_t0 /= zc_apa_sc; zc_apa_t1 /= zc_apa_sc; zc_apa_t2 /= zc_apa_sc; zc_apa_t3 /= zc_apa_sc;",
                "    }",
                "    zc_apa_out[0] = zc_apa_t0; zc_apa_out[1] = zc_apa_t1; zc_apa_out[2] = zc_apa_t2; zc_apa_out[3] = zc_apa_t3;",
                "}",
                "ZC_MAYBE_UNUSED static inline double zc_apa_riccati_f64(",
                "    double zc_apa_x0, double zc_apa_a, double zc_apa_b, double zc_apa_c, double zc_apa_d, uint64_t zc_apa_n) {",
                "    if (zc_apa_n == UINT64_C(0)) { return zc_apa_x0; }",
                "    double zc_apa_res[4] = { 1.0, 0.0, 0.0, 1.0 };",
                "    double zc_apa_base[4] = { zc_apa_a, zc_apa_b, zc_apa_c, zc_apa_d };",
                "    while (zc_apa_n > UINT64_C(0)) {",
                "        if ((zc_apa_n & UINT64_C(1)) != UINT64_C(0)) {",
                "            zc_apa_mat2_mul_renorm_f64(zc_apa_res, zc_apa_base, zc_apa_res);",
                "        }",
                "        zc_apa_n >>= 1;",
                "        if (zc_apa_n > UINT64_C(0)) {",
                "            zc_apa_mat2_mul_renorm_f64(zc_apa_base, zc_apa_base, zc_apa_base);",
                "        }",
                "    }",
                "    double zc_apa_pn = zc_apa_res[0] * zc_apa_x0 + zc_apa_res[1];",
                "    double zc_apa_qn = zc_apa_res[2] * zc_apa_x0 + zc_apa_res[3];",
                "    return zc_apa_pn / zc_apa_qn;",
                "}",
            ]
        )

    if "riccati_fp" in required:
        lines.extend(
            [
                "ZC_MAYBE_UNUSED static inline uint64_t zc_apa_riccati_fp(",
                "    uint64_t zc_apa_x0, uint64_t zc_apa_a, uint64_t zc_apa_b, uint64_t zc_apa_c, uint64_t zc_apa_d, uint64_t zc_apa_n, uint64_t zc_apa_p) {",
                "    if (zc_apa_n == UINT64_C(0)) { return zc_apa_x0; }",
                "    if (zc_apa_p <= UINT64_C(1)) { return UINT64_C(0); }",
                "    if (!zc_apa_is_prime_u64(zc_apa_p)) {",
                "        uint64_t zc_apa_cur = zc_apa_x0;",
                "        for (uint64_t zc_apa_i = UINT64_C(0); zc_apa_i < zc_apa_n; ++zc_apa_i) {",
                "            uint64_t zc_apa_num = zc_apa_add_mod_u64(zc_apa_mul_mod_u64(zc_apa_a, zc_apa_cur, zc_apa_p), zc_apa_b, zc_apa_p);",
                "            uint64_t zc_apa_den = zc_apa_add_mod_u64(zc_apa_mul_mod_u64(zc_apa_c, zc_apa_cur, zc_apa_p), zc_apa_d, zc_apa_p);",
                "            zc_apa_cur = zc_apa_mul_mod_u64(zc_apa_num, zc_apa_pow_mod_u64(zc_apa_den, zc_apa_p - UINT64_C(2), zc_apa_p), zc_apa_p);",
                "        }",
                "        return zc_apa_cur;",
                "    }",
                "    uint64_t zc_apa_x = zc_apa_x0 % zc_apa_p;",
                "    uint64_t zc_apa_m[4] = { zc_apa_a % zc_apa_p, zc_apa_b % zc_apa_p, zc_apa_c % zc_apa_p, zc_apa_d % zc_apa_p };",
                "    uint64_t zc_apa_mn[4];",
                "    zc_apa_mat2_pow_mod(zc_apa_m, zc_apa_n, zc_apa_mn, zc_apa_p);",
                "    uint64_t zc_apa_pn = zc_apa_add_mod_u64(zc_apa_mul_mod_u64(zc_apa_mn[0], zc_apa_x, zc_apa_p), zc_apa_mn[1], zc_apa_p);",
                "    uint64_t zc_apa_qn = zc_apa_add_mod_u64(zc_apa_mul_mod_u64(zc_apa_mn[2], zc_apa_x, zc_apa_p), zc_apa_mn[3], zc_apa_p);",
                "    if (zc_apa_qn == UINT64_C(0)) { return UINT64_C(0); }",
                "    uint64_t zc_apa_inv_q = zc_apa_pow_mod_u64(zc_apa_qn, zc_apa_p - UINT64_C(2), zc_apa_p);",
                "    return zc_apa_mul_mod_u64(zc_apa_pn, zc_apa_inv_q, zc_apa_p);",
                "}",
            ]
        )

    if "riccati_2adic" in required:
        lines.extend(
            [
                "ZC_MAYBE_UNUSED static inline void zc_apa_mat2_mul_u64(",
                "    const uint64_t zc_apa_a[4], const uint64_t zc_apa_b[4], uint64_t zc_apa_out[4]) {",
                "    uint64_t zc_apa_t0 = zc_apa_a[0] * zc_apa_b[0] + zc_apa_a[1] * zc_apa_b[2];",
                "    uint64_t zc_apa_t1 = zc_apa_a[0] * zc_apa_b[1] + zc_apa_a[1] * zc_apa_b[3];",
                "    uint64_t zc_apa_t2 = zc_apa_a[2] * zc_apa_b[0] + zc_apa_a[3] * zc_apa_b[2];",
                "    uint64_t zc_apa_t3 = zc_apa_a[2] * zc_apa_b[1] + zc_apa_a[3] * zc_apa_b[3];",
                "    zc_apa_out[0] = zc_apa_t0; zc_apa_out[1] = zc_apa_t1; zc_apa_out[2] = zc_apa_t2; zc_apa_out[3] = zc_apa_t3;",
                "}",
                "ZC_MAYBE_UNUSED static inline uint64_t zc_apa_riccati_2adic(",
                "    uint64_t zc_apa_x0, uint64_t zc_apa_a, uint64_t zc_apa_b, uint64_t zc_apa_c, uint64_t zc_apa_d, uint64_t zc_apa_n) {",
                "    if (zc_apa_n == UINT64_C(0)) { return zc_apa_x0; }",
                "    uint64_t zc_apa_res[4] = { UINT64_C(1), UINT64_C(0), UINT64_C(0), UINT64_C(1) };",
                "    uint64_t zc_apa_base[4] = { zc_apa_a, zc_apa_b, zc_apa_c, zc_apa_d };",
                "    while (zc_apa_n > UINT64_C(0)) {",
                "        if ((zc_apa_n & UINT64_C(1)) != UINT64_C(0)) {",
                "            zc_apa_mat2_mul_u64(zc_apa_res, zc_apa_base, zc_apa_res);",
                "        }",
                "        zc_apa_n >>= 1;",
                "        if (zc_apa_n > UINT64_C(0)) {",
                "            zc_apa_mat2_mul_u64(zc_apa_base, zc_apa_base, zc_apa_base);",
                "        }",
                "    }",
                "    uint64_t zc_apa_pn = zc_apa_res[0] * zc_apa_x0 + zc_apa_res[1];",
                "    uint64_t zc_apa_qn = zc_apa_res[2] * zc_apa_x0 + zc_apa_res[3];",
                "    if ((zc_apa_qn & UINT64_C(1)) == UINT64_C(0)) { return UINT64_C(0); }",
                "    return zc_apa_pn * zc_apa_odd_inv_2p64(zc_apa_qn);",
                "}",
            ]
        )

    if "twosided_u64" in required:
        lines.extend(
            [
                "ZC_MAYBE_UNUSED static inline uint64_t zc_apa_twosided_pow_apply_u64(",
                "    uint64_t zc_apa_x0, uint64_t zc_apa_l, uint64_t zc_apa_r, uint64_t zc_apa_s, uint64_t zc_apa_n) {",
                "    uint64_t zc_apa_rl = UINT64_C(1);",
                "    uint64_t zc_apa_rr = UINT64_C(1);",
                "    uint64_t zc_apa_rs = UINT64_C(0);",
                "    uint64_t zc_apa_bl = zc_apa_l;",
                "    uint64_t zc_apa_br = zc_apa_r;",
                "    uint64_t zc_apa_bs = zc_apa_s;",
                "    while (zc_apa_n > UINT64_C(0)) {",
                "        if ((zc_apa_n & UINT64_C(1)) != UINT64_C(0)) {",
                "            uint64_t zc_apa_nl = zc_apa_bl * zc_apa_rl;",
                "            uint64_t zc_apa_nr = zc_apa_rr * zc_apa_br;",
                "            uint64_t zc_apa_ns = zc_apa_bl * zc_apa_rs * zc_apa_br + zc_apa_bs;",
                "            zc_apa_rl = zc_apa_nl; zc_apa_rr = zc_apa_nr; zc_apa_rs = zc_apa_ns;",
                "        }",
                "        zc_apa_n >>= 1;",
                "        if (zc_apa_n > UINT64_C(0)) {",
                "            uint64_t zc_apa_nl = zc_apa_bl * zc_apa_bl;",
                "            uint64_t zc_apa_nr = zc_apa_br * zc_apa_br;",
                "            uint64_t zc_apa_ns = zc_apa_bl * zc_apa_bs * zc_apa_br + zc_apa_bs;",
                "            zc_apa_bl = zc_apa_nl; zc_apa_br = zc_apa_nr; zc_apa_bs = zc_apa_ns;",
                "        }",
                "    }",
                "    return zc_apa_rl * zc_apa_x0 * zc_apa_rr + zc_apa_rs;",
                "}",
            ]
        )

    lines.append("")
    if "ntt_conv" in required:
        lines.append('#include "zc_ntt_conv.h"')
    if "blackbox_accel" in required:
        lines.append('#include "zc_blackbox_accel.h"')

    return lines


# ============================================================================
# AST Expression Helpers (Exact Integer / Polynomial / Linear Parsers)
# ============================================================================


def _unwrap_cast(e: Expr) -> Expr:
    while isinstance(e, CastExpr):
        e = e.expr
    return e


def _const_int(e: Optional[Expr]) -> Optional[int]:
    if e is None:
        return None
    if isinstance(e, LitExpr) and e.kind == "int" and isinstance(e.value, int):
        return e.value
    if isinstance(e, UnaryExpr) and e.op == "-":
        v = _const_int(e.operand)
        return -v if v is not None else None
    if isinstance(e, UnaryExpr) and e.op == "+":
        return _const_int(e.operand)
    if isinstance(e, BinExpr):
        lv = _const_int(e.left)
        rv = _const_int(e.right)
        if lv is not None and rv is not None:
            if e.op == "+":
                return lv + rv
            if e.op == "-":
                return lv - rv
            if e.op == "*":
                return lv * rv
    return None


def _const_fraction(e: Optional[Expr]) -> Optional[Fraction]:
    if e is None:
        return None
    if isinstance(e, LitExpr):
        if e.kind == "int" and isinstance(e.value, int):
            return Fraction(e.value, 1)
        if e.kind == "float" and isinstance(e.value, str):
            return Fraction(e.value)
    if isinstance(e, UnaryExpr) and e.op == "-":
        v = _const_fraction(e.operand)
        return -v if v is not None else None
    if isinstance(e, UnaryExpr) and e.op == "+":
        return _const_fraction(e.operand)
    if isinstance(e, BinExpr):
        lv = _const_fraction(e.left)
        rv = _const_fraction(e.right)
        if lv is not None and rv is not None:
            if e.op == "+":
                return lv + rv
            if e.op == "-":
                return lv - rv
            if e.op == "*":
                return lv * rv
            if e.op == "/" and rv != 0:
                return Fraction(lv.numerator * rv.denominator, lv.denominator * rv.numerator)
    return None


def _format_c_u64(v: int) -> str:
    return f"UINT64_C({v & MASK64})"


def _format_c_i64(v: int) -> str:
    if v == -(1 << 63):
        return "INT64_MIN"
    return f"INT64_C({v})"


def _format_c_f64(q: Fraction) -> str:
    if abs(q.numerator) > (1 << 62) or q.denominator > (1 << 62):
        # Pure integer exact-rounded decimal formatting (zero Python float!)
        neg = "-" if q.numerator < 0 else ""
        an = abs(q.numerator)
        ip = an // q.denominator
        rem = an % q.denominator
        scale = 10 ** 18
        frac18 = (rem * scale + (q.denominator // 2)) // q.denominator
        if frac18 >= scale:
            ip += 1
            frac18 -= scale
        return f"({neg}{ip}.{frac18:018d})"
    if q.denominator == 1:
        return f"((double)INT64_C({q.numerator}))"
    return f"((double)INT64_C({q.numerator}) / (double)INT64_C({q.denominator}))"


def _parse_poly_expr(
    e: Expr,
    allowed_vars: Set[str],
    env: Optional[Dict[str, Poly]] = None,
) -> Optional[Poly]:
    """Parse an AST expression as an exact integer multivariate polynomial."""
    ci = _const_int(e)
    if ci is not None:
        return poly_const(ci)
    if isinstance(e, IdentExpr):
        if env is not None and e.name in env:
            return env[e.name]
        if e.name in allowed_vars:
            return poly_var(e.name)
        return None
    if isinstance(e, UnaryExpr):
        sub = _parse_poly_expr(e.operand, allowed_vars, env)
        if sub is None:
            return None
        if e.op == "-":
            return poly_scale(sub, -1)
        if e.op == "+":
            return sub
        return None
    if isinstance(e, BinExpr):
        if e.op in ("+", "-", "*"):
            lp = _parse_poly_expr(e.left, allowed_vars, env)
            rp = _parse_poly_expr(e.right, allowed_vars, env)
            if lp is None or rp is None:
                return None
            if e.op == "+":
                return poly_add(lp, rp)
            if e.op == "-":
                return poly_sub(lp, rp)
            return poly_mul(lp, rp)
        return None
    return None


def _parse_univariate_poly(e: Expr, var: str, max_deg: int = 3) -> Optional[List[int]]:
    """Parse `e` as `c_0 + c_1*var + ... + c_d*var^d` with `d <= max_deg`."""
    p = _parse_poly_expr(e, {var})
    if p is None:
        return None
    deg = 0
    for mon in p:
        if not mon:
            continue
        if len(mon) != 1 or mon[0][0] != var:
            return None
        if mon[0][1] > max_deg:
            return None
        if mon[0][1] > deg:
            deg = mon[0][1]
    coeffs = [0] * (deg + 1)
    for mon, c in p.items():
        if not mon:
            coeffs[0] += c
        else:
            coeffs[mon[0][1]] += c
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def _parse_affine_rational(e: Expr, var: str) -> Optional[Tuple[Fraction, Fraction]]:
    """Parse `e` as `a * var + b` over exact `Fraction`."""
    cf = _const_fraction(e)
    if cf is not None:
        return (Fraction(0), cf)
    if isinstance(e, IdentExpr) and e.name == var:
        return (Fraction(1), Fraction(0))
    if isinstance(e, UnaryExpr):
        sub = _parse_affine_rational(e.operand, var)
        if sub is None:
            return None
        if e.op == "-":
            return (-sub[0], -sub[1])
        if e.op == "+":
            return sub
        return None
    if isinstance(e, BinExpr):
        la = _parse_affine_rational(e.left, var)
        ra = _parse_affine_rational(e.right, var)
        if la is None or ra is None:
            return None
        if e.op == "+":
            return (la[0] + ra[0], la[1] + ra[1])
        if e.op == "-":
            return (la[0] - ra[0], la[1] - ra[1])
        if e.op == "*":
            if la[0] == 0:
                return (la[1] * ra[0], la[1] * ra[1])
            if ra[0] == 0:
                return (la[0] * ra[1], la[1] * ra[1])
            return None
    return None


def _block_has_return_stmt(node: object) -> bool:
    if isinstance(node, ReturnStmt):
        return True
    if isinstance(node, Block):
        return any(_block_has_return_stmt(s) for s in node.stmts) or (
            node.tail_expr is not None and _block_has_return_stmt(node.tail_expr)
        )
    if isinstance(node, ExprStmt):
        return _block_has_return_stmt(node.expr)
    if isinstance(node, IfExpr):
        return _block_has_return_stmt(node.then_block) or (
            node.else_branch is not None and _block_has_return_stmt(node.else_branch)
        )
    return False


def _extract_single_ret_expr(block: Block) -> Optional[Expr]:
    if len(block.stmts) == 1 and isinstance(block.stmts[0], ReturnStmt) and block.stmts[0].value is not None:
        return block.stmts[0].value
    if not block.stmts and block.tail_expr is not None:
        return block.tail_expr
    return None


def _is_n_minus_const(e: Expr, n_var: str) -> Optional[int]:
    if isinstance(e, BinExpr) and e.op == "-":
        if isinstance(e.left, IdentExpr) and e.left.name == n_var:
            c = _const_int(e.right)
            if c is not None and c >= 1:
                return c
    return None


def _match_base_cond(cond: Expr, n_var: str) -> Optional[Tuple[str, int]]:
    """Match `n <= k`, `n < k`, `n == k` (or flipped `k >= n`, etc.)."""
    if not isinstance(cond, BinExpr) or cond.op not in ("<=", "<", "==", ">=", ">"):
        return None
    if isinstance(cond.left, IdentExpr) and cond.left.name == n_var:
        c = _const_int(cond.right)
        if c is not None:
            if cond.op == "<=":
                return ("<=", c)
            if cond.op == "<":
                return ("<=", c - 1)
            if cond.op == "==":
                return ("==", c)
    if isinstance(cond.right, IdentExpr) and cond.right.name == n_var:
        c = _const_int(cond.left)
        if c is not None:
            if cond.op == ">=":
                return ("<=", c)
            if cond.op == ">":
                return ("<=", c - 1)
            if cond.op == "==":
                return ("==", c)
    return None


def _inline_local_lets(stmts: Sequence[Stmt], tail_expr: Optional[Expr]) -> Optional[Tuple[List[Tuple[Expr, Expr]], Expr]]:
    """Extract leading base-case `if cond { return val }` guards plus final return expr,
    inlining pure non-reassigned `let` bindings into the final return expression.
    """
    guards: List[Tuple[Expr, Expr]] = []
    env: Dict[str, Expr] = {}
    ret_expr: Optional[Expr] = None

    def _subst_expr(ex: Expr) -> Expr:
        if isinstance(ex, IdentExpr) and ex.name in env:
            return env[ex.name]
        if isinstance(ex, UnaryExpr):
            return UnaryExpr(op=ex.op, operand=_subst_expr(ex.operand), span=ex.span)
        if isinstance(ex, BinExpr):
            return BinExpr(op=ex.op, left=_subst_expr(ex.left), right=_subst_expr(ex.right), span=ex.span)
        if isinstance(ex, CallExpr):
            return CallExpr(
                callee=ex.callee,
                args=tuple(_subst_expr(a) for a in ex.args),
                span=ex.span,
                turbofish_args=ex.turbofish_args,
            )
        if isinstance(ex, TernaryExpr):
            return TernaryExpr(
                cond=_subst_expr(ex.cond),
                then_expr=_subst_expr(ex.then_expr),
                else_expr=_subst_expr(ex.else_expr),
                span=ex.span,
            )
        if isinstance(ex, CastExpr):
            return CastExpr(expr=_subst_expr(ex.expr), target_type=ex.target_type, span=ex.span)
        return ex

    i = 0
    n_stmts = len(stmts)
    while i < n_stmts:
        st = stmts[i]
        if isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr) and not st.expr.cond_inits:
            if_ex = st.expr
            then_ret = _extract_single_ret_expr(if_ex.then_block)
            if then_ret is not None and if_ex.else_branch is None:
                # Could be a base guard OR a manual `if a < b { return a }; return b` at end!
                if i == n_stmts - 2 and isinstance(stmts[i + 1], ReturnStmt) and stmts[i + 1].value is not None:
                    # Check if cond uses local lets (manual min/max) rather than param guard
                    c_sub = _subst_expr(if_ex.cond)
                    t_sub = _subst_expr(then_ret)
                    e_sub = _subst_expr(stmts[i + 1].value)
                    # If cond is NOT a simple `n <= k` / `n == k` check, treat as ternary return!
                    if not isinstance(if_ex.cond, BinExpr) or not (
                        isinstance(if_ex.cond.left, IdentExpr) and _const_int(if_ex.cond.right) is not None
                        or isinstance(if_ex.cond.right, IdentExpr) and _const_int(if_ex.cond.left) is not None
                    ):
                        ret_expr = TernaryExpr(cond=c_sub, then_expr=t_sub, else_expr=e_sub, span=if_ex.span)
                        i = n_stmts
                        break
                guards.append((_subst_expr(if_ex.cond), _subst_expr(then_ret)))
                i += 1
                continue
            if then_ret is not None and if_ex.else_branch is not None and i == n_stmts - 1 and tail_expr is None:
                cur_if: Expr = if_ex
                while isinstance(cur_if, IfExpr) and not cur_if.cond_inits:
                    tr = _extract_single_ret_expr(cur_if.then_block)
                    if tr is None:
                        return None
                    guards.append((_subst_expr(cur_if.cond), _subst_expr(tr)))
                    if isinstance(cur_if.else_branch, IfExpr):
                        cur_if = cur_if.else_branch
                    elif isinstance(cur_if.else_branch, Block):
                        er = _extract_single_ret_expr(cur_if.else_branch)
                        if er is None:
                            return None
                        ret_expr = _subst_expr(er)
                        break
                    else:
                        return None
                i += 1
                break
            return None
        if isinstance(st, LetStmt) and isinstance(st.bind, IdentBind) and st.init is not None:
            # Never silently discard an unused `let` that contains calls / raw side effects
            def _has_side_effect_call(ex: Expr) -> bool:
                if isinstance(ex, (CallExpr, RawBlockExpr)):
                    return True
                if isinstance(ex, BinExpr):
                    return _has_side_effect_call(ex.left) or _has_side_effect_call(ex.right)
                if isinstance(ex, UnaryExpr):
                    return _has_side_effect_call(ex.operand)
                if isinstance(ex, CastExpr):
                    return _has_side_effect_call(ex.expr)
                return False
            if _has_side_effect_call(st.init):
                return None
            env[st.bind.name] = _subst_expr(st.init)
            i += 1
            continue
        if isinstance(st, ReturnStmt) and st.value is not None and i == n_stmts - 1:
            ret_expr = _subst_expr(st.value)
            i += 1
            break
        return None

    if ret_expr is None and tail_expr is not None:
        if isinstance(tail_expr, IfExpr) and not tail_expr.cond_inits:
            cur_if = tail_expr
            while isinstance(cur_if, IfExpr) and not cur_if.cond_inits:
                tr = _extract_single_ret_expr(cur_if.then_block)
                if tr is None:
                    return None
                guards.append((_subst_expr(cur_if.cond), _subst_expr(tr)))
                if isinstance(cur_if.else_branch, IfExpr):
                    cur_if = cur_if.else_branch
                elif isinstance(cur_if.else_branch, Block):
                    er = _extract_single_ret_expr(cur_if.else_branch)
                    if er is None:
                        return None
                    ret_expr = _subst_expr(er)
                    break
                else:
                    return None
        else:
            ret_expr = _subst_expr(tail_expr)

    if ret_expr is None:
        return None
    return (guards, ret_expr)


def _match_cheb_fp_step(expr: Expr, x_var: str, p_var: Optional[str]) -> Optional[Tuple[Optional[int], bool]]:
    """Match `(x*x + p - 2) % p`, `((x*x) % p + p - 2) % p`, `((x*x - 2) % p + p) % p`,
    or constant prime `(x*x + (P - 2)) % P`.
    Returns `(const_p_or_None, uses_param_p)` on match.
    """
    if not isinstance(expr, BinExpr) or expr.op != "%":
        return None

    const_p: Optional[int] = None
    uses_param = False
    if p_var is not None and isinstance(expr.right, IdentExpr) and expr.right.name == p_var:
        uses_param = True
    else:
        cp = _const_int(expr.right)
        if cp is not None and cp >= 3:
            const_p = cp
        else:
            return None

    def _is_p_expr(e: Expr) -> bool:
        if uses_param:
            return isinstance(e, IdentExpr) and e.name == p_var
        return _const_int(e) == const_p

    def _is_x_sq(e: Expr) -> bool:
        if isinstance(e, BinExpr) and e.op == "*":
            return (
                isinstance(e.left, IdentExpr)
                and e.left.name == x_var
                and isinstance(e.right, IdentExpr)
                and e.right.name == x_var
            )
        if isinstance(e, BinExpr) and e.op == "%" and _is_p_expr(e.right):
            return _is_x_sq(e.left)
        return False

    lhs = expr.left
    # Pattern 1: ((x*x - 2) % p + p) % p
    if isinstance(lhs, BinExpr) and lhs.op == "+" and _is_p_expr(lhs.right):
        inner = lhs.left
        if isinstance(inner, BinExpr) and inner.op == "%" and _is_p_expr(inner.right):
            sub = inner.left
            if isinstance(sub, BinExpr) and sub.op == "-" and _is_x_sq(sub.left) and _const_int(sub.right) == 2:
                return (const_p, uses_param)

    # Pattern 2: (x*x + p - 2) % p or ((x*x % p) + (p - 2)) % p or (x*x + (P - 2)) % P
    if isinstance(lhs, BinExpr) and lhs.op == "-":
        if _const_int(lhs.right) == 2 and isinstance(lhs.left, BinExpr) and lhs.left.op == "+":
            if (_is_x_sq(lhs.left.left) and _is_p_expr(lhs.left.right)) or (
                _is_p_expr(lhs.left.left) and _is_x_sq(lhs.left.right)
            ):
                return (const_p, uses_param)
    if isinstance(lhs, BinExpr) and lhs.op == "+":
        if _is_x_sq(lhs.left):
            r = lhs.right
            if isinstance(r, BinExpr) and r.op == "-" and _is_p_expr(r.left) and _const_int(r.right) == 2:
                return (const_p, uses_param)
            if const_p is not None and _const_int(r) == const_p - 2:
                return (const_p, uses_param)
        if _is_x_sq(lhs.right):
            l = lhs.left
            if isinstance(l, BinExpr) and l.op == "-" and _is_p_expr(l.left) and _const_int(l.right) == 2:
                return (const_p, uses_param)
            if const_p is not None and _const_int(l) == const_p - 2:
                return (const_p, uses_param)
    return None


def _match_cheb_2adic_step(expr: Expr, x_var: str) -> bool:
    """Match `x * x - 2`."""
    if not isinstance(expr, BinExpr) or expr.op != "-":
        return False
    if _const_int(expr.right) != 2:
        return False
    sq = expr.left
    return (
        isinstance(sq, BinExpr)
        and sq.op == "*"
        and isinstance(sq.left, IdentExpr)
        and sq.left.name == x_var
        and isinstance(sq.right, IdentExpr)
        and sq.right.name == x_var
    )


def _match_twosided_step(
    expr: Expr,
    x_var: str,
    inv_vars: Set[str],
    c_map: Dict[str, str],
) -> Optional[Tuple[str, str, str]]:
    """Match `l * x * r + s` (or `s + l * x * r`, or `l * (x * r) + s`) where `l, r, s`
    are loop-invariant params or integer constants. Returns C expressions `(l_c, r_c, s_c)`.
    """

    def _inv_c(e: Expr) -> Optional[str]:
        ci = _const_int(e)
        if ci is not None:
            return _format_c_u64(ci)
        if isinstance(e, IdentExpr) and e.name in inv_vars:
            return f"(uint64_t){c_map[e.name]}"
        return None

    def _extract_lxr(e: Expr) -> Optional[Tuple[str, str]]:
        # Match l * x * r (left- or right-associated), where x appears exactly once
        if not isinstance(e, BinExpr) or e.op != "*":
            return None
        # Case 1: (l * x) * r
        if isinstance(e.left, BinExpr) and e.left.op == "*":
            rc = _inv_c(e.right)
            if rc is not None:
                if isinstance(e.left.right, IdentExpr) and e.left.right.name == x_var:
                    lc = _inv_c(e.left.left)
                    if lc is not None:
                        return (lc, rc)
                if isinstance(e.left.left, IdentExpr) and e.left.left.name == x_var:
                    lc = _inv_c(e.left.right)
                    if lc is not None:
                        return (lc, rc)
        # Case 2: l * (x * r)
        if isinstance(e.right, BinExpr) and e.right.op == "*":
            lc = _inv_c(e.left)
            if lc is not None:
                if isinstance(e.right.left, IdentExpr) and e.right.left.name == x_var:
                    rc = _inv_c(e.right.right)
                    if rc is not None:
                        return (lc, rc)
                if isinstance(e.right.right, IdentExpr) and e.right.right.name == x_var:
                    rc = _inv_c(e.right.left)
                    if rc is not None:
                        return (lc, rc)
        return None

    if isinstance(expr, BinExpr) and expr.op == "+":
        lr = _extract_lxr(expr.left)
        sc = _inv_c(expr.right)
        if lr is not None and sc is not None:
            return (lr[0], lr[1], sc)
        lr = _extract_lxr(expr.right)
        sc = _inv_c(expr.left)
        if lr is not None and sc is not None:
            return (lr[0], lr[1], sc)
    lr = _extract_lxr(expr)
    if lr is not None:
        return (lr[0], lr[1], "UINT64_C(0)")
    return None


# ============================================================================
# C11 Body Emitters for Each Certified Class
# ============================================================================


def _emit_unipotent_c_body(
    n_c: str,
    n_unsigned: bool,
    ret_ty: Type,
    base_n: int,
    base_val_c: str,
    coeffs: Sequence[int],
    shift_const: int = 0,
    is_inclusive: bool = False,
) -> Tuple[str, ...]:
    ret_unsigned = is_unsigned_int_type(ret_ty)
    lines: List[str] = [
        f"/* [ZC APA] Class 1a unipotent_o1: (I + N)^n -> O(1) via 2-adic binom_mod_2p64 (k={len(coeffs)}) */"
    ]
    if n_unsigned:
        if is_inclusive:
            if base_n > 0:
                lines.append(f"if ({n_c} < UINT64_C({base_n})) {{ return {base_val_c}; }}")
            lines.append(f"uint64_t zc_apa_steps = ({n_c} - UINT64_C({base_n})) + UINT64_C(1);")
        else:
            if base_n == 0:
                lines.append(f"if ({n_c} == UINT64_C(0)) {{ return {base_val_c}; }}")
                lines.append(f"uint64_t zc_apa_steps = {n_c};")
            else:
                lines.append(f"if ({n_c} <= UINT64_C({base_n})) {{ return {base_val_c}; }}")
                lines.append(f"uint64_t zc_apa_steps = {n_c} - UINT64_C({base_n});")
    else:
        if is_inclusive:
            lines.append(f"if ({n_c} < {_format_c_i64(base_n)}) {{ return {base_val_c}; }}")
            lines.append(
                f"uint64_t zc_apa_steps = ((uint64_t){n_c} - (uint64_t){_format_c_i64(base_n)}) + UINT64_C(1);"
            )
        else:
            lines.append(f"if ({n_c} <= {_format_c_i64(base_n)}) {{ return {base_val_c}; }}")
            lines.append(
                f"uint64_t zc_apa_steps = (uint64_t){n_c} - (uint64_t){_format_c_i64(base_n)};"
            )
    if shift_const != 0:
        lines.append(f"zc_apa_steps += {_format_c_u64(shift_const)};")

    lines.append(f"uint64_t zc_apa_acc = {_format_c_u64(coeffs[0])};")
    for j in range(1, len(coeffs)):
        aj = coeffs[j]
        if aj == 0:
            continue
        if aj == 1:
            lines.append(f"zc_apa_acc += zc_apa_binom_mod_2p64(zc_apa_steps, {j}u);")
        else:
            lines.append(
                f"zc_apa_acc += {_format_c_u64(aj)} * zc_apa_binom_mod_2p64(zc_apa_steps, {j}u);"
            )
    if ret_unsigned:
        lines.append("return zc_apa_acc;")
    else:
        lines.append("return (int64_t)zc_apa_acc;")
    return tuple(lines)


def _emit_mat_pow_u64_c_body(
    steps_expr: str,
    prefix_lines: Sequence[str],
    mat: Sequence[Sequence[int]],
    v0_c_exprs: Sequence[str],
    out_row: int,
    ret_ty: Type,
    kind_comment: str,
    modulus: Optional[int] = None,
) -> Tuple[str, ...]:
    d = len(mat)
    ret_unsigned = is_unsigned_int_type(ret_ty)
    lines: List[str] = [f"/* [ZC APA] {kind_comment} (dim={d}) */"]
    lines.extend(prefix_lines)
    lines.append(f"uint64_t zc_apa_exp = {steps_expr};")
    # Initialize result = I, base = M
    id_init = ", ".join(
        "{" + ", ".join("UINT64_C(1)" if i == j else "UINT64_C(0)" for j in range(d)) + "}"
        for i in range(d)
    )
    m_init = ", ".join(
        "{"
        + ", ".join(
            _format_c_u64(mat[i][j] % modulus if modulus is not None else mat[i][j])
            for j in range(d)
        )
        + "}"
        for i in range(d)
    )
    lines.append(f"uint64_t zc_apa_res[{d}][{d}] = {{ {id_init} }};")
    lines.append(f"uint64_t zc_apa_base[{d}][{d}] = {{ {m_init} }};")
    lines.append(f"uint64_t zc_apa_tmp[{d}][{d}];")
    lines.append("while (zc_apa_exp > UINT64_C(0)) {")
    lines.append("    if ((zc_apa_exp & UINT64_C(1)) != UINT64_C(0)) {")
    lines.append(f"        for (int zc_apa_i = 0; zc_apa_i < {d}; ++zc_apa_i) {{")
    lines.append(f"            for (int zc_apa_j = 0; zc_apa_j < {d}; ++zc_apa_j) {{")
    lines.append("                uint64_t zc_apa_s = UINT64_C(0);")
    lines.append(f"                for (int zc_apa_k = 0; zc_apa_k < {d}; ++zc_apa_k) {{")
    if modulus is not None:
        lines.append(
            f"                    zc_apa_s = zc_apa_add_mod_u64(zc_apa_s, zc_apa_mul_mod_u64(zc_apa_res[zc_apa_i][zc_apa_k], zc_apa_base[zc_apa_k][zc_apa_j], UINT64_C({modulus})), UINT64_C({modulus}));"
        )
    else:
        lines.append("                    zc_apa_s += zc_apa_res[zc_apa_i][zc_apa_k] * zc_apa_base[zc_apa_k][zc_apa_j];")
    lines.append("                }")
    lines.append("                zc_apa_tmp[zc_apa_i][zc_apa_j] = zc_apa_s;")
    lines.append("            }")
    lines.append("        }")
    lines.append(f"        for (int zc_apa_i = 0; zc_apa_i < {d}; ++zc_apa_i) {{")
    lines.append(f"            for (int zc_apa_j = 0; zc_apa_j < {d}; ++zc_apa_j) {{")
    lines.append("                zc_apa_res[zc_apa_i][zc_apa_j] = zc_apa_tmp[zc_apa_i][zc_apa_j];")
    lines.append("            }")
    lines.append("        }")
    lines.append("    }")
    lines.append("    zc_apa_exp >>= 1;")
    lines.append("    if (zc_apa_exp > UINT64_C(0)) {")
    lines.append(f"        for (int zc_apa_i = 0; zc_apa_i < {d}; ++zc_apa_i) {{")
    lines.append(f"            for (int zc_apa_j = 0; zc_apa_j < {d}; ++zc_apa_j) {{")
    lines.append("                uint64_t zc_apa_s = UINT64_C(0);")
    lines.append(f"                for (int zc_apa_k = 0; zc_apa_k < {d}; ++zc_apa_k) {{")
    if modulus is not None:
        lines.append(
            f"                    zc_apa_s = zc_apa_add_mod_u64(zc_apa_s, zc_apa_mul_mod_u64(zc_apa_base[zc_apa_i][zc_apa_k], zc_apa_base[zc_apa_k][zc_apa_j], UINT64_C({modulus})), UINT64_C({modulus}));"
        )
    else:
        lines.append("                    zc_apa_s += zc_apa_base[zc_apa_i][zc_apa_k] * zc_apa_base[zc_apa_k][zc_apa_j];")
    lines.append("                }")
    lines.append("                zc_apa_tmp[zc_apa_i][zc_apa_j] = zc_apa_s;")
    lines.append("            }")
    lines.append("        }")
    lines.append(f"        for (int zc_apa_i = 0; zc_apa_i < {d}; ++zc_apa_i) {{")
    lines.append(f"            for (int zc_apa_j = 0; zc_apa_j < {d}; ++zc_apa_j) {{")
    lines.append("                zc_apa_base[zc_apa_i][zc_apa_j] = zc_apa_tmp[zc_apa_i][zc_apa_j];")
    lines.append("            }")
    lines.append("        }")
    lines.append("    }")
    lines.append("}")
    lines.append(f"uint64_t zc_apa_v0[{d}] = {{ " + ", ".join(v0_c_exprs) + " };")
    lines.append("uint64_t zc_apa_out = UINT64_C(0);")
    lines.append(f"for (int zc_apa_j = 0; zc_apa_j < {d}; ++zc_apa_j) {{")
    if modulus is not None:
        lines.append(
            f"    zc_apa_out = zc_apa_add_mod_u64(zc_apa_out, zc_apa_mul_mod_u64(zc_apa_res[{out_row}][zc_apa_j], zc_apa_v0[zc_apa_j], UINT64_C({modulus})), UINT64_C({modulus}));"
        )
    else:
        lines.append(f"    zc_apa_out += zc_apa_res[{out_row}][zc_apa_j] * zc_apa_v0[zc_apa_j];")
    lines.append("}")
    if ret_unsigned:
        lines.append("return zc_apa_out;")
    else:
        lines.append("return (int64_t)zc_apa_out;")
    return tuple(lines)


def _emit_trop_mat_pow_c_body(
    steps_expr: str,
    prefix_lines: Sequence[str],
    mat: Sequence[Sequence[Optional[int]]],
    v0_vals: Sequence[int],
    mode: str,
) -> Tuple[str, ...]:
    d = len(mat)
    inf_c = "INT64_MAX" if mode == "min" else "INT64_MIN"
    add_fn = "zc_apa_trop_min_add" if mode == "min" else "zc_apa_trop_max_add"
    cmp_op = "<" if mode == "min" else ">"

    lines: List[str] = [f"/* [ZC APA] Class 1c tropical_matrix_log ({mode}, +) -> O(log n) (dim={d}) */"]
    lines.extend(prefix_lines)
    lines.append(f"uint64_t zc_apa_exp = {steps_expr};")
    id_init = ", ".join(
        "{" + ", ".join("INT64_C(0)" if i == j else inf_c for j in range(d)) + "}"
        for i in range(d)
    )
    m_init = ", ".join(
        "{" + ", ".join(inf_c if mat[i][j] is None else _format_c_i64(mat[i][j]) for j in range(d)) + "}"
        for i in range(d)
    )
    lines.append(f"int64_t zc_apa_res[{d}][{d}] = {{ {id_init} }};")
    lines.append(f"int64_t zc_apa_base[{d}][{d}] = {{ {m_init} }};")
    lines.append(f"int64_t zc_apa_tmp[{d}][{d}];")
    lines.append("while (zc_apa_exp > UINT64_C(0)) {")
    lines.append("    if ((zc_apa_exp & UINT64_C(1)) != UINT64_C(0)) {")
    lines.append(f"        for (int zc_apa_i = 0; zc_apa_i < {d}; ++zc_apa_i) {{")
    lines.append(f"            for (int zc_apa_j = 0; zc_apa_j < {d}; ++zc_apa_j) {{")
    lines.append(f"                int64_t zc_apa_best = {inf_c};")
    lines.append(f"                for (int zc_apa_k = 0; zc_apa_k < {d}; ++zc_apa_k) {{")
    lines.append(
        f"                    int64_t zc_apa_cand = {add_fn}(zc_apa_res[zc_apa_i][zc_apa_k], zc_apa_base[zc_apa_k][zc_apa_j]);"
    )
    lines.append(f"                    if (zc_apa_cand {cmp_op} zc_apa_best) {{ zc_apa_best = zc_apa_cand; }}")
    lines.append("                }")
    lines.append("                zc_apa_tmp[zc_apa_i][zc_apa_j] = zc_apa_best;")
    lines.append("            }")
    lines.append("        }")
    lines.append(f"        for (int zc_apa_i = 0; zc_apa_i < {d}; ++zc_apa_i) {{")
    lines.append(f"            for (int zc_apa_j = 0; zc_apa_j < {d}; ++zc_apa_j) {{")
    lines.append("                zc_apa_res[zc_apa_i][zc_apa_j] = zc_apa_tmp[zc_apa_i][zc_apa_j];")
    lines.append("            }")
    lines.append("        }")
    lines.append("    }")
    lines.append("    zc_apa_exp >>= 1;")
    lines.append("    if (zc_apa_exp > UINT64_C(0)) {")
    lines.append(f"        for (int zc_apa_i = 0; zc_apa_i < {d}; ++zc_apa_i) {{")
    lines.append(f"            for (int zc_apa_j = 0; zc_apa_j < {d}; ++zc_apa_j) {{")
    lines.append(f"                int64_t zc_apa_best = {inf_c};")
    lines.append(f"                for (int zc_apa_k = 0; zc_apa_k < {d}; ++zc_apa_k) {{")
    lines.append(
        f"                    int64_t zc_apa_cand = {add_fn}(zc_apa_base[zc_apa_i][zc_apa_k], zc_apa_base[zc_apa_k][zc_apa_j]);"
    )
    lines.append(f"                    if (zc_apa_cand {cmp_op} zc_apa_best) {{ zc_apa_best = zc_apa_cand; }}")
    lines.append("                }")
    lines.append("                zc_apa_tmp[zc_apa_i][zc_apa_j] = zc_apa_best;")
    lines.append("            }")
    lines.append("        }")
    lines.append(f"        for (int zc_apa_i = 0; zc_apa_i < {d}; ++zc_apa_i) {{")
    lines.append(f"            for (int zc_apa_j = 0; zc_apa_j < {d}; ++zc_apa_j) {{")
    lines.append("                zc_apa_base[zc_apa_i][zc_apa_j] = zc_apa_tmp[zc_apa_i][zc_apa_j];")
    lines.append("            }")
    lines.append("        }")
    lines.append("    }")
    lines.append("}")
    v0_init = ", ".join(_format_c_i64(v) for v in v0_vals)
    lines.append(f"int64_t zc_apa_v0[{d}] = {{ {v0_init} }};")
    lines.append(f"int64_t zc_apa_out = {inf_c};")
    lines.append(f"for (int zc_apa_j = 0; zc_apa_j < {d}; ++zc_apa_j) {{")
    lines.append(f"    int64_t zc_apa_cand = {add_fn}(zc_apa_res[0][zc_apa_j], zc_apa_v0[zc_apa_j]);")
    lines.append(f"    if (zc_apa_cand {cmp_op} zc_apa_out) {{ zc_apa_out = zc_apa_cand; }}")
    lines.append("}")
    lines.append("return zc_apa_out;")
    return tuple(lines)


# ============================================================================
# AST Analyzers for Recursive & Iterative Functions
# ============================================================================


def _is_i64_or_u64(ty: Type) -> bool:
    return ty == I64_TY or ty == U64_TY


def _parse_linear_rec_rhs(
    expr: Expr,
    fn_names: Set[str],
    n_var: str,
) -> Optional[Tuple[Dict[Tuple[str, int], int], int]]:
    """Parse `sum c_{g,d} * g(n - d) + const` where `g in fn_names`, `1 <= d <= MAX_COMPANION_ORDER`."""
    ci = _const_int(expr)
    if ci is not None:
        return ({}, ci)
    if isinstance(expr, CallExpr) and isinstance(expr.callee, IdentExpr) and expr.callee.name in fn_names:
        if len(expr.args) == 1:
            lag = _is_n_minus_const(expr.args[0], n_var)
            if lag is not None and 1 <= lag <= MAX_COMPANION_ORDER:
                return ({(expr.callee.name, lag): 1}, 0)
        return None
    if isinstance(expr, UnaryExpr):
        sub = _parse_linear_rec_rhs(expr.operand, fn_names, n_var)
        if sub is None:
            return None
        if expr.op == "-":
            return ({k: -v for k, v in sub[0].items()}, -sub[1])
        if expr.op == "+":
            return sub
        return None
    if isinstance(expr, BinExpr):
        if expr.op in ("+", "-"):
            ls = _parse_linear_rec_rhs(expr.left, fn_names, n_var)
            rs = _parse_linear_rec_rhs(expr.right, fn_names, n_var)
            if ls is None or rs is None:
                return None
            out = dict(ls[0])
            sign = 1 if expr.op == "+" else -1
            for k, v in rs[0].items():
                out[k] = out.get(k, 0) + sign * v
            return (out, ls[1] + sign * rs[1])
        if expr.op == "*":
            lc = _const_int(expr.left)
            if lc is not None:
                rs = _parse_linear_rec_rhs(expr.right, fn_names, n_var)
                if rs is not None:
                    return ({k: lc * v for k, v in rs[0].items()}, lc * rs[1])
            rc = _const_int(expr.right)
            if rc is not None:
                ls = _parse_linear_rec_rhs(expr.left, fn_names, n_var)
                if ls is not None:
                    return ({k: rc * v for k, v in ls[0].items()}, rc * ls[1])
    return None


def _parse_tropical_rec_rhs(
    expr: Expr,
    fn_name: str,
    n_var: str,
) -> Optional[Tuple[str, Dict[int, int]]]:
    """Parse `min(f(n - d1) + c1, f(n - d2) + c2, ...)` or `max(...)` or ternary `a < b ? a : b`."""

    def _parse_term(e: Expr) -> Optional[Tuple[int, int]]:
        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and e.callee.name == fn_name:
            if len(e.args) == 1:
                lag = _is_n_minus_const(e.args[0], n_var)
                if lag is not None and 1 <= lag <= MAX_COMPANION_ORDER:
                    return (lag, 0)
            return None
        if isinstance(e, BinExpr) and e.op in ("+", "-"):
            rc = _const_int(e.right)
            if rc is not None:
                lt = _parse_term(e.left)
                if lt is not None:
                    return (lt[0], lt[1] + (rc if e.op == "+" else -rc))
            if e.op == "+":
                lc = _const_int(e.left)
                if lc is not None:
                    rt = _parse_term(e.right)
                    if rt is not None:
                        return (rt[0], rt[1] + lc)
        return None

    def _collect(e: Expr, expected_mode: Optional[str]) -> Optional[Tuple[str, List[Tuple[int, int]]]]:
        # Built-in `min(a, b)` or `max(a, b)`
        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and e.callee.name in ("min", "max"):
            if len(e.args) == 2:
                m = e.callee.name
                if expected_mode is not None and m != expected_mode:
                    return None
                t0 = _parse_term(e.args[0])
                t1 = _parse_term(e.args[1])
                if t0 is not None and t1 is not None:
                    return (m, [t0, t1])
                items: List[Tuple[int, int]] = []
                for arg in e.args:
                    t = _parse_term(arg)
                    if t is not None:
                        items.append(t)
                    else:
                        sub = _collect(arg, m)
                        if sub is None:
                            return None
                        items.extend(sub[1])
                return (m, items)
        # Ternary `a < b ? a : b` or `a <= b ? a : b` (from `if a < b { return a }; return b`)
        if isinstance(e, TernaryExpr) and isinstance(e.cond, BinExpr) and e.cond.op in ("<", "<=", ">", ">="):
            if e.cond.left == e.then_expr and e.cond.right == e.else_expr:
                m = "min" if e.cond.op in ("<", "<=") else "max"
                if expected_mode is not None and m != expected_mode:
                    return None
                t0 = _parse_term(e.then_expr)
                t1 = _parse_term(e.else_expr)
                if t0 is not None and t1 is not None:
                    return (m, [t0, t1])
            if e.cond.right == e.then_expr and e.cond.left == e.else_expr:
                m = "max" if e.cond.op in ("<", "<=") else "min"
                if expected_mode is not None and m != expected_mode:
                    return None
                t0 = _parse_term(e.then_expr)
                t1 = _parse_term(e.else_expr)
                if t0 is not None and t1 is not None:
                    return (m, [t0, t1])
        return None

    res = _collect(expr, None)
    if res is None:
        return None
    mode, pairs = res
    weights: Dict[int, int] = {}
    for lag, w in pairs:
        if lag not in weights:
            weights[lag] = w
        else:
            weights[lag] = min(weights[lag], w) if mode == "min" else max(weights[lag], w)
    return (mode, weights)


def _eval_base_expr_int(expr: Expr, n_var: str, n_val: int) -> Optional[int]:
    if isinstance(expr, IdentExpr) and expr.name == n_var:
        return n_val
    ci = _const_int(expr)
    if ci is not None:
        return ci
    if isinstance(expr, UnaryExpr):
        v = _eval_base_expr_int(expr.operand, n_var, n_val)
        if v is None:
            return None
        return -v if expr.op == "-" else (v if expr.op == "+" else None)
    if isinstance(expr, BinExpr):
        lv = _eval_base_expr_int(expr.left, n_var, n_val)
        rv = _eval_base_expr_int(expr.right, n_var, n_val)
        if lv is None or rv is None:
            return None
        if expr.op == "+":
            return lv + rv
        if expr.op == "-":
            return lv - rv
        if expr.op == "*":
            return lv * rv
    return None


def _emit_guard_c_return(
    cond: Tuple[str, int],
    val_expr: Expr,
    n_var: str,
    n_c: str,
    n_unsigned: bool,
    ret_ty: Type,
) -> Optional[str]:
    op, k = cond
    if n_unsigned and k < 0:
        return None
    ret_unsigned = is_unsigned_int_type(ret_ty)
    k_c = f"UINT64_C({k})" if n_unsigned else _format_c_i64(k)
    if isinstance(val_expr, IdentExpr) and val_expr.name == n_var:
        v_c = f"(uint64_t){n_c}" if ret_unsigned and not n_unsigned else (f"(int64_t){n_c}" if not ret_unsigned and n_unsigned else n_c)
    else:
        ci = _const_int(val_expr)
        if ci is None:
            return None
        v_c = _format_c_u64(ci) if ret_unsigned else _format_c_i64(ci)
    if n_unsigned and op == "<=" and k == 0:
        return f"if ({n_c} == UINT64_C(0)) {{ return {v_c}; }}"
    return f"if ({n_c} {op} {k_c}) {{ return {v_c}; }}"


def _analyze_scalar_1arg_recursion(
    fdef: FnDef,
    param_c_names: Sequence[str],
    param_types: Sequence[Type],
    ret_ty: Type,
    program_fns: Dict[str, FnDef],
    tce_ctx: Optional[Dict[str, Any]],
) -> Optional[ApaPlan]:
    if len(fdef.params) != 1 or not _is_i64_or_u64(param_types[0]) or not _is_i64_or_u64(ret_ty):
        return None
    n_var = fdef.params[0].name
    n_c = param_c_names[0]
    n_unsigned = is_unsigned_int_type(param_types[0])
    parsed = _inline_local_lets(fdef.body.stmts, fdef.body.tail_expr)
    if parsed is None:
        return None
    raw_guards, rec_expr = parsed
    if not raw_guards:
        return None

    guards: List[Tuple[Tuple[str, int], Expr]] = []
    for g_cond, g_val in raw_guards:
        mc = _match_base_cond(g_cond, n_var)
        if mc is None:
            return None
        guards.append((mc, g_val))

    # Determine contiguous base coverage up to `base_hi`
    # Evaluate base values for small integer keys
    def _eval_guards(k_val: int) -> Optional[int]:
        for (op, bound), v_expr in guards:
            if (op == "<=" and k_val <= bound) or (op == "==" and k_val == bound):
                return _eval_base_expr_int(v_expr, n_var, k_val)
        return None

    # --- 1a: Polynomial accumulator recursion `f(n) = P(n) + f(n - 1)` (deg <= 3) ---
    if len(guards) == 1 and guards[0][0][0] in ("<=", "=="):
        base_n = guards[0][0][1]
        base_v = _const_int(guards[0][1])
        if base_v is not None and isinstance(rec_expr, BinExpr) and rec_expr.op == "+":
            poly_expr: Optional[Expr] = None
            if (
                isinstance(rec_expr.right, CallExpr)
                and isinstance(rec_expr.right.callee, IdentExpr)
                and rec_expr.right.callee.name == fdef.name
                and len(rec_expr.right.args) == 1
                and _is_n_minus_const(rec_expr.right.args[0], n_var) == 1
            ):
                poly_expr = rec_expr.left
            elif (
                isinstance(rec_expr.left, CallExpr)
                and isinstance(rec_expr.left.callee, IdentExpr)
                and rec_expr.left.callee.name == fdef.name
                and len(rec_expr.left.args) == 1
                and _is_n_minus_const(rec_expr.left.args[0], n_var) == 1
            ):
                poly_expr = rec_expr.right
            if poly_expr is not None:
                p_coeffs = _parse_univariate_poly(poly_expr, n_var, max_deg=3)
                if p_coeffs is not None:
                    deg = len(p_coeffs) - 1
                    # Preserve Wave 5 expression-bodied degree-1 TRMC (`sum_trmc_expr`)
                    if (
                        tce_ctx is not None
                        and tce_ctx.get("mode") == "trmc"
                        and tce_ctx.get("op") == "+"
                        and deg <= 1
                        and not _block_has_return_stmt(fdef.body)
                    ):
                        return None
                    # Build exact unipotent matrix M on state [S, k^deg, ..., k, 1]
                    # Step from k -> k + 1 adds P(k + 1) to S
                    # Compute P(k + 1) polynomial in k
                    pk1: Poly = {}
                    k_plus_1 = poly_add(poly_var("k"), poly_const(1))
                    for r, cr in enumerate(p_coeffs):
                        if cr != 0:
                            pk1 = poly_add(pk1, poly_scale(poly_pow(k_plus_1, r), cr))
                    dim = deg + 2
                    mat = [[0] * dim for _ in range(dim)]
                    # Row 0: S' = S + P(k + 1)
                    mat[0][0] = 1
                    for r in range(deg + 1):
                        col = 1 + (deg - r)
                        mon: Monomial = () if r == 0 else (("k", r),)
                        mat[0][col] = pk1.get(mon, 0)
                    # Rows 1..deg+1: (k+1)^r for r = deg..0
                    for r in range(deg, -1, -1):
                        row_i = 1 + (deg - r)
                        kr = poly_pow(k_plus_1, r)
                        for j in range(r + 1):
                            col = 1 + (deg - j)
                            mon_j: Monomial = () if j == 0 else (("k", j),)
                            mat[row_i][col] = kr.get(mon_j, 0)
                    v0 = [base_v] + [base_n ** r for r in range(deg, -1, -1)]
                    uni = unipotent_binomial_coeffs(mat, v0, out_row=0)
                    if uni is not None:
                        nilp_k, binom_coeffs = uni
                        base_val_c = _format_c_u64(base_v) if is_unsigned_int_type(ret_ty) else _format_c_i64(base_v)
                        body_lines = _emit_unipotent_c_body(
                            n_c=n_c,
                            n_unsigned=n_unsigned,
                            ret_ty=ret_ty,
                            base_n=base_n,
                            base_val_c=base_val_c,
                            coeffs=binom_coeffs,
                        )
                        cert = {
                            "kind": "unipotent_o1",
                            "complexity": "O(1)",
                            "witness_matrix": mat,
                            "nilpotent_index": nilp_k,
                            "domain": "Z/2^64Z",
                            "fn_name": fdef.name,
                            "details": {"degree": deg, "binom_coeffs": binom_coeffs, "base_n": base_n},
                        }
                        return ApaPlan(
                            kind="unipotent_o1",
                            complexity="O(1)",
                            cert=cert,
                            c_body_lines=body_lines,
                            required_helpers=frozenset({"binom_2p64"}),
                        )

    # --- 1c-ii: Tropical Semiring DP `min(f(n-d1)+c1, ...)` or `max(...)` ---
    trop = _parse_tropical_rec_rhs(rec_expr, fdef.name, n_var)
    if trop is not None and ret_ty == I64_TY:
        mode, weights = trop
        order = max(weights.keys())
        # Check we have contiguous base values for `base_hi - order + 1 .. base_hi`
        base_hi = max(b for (_, b), _ in guards)
        v0_vals: List[int] = []
        ok_base = True
        for lag in range(order):
            val = _eval_guards(base_hi - lag)
            if val is None:
                ok_base = False
                break
            v0_vals.append(val)
        if ok_base:
            mat_t: List[List[Optional[int]]] = [[None] * order for _ in range(order)]
            for lag, w in weights.items():
                mat_t[0][lag - 1] = w
            for r in range(1, order):
                mat_t[r][r - 1] = 0
            guard_lines: List[str] = []
            for cond, v_expr in guards:
                gl = _emit_guard_c_return(cond, v_expr, n_var, n_c, n_unsigned, ret_ty)
                if gl is None:
                    ok_base = False
                    break
                guard_lines.append(gl)
            if ok_base:
                # For signed `i64` recursion, require a `<` / `<=` guard covering negative `n`
                if not n_unsigned and not any(op in ("<", "<=") for (op, _), _ in guards):
                    ok_base = False
            if ok_base:
                steps_expr = (
                    f"{n_c} - UINT64_C({base_hi})"
                    if n_unsigned
                    else f"(uint64_t){n_c} - (uint64_t){_format_c_i64(base_hi)}"
                )
                body_lines = _emit_trop_mat_pow_c_body(
                    steps_expr=steps_expr,
                    prefix_lines=guard_lines,
                    mat=mat_t,
                    v0_vals=v0_vals,
                    mode=mode,
                )
                witness_json = [["INF" if x is None else x for x in row] for row in mat_t]
                cert = {
                    "kind": "tropical_matrix_log",
                    "complexity": "O(log n)",
                    "witness_matrix": witness_json,
                    "nilpotent_index": 0,
                    "domain": "tropical_min_plus" if mode == "min" else "tropical_max_plus",
                    "fn_name": fdef.name,
                    "details": {"semiring": mode, "order": order, "base_hi": base_hi},
                }
                return ApaPlan(
                    kind="tropical_matrix_log",
                    complexity="O(log n)",
                    cert=cert,
                    c_body_lines=body_lines,
                    required_helpers=frozenset({"trop_min" if mode == "min" else "trop_max"}),
                )

    # --- 1c-i: Standard Semiring `(+, *)` Linear Recurrence (including `% MOD` & mutual recursion) ---
    modulus: Optional[int] = None
    lin_expr = rec_expr
    if isinstance(rec_expr, BinExpr) and rec_expr.op == "%":
        cm = _const_int(rec_expr.right)
        if cm is not None and cm >= 2:
            modulus = cm
            lin_expr = rec_expr.left

    # First try self-only linear recurrence
    lin = _parse_linear_rec_rhs(lin_expr, {fdef.name}, n_var)
    if lin is not None and lin[0]:
        terms, const_term = lin
        order = max(lag for _, lag in terms.keys())
        base_hi = max(b for (_, b), _ in guards)
        v0_vals_lin: List[int] = []
        ok_base = True
        for lag in range(order):
            val = _eval_guards(base_hi - lag)
            if val is None:
                ok_base = False
                break
            v0_vals_lin.append(val)
        if ok_base:
            has_const = const_term != 0
            dim = order + (1 if has_const else 0)
            mat_l = [[0] * dim for _ in range(dim)]
            for (_, lag), coeff in terms.items():
                mat_l[0][lag - 1] = coeff
            if has_const:
                mat_l[0][order] = const_term
            for r in range(1, order):
                mat_l[r][r - 1] = 1
            if has_const:
                mat_l[order][order] = 1
                v0_vals_lin.append(1)

            guard_lines = []
            for cond, v_expr in guards:
                gl = _emit_guard_c_return(cond, v_expr, n_var, n_c, n_unsigned, ret_ty)
                if gl is None:
                    ok_base = False
                    break
                guard_lines.append(gl)
            if ok_base:
                # For signed `i64` recursion, require a `<` / `<=` guard covering negative `n`
                if not n_unsigned and not any(op in ("<", "<=") for (op, _), _ in guards):
                    ok_base = False
                # For signed `i64` `%`, C truncates toward 0 while APA reduces in `[0, mod-1]`; require non-negative matrix & base
                if (
                    ok_base
                    and modulus is not None
                    and not is_unsigned_int_type(ret_ty)
                    and (any(v < 0 for v in v0_vals_lin) or any(c < 0 for row in mat_l for c in row))
                ):
                    ok_base = False
            if ok_base:
                # Check if unipotent (and no runtime modulus)
                if modulus is None:
                    uni = unipotent_binomial_coeffs(mat_l, v0_vals_lin, out_row=0)
                    if uni is not None and len(guards) == 1 and guards[0][0][0] == "<=":
                        nilp_k, binom_coeffs = uni
                        base_v0 = _eval_guards(base_hi)
                        assert base_v0 is not None
                        base_val_c = _format_c_u64(base_v0) if is_unsigned_int_type(ret_ty) else _format_c_i64(base_v0)
                        body_lines = _emit_unipotent_c_body(
                            n_c=n_c,
                            n_unsigned=n_unsigned,
                            ret_ty=ret_ty,
                            base_n=base_hi,
                            base_val_c=base_val_c,
                            coeffs=binom_coeffs,
                        )
                        cert = {
                            "kind": "unipotent_o1",
                            "complexity": "O(1)",
                            "witness_matrix": mat_l,
                            "nilpotent_index": nilp_k,
                            "domain": "Z/2^64Z",
                            "fn_name": fdef.name,
                            "details": {"order": order, "binom_coeffs": binom_coeffs},
                        }
                        return ApaPlan(
                            kind="unipotent_o1",
                            complexity="O(1)",
                            cert=cert,
                            c_body_lines=body_lines,
                            required_helpers=frozenset({"binom_2p64"}),
                        )

                steps_expr = (
                    f"{n_c} - UINT64_C({base_hi})"
                    if n_unsigned
                    else f"(uint64_t){n_c} - (uint64_t){_format_c_i64(base_hi)}"
                )
                v0_c = [
                    _format_c_u64(v % modulus if modulus is not None else v)
                    for v in v0_vals_lin
                ]
                body_lines = _emit_mat_pow_u64_c_body(
                    steps_expr=steps_expr,
                    prefix_lines=guard_lines,
                    mat=mat_l,
                    v0_c_exprs=v0_c,
                    out_row=0,
                    ret_ty=ret_ty,
                    kind_comment="Class 1c linear_matrix_log: M^n -> O(log n)",
                    modulus=modulus,
                )
                cert = {
                    "kind": "linear_matrix_log",
                    "complexity": "O(log n)",
                    "witness_matrix": mat_l,
                    "nilpotent_index": 0,
                    "domain": f"Z/{modulus}Z" if modulus is not None else "Z/2^64Z",
                    "fn_name": fdef.name,
                    "details": {"order": order, "base_hi": base_hi, "modulus": modulus},
                }
                req = frozenset({"mat_pow_mod"}) if modulus is not None else frozenset()
                return ApaPlan(
                    kind="linear_matrix_log",
                    complexity="O(log n)",
                    cert=cert,
                    c_body_lines=body_lines,
                    required_helpers=req,
                )

    # Try mutual linear recursion across `program_fns` (order-1 coupled system `f(n-1), g(n-1), ...`)
    if modulus is None and len(program_fns) > 1:
        peer_names = set(program_fns.keys())
        lin_mut = _parse_linear_rec_rhs(lin_expr, peer_names, n_var)
        if lin_mut is not None and lin_mut[0]:
            called_peers = sorted({fn_nm for fn_nm, _ in lin_mut[0].keys()})
            if any(nm != fdef.name for nm in called_peers) and all(lag == 1 for _, lag in lin_mut[0].keys()):
                # Closure of mutually recursive order-1 functions with identical base_n
                sys_fns: List[str] = [fdef.name]
                sys_set: Set[str] = {fdef.name}
                sys_terms: Dict[str, Tuple[Dict[str, int], int, int]] = {}
                base_n_common = guards[0][0][1] if len(guards) == 1 and guards[0][0][0] in ("<=", "==") else None
                if base_n_common is not None:
                    q_idx = 0
                    valid_sys = True
                    while q_idx < len(sys_fns):
                        cur_name = sys_fns[q_idx]
                        q_idx += 1
                        cur_fd = program_fns.get(cur_name)
                        if cur_fd is None or len(cur_fd.params) != 1:
                            valid_sys = False
                            break
                        cn_var = cur_fd.params[0].name
                        cparsed = _inline_local_lets(cur_fd.body.stmts, cur_fd.body.tail_expr)
                        if cparsed is None or len(cparsed[0]) != 1:
                            valid_sys = False
                            break
                        cmc = _match_base_cond(cparsed[0][0][0], cn_var)
                        cbv = _const_int(cparsed[0][0][1])
                        if cmc is None or cmc[1] != base_n_common or cbv is None:
                            valid_sys = False
                            break
                        clin = _parse_linear_rec_rhs(cparsed[1], peer_names, cn_var)
                        if clin is None or not clin[0] or any(lag != 1 for _, lag in clin[0].keys()):
                            valid_sys = False
                            break
                        row_map: Dict[str, int] = {}
                        for (callee_nm, _), cval in clin[0].items():
                            row_map[callee_nm] = row_map.get(callee_nm, 0) + cval
                            if callee_nm not in sys_set:
                                sys_set.add(callee_nm)
                                sys_fns.append(callee_nm)
                        if len(sys_fns) > MAX_COMPANION_ORDER:
                            valid_sys = False
                            break
                        sys_terms[cur_name] = (row_map, clin[1], cbv)
                    if valid_sys:
                        has_const = any(sys_terms[nm][1] != 0 for nm in sys_fns)
                        m_dim = len(sys_fns) + (1 if has_const else 0)
                        idx_of = {nm: i for i, nm in enumerate(sys_fns)}
                        mat_m = [[0] * m_dim for _ in range(m_dim)]
                        v0_m: List[int] = []
                        for i, nm in enumerate(sys_fns):
                            rmap, c_term, bv = sys_terms[nm]
                            for callee_nm, coeff in rmap.items():
                                mat_m[i][idx_of[callee_nm]] = coeff
                            if has_const:
                                mat_m[i][len(sys_fns)] = c_term
                            v0_m.append(bv)
                        if has_const:
                            mat_m[len(sys_fns)][len(sys_fns)] = 1
                            v0_m.append(1)
                        gl = _emit_guard_c_return(guards[0][0], guards[0][1], n_var, n_c, n_unsigned, ret_ty)
                        if gl is not None:
                            steps_expr = (
                                f"{n_c} - UINT64_C({base_n_common})"
                                if n_unsigned
                                else f"(uint64_t){n_c} - (uint64_t){_format_c_i64(base_n_common)}"
                            )
                            body_lines = _emit_mat_pow_u64_c_body(
                                steps_expr=steps_expr,
                                prefix_lines=[gl],
                                mat=mat_m,
                                v0_c_exprs=[_format_c_u64(v) for v in v0_m],
                                out_row=0,
                                ret_ty=ret_ty,
                                kind_comment=f"Class 1c mutual linear_matrix_log ({','.join(sys_fns)}) -> O(log n)",
                            )
                            cert = {
                                "kind": "linear_matrix_log",
                                "complexity": "O(log n)",
                                "witness_matrix": mat_m,
                                "nilpotent_index": 0,
                                "domain": "Z/2^64Z",
                                "fn_name": fdef.name,
                                "details": {"mutual_fns": sys_fns, "base_n": base_n_common},
                            }
                            return ApaPlan(
                                kind="linear_matrix_log",
                                complexity="O(log n)",
                                cert=cert,
                                c_body_lines=body_lines,
                                required_helpers=frozenset(),
                            )

    return None


def _analyze_multiarg_tail_recursion(
    fdef: FnDef,
    param_c_names: Sequence[str],
    param_types: Sequence[Type],
    ret_ty: Type,
) -> Optional[ApaPlan]:
    """Recognize multi-arg recursive functions:
    - Chebyshev 2-adic `cheb_u64(x, n)` (tail or non-tail `y = f(x, n-1); y*y - 2`)
    - Chebyshev `F_p` `cheb_fp(x, n, p)`
    - Tail-recursive linear state machine `fib_tail(n, a, b)` or `sum_tail(n, acc)`
    - Tail-recursive `f64` Riccati `ric(x, n)`
    - Tail-recursive Rank-1 Two-Sided `(L, R, S)` `f(x, l, r, s, n)`
    """
    n_params = len(fdef.params)
    if n_params < 2:
        return None
    p_names = [p.name for p in fdef.params]
    c_map = {p.name: param_c_names[i] for i, p in enumerate(fdef.params)}

    parsed = _inline_local_lets(fdef.body.stmts, fdef.body.tail_expr)
    if parsed is None:
        return None
    raw_guards, rec_expr = parsed
    if len(raw_guards) != 1:
        return None

    # Find which parameter is the countdown counter `n`
    n_idx: Optional[int] = None
    base_cond: Optional[Tuple[str, int]] = None
    for idx, pname in enumerate(p_names):
        if not _is_i64_or_u64(param_types[idx]):
            continue
        mc = _match_base_cond(raw_guards[0][0], pname)
        if mc is not None and mc[0] in ("<=", "=="):
            n_idx = idx
            base_cond = mc
            break
    if n_idx is None or base_cond is None:
        return None

    n_var = p_names[n_idx]
    n_c = param_c_names[n_idx]
    n_unsigned = is_unsigned_int_type(param_types[n_idx])
    base_n = base_cond[1]
    base_ret_expr = raw_guards[0][1]

    # Case A: Non-tail Chebyshev `y := f(x, n - 1); return y*y - 2` (or `% p`)
    if isinstance(base_ret_expr, IdentExpr) and base_ret_expr.name in p_names and base_ret_expr.name != n_var:
        x_var = base_ret_expr.name
        x_idx = p_names.index(x_var)
        x_c = param_c_names[x_idx]

        # Check non-tail recursive call `f(x, n - 1[, p])` inside `rec_expr`
        # Substitute `f(x, n - 1[, p])` -> IdentExpr(x_var) to test Chebyshev step
        def _is_same_n_minus_1_call(e: Expr) -> bool:
            if not (isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and e.callee.name == fdef.name):
                return False
            if len(e.args) != n_params:
                return False
            for j, arg in enumerate(e.args):
                if j == n_idx:
                    if _is_n_minus_const(arg, n_var) != 1:
                        return False
                else:
                    if not (isinstance(arg, IdentExpr) and arg.name == p_names[j]):
                        return False
            return True

        rec_sentinel = "__zc_apa_rec__"

        def _replace_self_call(e: Expr) -> Tuple[Expr, bool]:
            if _is_same_n_minus_1_call(e):
                return (IdentExpr(name=rec_sentinel, span=e.span), True)
            if isinstance(e, BinExpr):
                nl, fl = _replace_self_call(e.left)
                nr, fr = _replace_self_call(e.right)
                return (BinExpr(op=e.op, left=nl, right=nr, span=e.span), fl or fr)
            return (e, False)

        replaced, found_nontail = _replace_self_call(rec_expr)
        if found_nontail and base_n == 0 and (n_unsigned or base_cond[0] in ("<", "<=")):
            p_var = [pn for i, pn in enumerate(p_names) if i not in (n_idx, x_idx)]
            if len(p_var) == 0 and _is_i64_or_u64(param_types[x_idx]) and _is_i64_or_u64(ret_ty):
                if _match_cheb_2adic_step(replaced, rec_sentinel):
                    return _build_cheb_2adic_plan(fdef.name, x_c, n_c, n_unsigned, ret_ty)
                fp_m = _match_cheb_fp_step(replaced, rec_sentinel, None)
                if fp_m is not None and fp_m[0] is not None:
                    return _build_cheb_fp_plan(fdef.name, x_c, n_c, n_unsigned, f"UINT64_C({fp_m[0]})", fp_m[0], ret_ty)
            if len(p_var) == 1 and _is_i64_or_u64(param_types[x_idx]) and _is_i64_or_u64(ret_ty):
                p_nm = p_var[0]
                fp_m = _match_cheb_fp_step(replaced, rec_sentinel, p_nm)
                if fp_m is not None and fp_m[1]:
                    return _build_cheb_fp_plan(fdef.name, x_c, n_c, n_unsigned, f"(uint64_t){c_map[p_nm]}", None, ret_ty)

    # Case B: Tail recursive call `return f(arg_0, ..., arg_{k-1})` with `arg[n_idx] == n - 1`
    if not (isinstance(rec_expr, CallExpr) and isinstance(rec_expr.callee, IdentExpr) and rec_expr.callee.name == fdef.name):
        return None
    if len(rec_expr.args) != n_params:
        return None
    if _is_n_minus_const(rec_expr.args[n_idx], n_var) != 1:
        return None

    # Base return must be one of the state parameters
    if not (isinstance(base_ret_expr, IdentExpr) and base_ret_expr.name in p_names and base_ret_expr.name != n_var):
        return None
    out_var = base_ret_expr.name
    out_idx = p_names.index(out_var)

    # Check 1b-i: 2-adic Chebyshev tail `cheb(x, n) -> cheb(x*x - 2, n - 1)`
    if n_params == 2 and base_n == 0 and (n_unsigned or base_cond[0] in ("<", "<=")) and _is_i64_or_u64(param_types[out_idx]) and _is_i64_or_u64(ret_ty):
        if _match_cheb_2adic_step(rec_expr.args[out_idx], out_var):
            return _build_cheb_2adic_plan(fdef.name, param_c_names[out_idx], n_c, n_unsigned, ret_ty)
        fp_m = _match_cheb_fp_step(rec_expr.args[out_idx], out_var, None)
        if fp_m is not None and fp_m[0] is not None:
            return _build_cheb_fp_plan(
                fdef.name, param_c_names[out_idx], n_c, n_unsigned, f"UINT64_C({fp_m[0]})", fp_m[0], ret_ty
            )

    # Check 1b-ii: F_p Chebyshev tail `cheb_fp(x, n, p) -> cheb_fp((x*x + p - 2) % p, n - 1, p)`
    if n_params == 3 and base_n == 0 and (n_unsigned or base_cond[0] in ("<", "<=")) and _is_i64_or_u64(param_types[out_idx]) and _is_i64_or_u64(ret_ty):
        other_idxs = [i for i in range(n_params) if i not in (n_idx, out_idx)]
        p_idx = other_idxs[0]
        p_nm = p_names[p_idx]
        if (
            _is_i64_or_u64(param_types[p_idx])
            and isinstance(rec_expr.args[p_idx], IdentExpr)
            and rec_expr.args[p_idx].name == p_nm
        ):
            fp_m = _match_cheb_fp_step(rec_expr.args[out_idx], out_var, p_nm)
            if fp_m is not None and fp_m[1]:
                return _build_cheb_fp_plan(
                    fdef.name,
                    param_c_names[out_idx],
                    n_c,
                    n_unsigned,
                    f"(uint64_t){param_c_names[p_idx]}",
                    None,
                    ret_ty,
                )

    # Check 1d-ii: Renormalized `f64` Riccati tail `ric(x, n) -> ric((a*x+b)/(c*x+d), n - 1)`
    if n_params == 2 and base_n == 0 and param_types[out_idx] == F64_TY and ret_ty == F64_TY:
        step_e = rec_expr.args[out_idx]
        if isinstance(step_e, BinExpr) and step_e.op == "/":
            num_aff = _parse_affine_rational(step_e.left, out_var)
            den_aff = _parse_affine_rational(step_e.right, out_var)
            if num_aff is not None and den_aff is not None:
                a_q, b_q = num_aff
                c_q, d_q = den_aff
                if c_q != 0 or d_q != 0:
                    return _build_riccati_f64_plan(
                        fdef.name, param_c_names[out_idx], n_c, n_unsigned, a_q, b_q, c_q, d_q
                    )

    # Check 1e: Rank-1 Two-Sided `(L, R, S)` tail `f(x, l, r, s, n) -> f(l*x*r + s, l, r, s, n - 1)`
    if base_n == 0 and _is_i64_or_u64(param_types[out_idx]) and _is_i64_or_u64(ret_ty):
        inv_vars: Set[str] = set()
        all_other_invariant = True
        for j in range(n_params):
            if j in (n_idx, out_idx):
                continue
            if (
                _is_i64_or_u64(param_types[j])
                and isinstance(rec_expr.args[j], IdentExpr)
                and rec_expr.args[j].name == p_names[j]
            ):
                inv_vars.add(p_names[j])
            else:
                all_other_invariant = False
                break
        if all_other_invariant:
            ts = _match_twosided_step(rec_expr.args[out_idx], out_var, inv_vars, c_map)
            if ts is not None:
                return _build_twosided_plan(
                    fdef.name, param_c_names[out_idx], ts[0], ts[1], ts[2], n_c, n_unsigned, ret_ty
                )

    # Check 1a / 1c-i / 1d-i: General polynomial/linear tail-recursive state machine
    if all(_is_i64_or_u64(t) for t in param_types) and _is_i64_or_u64(ret_ty):
        # State variables are all params EXCEPT `n_var` (Wait: `sum_tail(n, acc)` uses `n` in `acc + n`!)
        # Model countdown `n` as a state variable `n' = n - 1`!
        all_vars = list(p_names)
        updates: Dict[str, Poly] = {}
        ok_poly = True
        for j, pname in enumerate(all_vars):
            p_rhs = _parse_poly_expr(rec_expr.args[j], set(all_vars))
            if p_rhs is None:
                ok_poly = False
                break
            updates[pname] = p_rhs
        if ok_poly:
            carl = lift_carleman_system(all_vars, updates)
            if carl is not None:
                mat_c = [list(r) for r in carl.matrix]
                # Build v0 expressions in C11 for each basis monomial
                v0_c: List[str] = []
                for mon in carl.basis:
                    if not mon:
                        v0_c.append("UINT64_C(1)")
                    else:
                        factors: List[str] = []
                        for vname, exp in mon:
                            vc = f"(uint64_t){c_map[vname]}"
                            factors.extend([vc] * exp)
                        v0_c.append(" * ".join(factors))
                out_row = carl.basis.index(((out_var, 1),))
                guard_c = (
                    f"if ({n_c} == UINT64_C(0)) {{ return {param_c_names[out_idx]}; }}"
                    if (n_unsigned and base_n == 0)
                    else f"if ({n_c} <= {_format_c_u64(base_n) if n_unsigned else _format_c_i64(base_n)}) {{ return {param_c_names[out_idx]}; }}"
                )
                steps_c = (
                    f"{n_c} - UINT64_C({base_n})"
                    if n_unsigned
                    else f"(uint64_t){n_c} - (uint64_t){_format_c_i64(base_n)}"
                )
                if carl.nilp_index > 0 and not carl.is_strictly_nonlinear:
                    # Symbolic `(I + N)^n * v0`! Wait: v0 depends on runtime params, so compute
                    # `sum_{j < k} C(steps, j) * ((N^j)[out_row] . v0)` in O(1)!
                    dim = len(mat_c)
                    n_mat = [[mat_c[i][j] - (1 if i == j else 0) for j in range(dim)] for i in range(dim)]
                    # Row vector `row_j = e_{out_row}^T * N^j`
                    cur_row = [1 if j == out_row else 0 for j in range(dim)]
                    lines: List[str] = [
                        f"/* [ZC APA] Class 1a unipotent_o1 (tail-rec): (I + N)^n -> O(1) (k={carl.nilp_index}) */",
                        guard_c,
                        f"uint64_t zc_apa_steps = {steps_c};",
                        f"uint64_t zc_apa_v0[{dim}] = {{ " + ", ".join(v0_c) + " };",
                        "uint64_t zc_apa_acc = UINT64_C(0);",
                    ]
                    for j in range(carl.nilp_index):
                        terms_j: List[str] = []
                        for col_i, cval in enumerate(cur_row):
                            if cval == 0:
                                continue
                            if cval == 1:
                                terms_j.append(f"zc_apa_v0[{col_i}]")
                            else:
                                terms_j.append(f"{_format_c_u64(cval)} * zc_apa_v0[{col_i}]")
                        if terms_j:
                            dot_expr = " + ".join(terms_j)
                            if j == 0:
                                lines.append(f"zc_apa_acc += ({dot_expr});")
                            else:
                                lines.append(
                                    f"zc_apa_acc += ({dot_expr}) * zc_apa_binom_mod_2p64(zc_apa_steps, {j}u);"
                                )
                        # Next row: cur_row = cur_row * n_mat
                        cur_row = [sum(cur_row[r] * n_mat[r][c] for r in range(dim)) for c in range(dim)]
                    lines.append("return zc_apa_acc;" if is_unsigned_int_type(ret_ty) else "return (int64_t)zc_apa_acc;")
                    cert = {
                        "kind": "unipotent_o1",
                        "complexity": "O(1)",
                        "witness_matrix": mat_c,
                        "nilpotent_index": carl.nilp_index,
                        "domain": "Z/2^64Z",
                        "fn_name": fdef.name,
                        "details": {"basis": [list(m) for m in carl.basis]},
                    }
                    return ApaPlan(
                        kind="unipotent_o1",
                        complexity="O(1)",
                        cert=cert,
                        c_body_lines=tuple(lines),
                        required_helpers=frozenset({"binom_2p64"}),
                    )

                kind_name = "carleman_dag_log" if carl.is_strictly_nonlinear else "linear_matrix_log"
                body_lines = _emit_mat_pow_u64_c_body(
                    steps_expr=steps_c,
                    prefix_lines=[guard_c],
                    mat=mat_c,
                    v0_c_exprs=v0_c,
                    out_row=out_row,
                    ret_ty=ret_ty,
                    kind_comment=f"Class {'1d carleman_dag_log' if carl.is_strictly_nonlinear else '1c linear_matrix_log'} -> O(log n)",
                )
                cert = {
                    "kind": kind_name,
                    "complexity": "O(log n)",
                    "witness_matrix": mat_c,
                    "nilpotent_index": carl.nilp_index,
                    "domain": "Z/2^64Z",
                    "fn_name": fdef.name,
                    "details": {"basis": [list(m) for m in carl.basis]},
                }
                return ApaPlan(
                    kind=kind_name,
                    complexity="O(log n)",
                    cert=cert,
                    c_body_lines=body_lines,
                    required_helpers=frozenset(),
                )

    return None


def _build_cheb_2adic_plan(
    fn_name: str,
    x_c: str,
    n_c: str,
    n_unsigned: bool,
    ret_ty: Type,
) -> ApaPlan:
    ret_unsigned = is_unsigned_int_type(ret_ty)
    lines: List[str] = [
        "/* [ZC APA] Class 1b chebyshev_2adic_o1: Hensel collapse mod 2^64 (n >= 63 -> 2 instructions) */",
    ]
    if n_unsigned:
        lines.append(f"if ({n_c} >= UINT64_C(63)) {{")
        lines.append(
            f"    uint64_t zc_apa_fix = (((uint64_t){x_c} & UINT64_C(1)) != UINT64_C(0)) ? UINT64_MAX : UINT64_C(2);"
        )
        lines.append("    return zc_apa_fix;" if ret_unsigned else "    return (int64_t)zc_apa_fix;")
        lines.append("}")
        lines.append(f"uint64_t zc_apa_n = {n_c};")
    else:
        lines.append(f"if ({n_c} <= INT64_C(0)) {{ return {x_c}; }}")
        lines.append(f"if ((uint64_t){n_c} >= UINT64_C(63)) {{")
        lines.append(
            f"    uint64_t zc_apa_fix = (((uint64_t){x_c} & UINT64_C(1)) != UINT64_C(0)) ? UINT64_MAX : UINT64_C(2);"
        )
        lines.append("    return zc_apa_fix;" if ret_unsigned else "    return (int64_t)zc_apa_fix;")
        lines.append("}")
        lines.append(f"uint64_t zc_apa_n = (uint64_t){n_c};")
    lines.append(f"uint64_t zc_apa_x = (uint64_t){x_c};")
    lines.append("for (uint64_t zc_apa_i = UINT64_C(0); zc_apa_i < zc_apa_n; ++zc_apa_i) {")
    lines.append("    zc_apa_x = zc_apa_x * zc_apa_x - UINT64_C(2);")
    lines.append("}")
    lines.append("return zc_apa_x;" if ret_unsigned else "return (int64_t)zc_apa_x;")
    cert = {
        "kind": "chebyshev_2adic_o1",
        "complexity": "O(1)",
        "witness_matrix": [[2, -1], [1, 0]],
        "nilpotent_index": 0,
        "domain": "Z/2^64Z",
        "fn_name": fn_name,
        "details": {"hensel_threshold": 63, "even_limit": 2, "odd_limit": MASK64},
    }
    return ApaPlan(
        kind="chebyshev_2adic_o1",
        complexity="O(1)",
        cert=cert,
        c_body_lines=tuple(lines),
        required_helpers=frozenset(),
    )


def _build_cheb_fp_plan(
    fn_name: str,
    x_c: str,
    n_c: str,
    n_unsigned: bool,
    p_c: str,
    const_p: Optional[int],
    ret_ty: Type,
) -> ApaPlan:
    ret_unsigned = is_unsigned_int_type(ret_ty)
    lines: List[str] = [
        "/* [ZC APA] Class 1b chebyshev_fp_log: SL_2(F_p) order reduction O(log n + log p) */",
    ]
    if not n_unsigned:
        lines.append(f"if ({n_c} <= INT64_C(0)) {{ return {x_c}; }}")
    n_u64 = n_c if n_unsigned else f"(uint64_t){n_c}"
    lines.append(f"uint64_t zc_apa_res = zc_apa_cheb_fp((uint64_t){x_c}, {n_u64}, {p_c});")
    lines.append("return zc_apa_res;" if ret_unsigned else "return (int64_t)zc_apa_res;")
    cert = {
        "kind": "chebyshev_fp_log",
        "complexity": "O(log n + log p)",
        "witness_matrix": [[1, -1], [1, 0]],
        "nilpotent_index": 0,
        "domain": "F_p",
        "fn_name": fn_name,
        "details": {"prime": const_p},
    }
    return ApaPlan(
        kind="chebyshev_fp_log",
        complexity="O(log n + log p)",
        cert=cert,
        c_body_lines=tuple(lines),
        required_helpers=frozenset({"cheb_fp"}),
    )


def _build_riccati_f64_plan(
    fn_name: str,
    x_c: str,
    n_c: str,
    n_unsigned: bool,
    a_q: Fraction,
    b_q: Fraction,
    c_q: Fraction,
    d_q: Fraction,
) -> ApaPlan:
    lines: List[str] = [
        "/* [ZC APA] Class 1d riccati_pgl2_log (renormalized f64): PGL_2 M^n -> O(log n) */",
    ]
    if not n_unsigned:
        lines.append(f"if ({n_c} <= INT64_C(0)) {{ return {x_c}; }}")
    n_u64 = n_c if n_unsigned else f"(uint64_t){n_c}"
    lines.append(
        f"return zc_apa_riccati_f64({x_c}, {_format_c_f64(a_q)}, {_format_c_f64(b_q)}, {_format_c_f64(c_q)}, {_format_c_f64(d_q)}, {n_u64});"
    )
    cert = {
        "kind": "riccati_pgl2_log",
        "complexity": "O(log n)",
        "witness_matrix": [[str(a_q), str(b_q)], [str(c_q), str(d_q)]],
        "nilpotent_index": 0,
        "domain": "f64_renorm",
        "fn_name": fn_name,
        "details": {"renormalized": True},
    }
    return ApaPlan(
        kind="riccati_pgl2_log",
        complexity="O(log n)",
        cert=cert,
        c_body_lines=tuple(lines),
        required_helpers=frozenset({"riccati_f64"}),
    )


def _build_twosided_plan(
    fn_name: str,
    x_c: str,
    l_c: str,
    r_c: str,
    s_c: str,
    n_c: str,
    n_unsigned: bool,
    ret_ty: Type,
) -> ApaPlan:
    ret_unsigned = is_unsigned_int_type(ret_ty)
    lines: List[str] = [
        "/* [ZC APA] Class 1e rank1_twosided_monoid: (L, R, S)^n -> O(log n) */",
    ]
    if not n_unsigned:
        lines.append(f"if ({n_c} <= INT64_C(0)) {{ return {x_c}; }}")
    n_u64 = n_c if n_unsigned else f"(uint64_t){n_c}"
    lines.append(
        f"uint64_t zc_apa_res = zc_apa_twosided_pow_apply_u64((uint64_t){x_c}, {l_c}, {r_c}, {s_c}, {n_u64});"
    )
    lines.append("return zc_apa_res;" if ret_unsigned else "return (int64_t)zc_apa_res;")
    cert = {
        "kind": "rank1_twosided_monoid",
        "complexity": "O(log n)",
        "witness_matrix": [[1, 1], [0, 1]],
        "nilpotent_index": 0,
        "domain": "monoid",
        "fn_name": fn_name,
        "details": {"monoid_op": "(L2*L1, R1*R2, L2*S1*R2 + S2)"},
    }
    return ApaPlan(
        kind="rank1_twosided_monoid",
        complexity="O(log n)",
        cert=cert,
        c_body_lines=tuple(lines),
        required_helpers=frozenset({"twosided_u64"}),
    )


# ============================================================================
# Iterative Loop Analyzer (`for i in lo..hi` / `while i < n`)
# ============================================================================


def _is_mod_pow_helper(fdef: Optional[FnDef]) -> bool:
    """Verify a helper `fn(base, exp, p)` implements binary modular exponentiation (for `F_p` inverse)."""
    if fdef is None or len(fdef.params) != 3:
        return False
    p_name = fdef.params[2].name
    has_while = False
    has_mod_p = False
    has_exp_halve = False
    has_odd_test = False
    has_mul_mod = False

    def _scan(node: object) -> None:
        nonlocal has_while, has_mod_p, has_exp_halve, has_odd_test, has_mul_mod
        if isinstance(node, WhileStmt):
            has_while = True
            _scan(node.cond)
            _scan(node.body)
        elif isinstance(node, Block):
            for st in node.stmts:
                _scan(st)
            if node.tail_expr is not None:
                _scan(node.tail_expr)
        elif isinstance(node, LetStmt):
            if node.init is not None:
                _scan(node.init)
        elif isinstance(node, AssignStmt):
            if node.op in (">>", ">>=") and _const_int(node.value) == 1:
                has_exp_halve = True
            elif node.op in ("/", "/=") and _const_int(node.value) == 2:
                has_exp_halve = True
            if node.value is not None:
                _scan(node.value)
        elif isinstance(node, IfExpr):
            _scan(node.cond)
            _scan(node.then_block)
            if node.else_branch is not None:
                _scan(node.else_branch)
        elif isinstance(node, ExprStmt):
            _scan(node.expr)
        elif isinstance(node, ReturnStmt) and node.value is not None:
            _scan(node.value)
        elif isinstance(node, BinExpr):
            if node.op == "%" and isinstance(node.right, IdentExpr) and node.right.name == p_name:
                has_mod_p = True
                if isinstance(node.left, BinExpr) and node.left.op == "*":
                    has_mul_mod = True
            if node.op == ">>" and _const_int(node.right) == 1:
                has_exp_halve = True
            if node.op == "/" and _const_int(node.right) == 2:
                has_exp_halve = True
            if (node.op == "&" and _const_int(node.right) == 1) or (node.op == "%" and _const_int(node.right) == 2):
                has_odd_test = True
            _scan(node.left)
            _scan(node.right)

    _scan(fdef.body)
    return has_while and has_mod_p and has_exp_halve and has_odd_test and has_mul_mod


def _is_odd_inv_helper(fdef: Optional[FnDef]) -> bool:
    """Verify a helper `fn(d)` implements Hensel Newton-Raphson `x = x * (2 - d * x)`."""
    if fdef is None or len(fdef.params) != 1:
        return False
    d_name = fdef.params[0].name
    newton_steps = 0
    for st in fdef.body.stmts:
        if isinstance(st, AssignStmt) and st.op is None and isinstance(st.target, IdentExpr):
            x_name = st.target.name
            val = st.value
            # Match `x * (2 - d * x)` or `x * (2 - x * d)`
            if isinstance(val, BinExpr) and val.op == "*":
                if isinstance(val.left, IdentExpr) and val.left.name == x_name:
                    rhs = val.right
                    if isinstance(rhs, BinExpr) and rhs.op == "-" and _const_int(rhs.left) == 2:
                        prod = rhs.right
                        if isinstance(prod, BinExpr) and prod.op == "*":
                            names = {
                                prod.left.name if isinstance(prod.left, IdentExpr) else "",
                                prod.right.name if isinstance(prod.right, IdentExpr) else "",
                            }
                            if names == {d_name, x_name}:
                                newton_steps += 1
    return newton_steps >= 5


def _desugar_assign_rhs(st: AssignStmt) -> Optional[Tuple[str, Expr]]:
    if not isinstance(st.target, IdentExpr):
        return None
    vname = st.target.name
    if st.op is None:
        return (vname, st.value)
    if st.op in ("+", "-", "*", "+=", "-=", "*="):
        op_char = st.op[0]
        return (
            vname,
            BinExpr(op=op_char, left=IdentExpr(name=vname, span=st.span), right=st.value, span=st.span),
        )
    return None


def _subst_ast_expr(ex: Expr, env: Dict[str, Expr]) -> Expr:
    if isinstance(ex, IdentExpr) and ex.name in env:
        return env[ex.name]
    if isinstance(ex, UnaryExpr):
        return UnaryExpr(op=ex.op, operand=_subst_ast_expr(ex.operand, env), span=ex.span)
    if isinstance(ex, BinExpr):
        return BinExpr(
            op=ex.op,
            left=_subst_ast_expr(ex.left, env),
            right=_subst_ast_expr(ex.right, env),
            span=ex.span,
        )
    if isinstance(ex, CallExpr):
        return CallExpr(
            callee=ex.callee,
            args=tuple(_subst_ast_expr(a, env) for a in ex.args),
            span=ex.span,
            turbofish_args=ex.turbofish_args,
        )
    return ex


def _analyze_iterative_loop_fn(
    fdef: FnDef,
    param_c_names: Sequence[str],
    param_types: Sequence[Type],
    ret_ty: Type,
    program_fns: Dict[str, FnDef],
) -> Optional[ApaPlan]:
    """Recognize clean single-loop functions:
      <init lets>
      for i in lo..hi { <updates> }  |  while i < n { <updates>; i += 1 }
      return <state_var>
    """
    stmts = fdef.body.stmts
    if len(stmts) < 2:
        return None

    # Last statement must be `return ident` (or tail_expr is ident)
    if fdef.body.tail_expr is not None:
        ret_ident = fdef.body.tail_expr
        body_stmts = list(stmts)
    elif isinstance(stmts[-1], ReturnStmt) and stmts[-1].value is not None:
        ret_ident = stmts[-1].value
        body_stmts = list(stmts[:-1])
    else:
        return None
    if not isinstance(ret_ident, IdentExpr):
        return None
    ret_var = ret_ident.name

    # Find the single loop statement right before return
    loop_stmt = body_stmts[-1]
    init_stmts = body_stmts[:-1]
    if not isinstance(loop_stmt, (ForStmt, WhileStmt)):
        return None

    p_names = [p.name for p in fdef.params]
    p_types = {p.name: param_types[i] for i, p in enumerate(fdef.params)}
    c_map = {p.name: param_c_names[i] for i, p in enumerate(fdef.params)}

    init_exprs: Dict[str, Expr] = {}
    for st in init_stmts:
        if isinstance(st, LetStmt) and isinstance(st.bind, IdentBind) and st.init is not None:
            init_exprs[st.bind.name] = st.init
        else:
            return None

    # Extract loop counter, initial counter, trip count parameter, and loop body statements
    loop_var: str
    loop_lo: int
    loop_hi_var: str
    loop_inclusive: bool
    loop_body_stmts: List[Stmt]

    if isinstance(loop_stmt, ForStmt):
        lo_val = _const_int(loop_stmt.start)
        if lo_val is None or not isinstance(loop_stmt.end, IdentExpr) or loop_stmt.end.name not in p_types:
            return None
        loop_var = loop_stmt.var
        loop_lo = lo_val
        loop_hi_var = loop_stmt.end.name
        loop_inclusive = loop_stmt.inclusive
        loop_body_stmts = list(loop_stmt.body.stmts)
        if loop_stmt.body.tail_expr is not None:
            return None
    else:
        # `while i < n { ...; i += 1 }` (with `i := 0` in init_exprs)
        if loop_stmt.cond_inits or loop_stmt.body.tail_expr is not None:
            return None
        cond = loop_stmt.cond
        if not (
            isinstance(cond, BinExpr)
            and cond.op in ("<", "<=")
            and isinstance(cond.left, IdentExpr)
            and isinstance(cond.right, IdentExpr)
            and cond.left.name in init_exprs
            and cond.right.name in p_types
        ):
            return None
        loop_var = cond.left.name
        lo_val = _const_int(init_exprs[loop_var])
        if lo_val is None:
            return None
        loop_lo = lo_val
        loop_hi_var = cond.right.name
        loop_inclusive = cond.op == "<="
        raw_body = list(loop_stmt.body.stmts)
        if not raw_body:
            return None
        # Last statement must increment loop_var by 1
        last_st = raw_body[-1]
        if not isinstance(last_st, AssignStmt):
            return None
        des = _desugar_assign_rhs(last_st)
        if des is None or des[0] != loop_var:
            return None
        inc_rhs = des[1]
        if not (
            isinstance(inc_rhs, BinExpr)
            and inc_rhs.op == "+"
            and (
                (isinstance(inc_rhs.left, IdentExpr) and inc_rhs.left.name == loop_var and _const_int(inc_rhs.right) == 1)
                or (isinstance(inc_rhs.right, IdentExpr) and inc_rhs.right.name == loop_var and _const_int(inc_rhs.left) == 1)
            )
        ):
            return None
        loop_body_stmts = raw_body[:-1]
        del init_exprs[loop_var]

    if not _is_i64_or_u64(p_types[loop_hi_var]):
        return None
    n_c = c_map[loop_hi_var]
    n_unsigned = is_unsigned_int_type(p_types[loop_hi_var])

    # Symbolically execute sequential lets & assignments inside loop body!
    state_vars = list(init_exprs.keys())
    if ret_var not in init_exprs:
        return None
    sym_env: Dict[str, Expr] = {v: IdentExpr(name=v, span=fdef.span) for v in state_vars}
    sym_env[loop_var] = IdentExpr(name=loop_var, span=fdef.span)

    for st in loop_body_stmts:
        if isinstance(st, LetStmt) and isinstance(st.bind, IdentBind) and st.init is not None:
            # Reject shadowing an outer state variable or loop variable inside the loop body
            if st.bind.name in init_exprs or st.bind.name == loop_var:
                return None
            sym_env[st.bind.name] = _subst_ast_expr(st.init, sym_env)
        elif isinstance(st, AssignStmt):
            des = _desugar_assign_rhs(st)
            if des is None or des[0] == loop_var:
                return None
            sym_env[des[0]] = _subst_ast_expr(des[1], sym_env)
        else:
            return None

    # Helper to emit init expression as C string (must be const or param or param % p)
    def _init_to_c(e: Expr, is_f64: bool = False) -> Optional[str]:
        if is_f64:
            cf = _const_fraction(e)
            if cf is not None:
                return _format_c_f64(cf)
            if isinstance(e, IdentExpr) and e.name in c_map:
                return c_map[e.name]
            return None
        ci = _const_int(e)
        if ci is not None:
            return _format_c_u64(ci)
        if isinstance(e, IdentExpr) and e.name in c_map:
            return f"(uint64_t){c_map[e.name]}"
        if (
            isinstance(e, BinExpr)
            and e.op == "%"
            and isinstance(e.left, IdentExpr)
            and e.left.name in c_map
            and isinstance(e.right, IdentExpr)
            and e.right.name in c_map
        ):
            return f"((uint64_t){c_map[e.left.name]} % (uint64_t){c_map[e.right.name]})"
        return None

    # --- Single-state special classes (Chebyshev, Riccati f64 / F_p / 2-adic, Two-Sided) ---
    if len(state_vars) == 1 and loop_lo == 0 and not loop_inclusive:
        x_var = state_vars[0]
        x_step = sym_env[x_var]
        x_init = init_exprs[x_var]

        # 1b-i: 2-adic Chebyshev loop `x = x * x - 2`
        if _is_i64_or_u64(ret_ty) and _match_cheb_2adic_step(x_step, x_var):
            xc = _init_to_c(x_init)
            if xc is not None:
                # If init is parameter `x0`, use its C name directly for clean return
                raw_xc = c_map[x_init.name] if (isinstance(x_init, IdentExpr) and x_init.name in c_map) else xc
                return _build_cheb_2adic_plan(fdef.name, raw_xc, n_c, n_unsigned, ret_ty)

        # 1b-ii: F_p Chebyshev loop `x = (x * x + p - 2) % p`
        if _is_i64_or_u64(ret_ty):
            other_params = [pn for pn in p_names if pn != loop_hi_var and _is_i64_or_u64(p_types[pn])]
            for p_cand in other_params + [None]:
                fp_m = _match_cheb_fp_step(x_step, x_var, p_cand)
                if fp_m is not None:
                    xc = _init_to_c(x_init)
                    if xc is not None:
                        p_c = f"(uint64_t){c_map[p_cand]}" if (fp_m[1] and p_cand is not None) else f"UINT64_C({fp_m[0]})"
                        raw_xc = c_map[x_init.name] if (isinstance(x_init, IdentExpr) and x_init.name in c_map) else xc
                        return _build_cheb_fp_plan(fdef.name, raw_xc, n_c, n_unsigned, p_c, fp_m[0], ret_ty)

        # 1d-ii (f64): Renormalized `f64` Riccati loop `x = (a*x + b) / (c*x + d)`
        # STRICT SOUNDNESS: ONLY when `ret_ty == F64_TY` (NEVER truncating integer `/`)!
        if ret_ty == F64_TY and isinstance(x_step, BinExpr) and x_step.op == "/":
            num_aff = _parse_affine_rational(x_step.left, x_var)
            den_aff = _parse_affine_rational(x_step.right, x_var)
            x0_c = _init_to_c(x_init, is_f64=True)
            if num_aff is not None and den_aff is not None and x0_c is not None:
                a_q, b_q = num_aff
                c_q, d_q = den_aff
                if c_q != 0 or d_q != 0:
                    return _build_riccati_f64_plan(fdef.name, x0_c, n_c, n_unsigned, a_q, b_q, c_q, d_q)

        # 1d-ii (F_p): Modular-inverse Riccati loop `x = (((a*x + b) % p) * mod_pow((c*x + d) % p, p - 2, p)) % p`
        if _is_i64_or_u64(ret_ty) and isinstance(x_step, BinExpr) and x_step.op == "%":
            p_expr = x_step.right
            p_param = p_expr.name if (isinstance(p_expr, IdentExpr) and p_expr.name in p_types) else None
            p_const = _const_int(p_expr)
            if (p_param is not None or (p_const is not None and p_const >= 3)) and isinstance(x_step.left, BinExpr) and x_step.left.op == "*":
                mul_l, mul_r = x_step.left.left, x_step.left.right
                # Identify (num_part, inv_call)
                for num_cand, inv_cand in ((mul_l, mul_r), (mul_r, mul_l)):
                    if isinstance(inv_cand, CallExpr) and isinstance(inv_cand.callee, IdentExpr):
                        helper_fd = program_fns.get(inv_cand.callee.name)
                        if _is_mod_pow_helper(helper_fd) and len(inv_cand.args) == 3:
                            den_arg, exp_arg, mod_arg = inv_cand.args
                            # Verify `mod_arg` matches `p_expr` and `exp_arg` is `p - 2`
                            mod_ok = (
                                (p_param is not None and isinstance(mod_arg, IdentExpr) and mod_arg.name == p_param)
                                or (p_const is not None and _const_int(mod_arg) == p_const)
                            )
                            exp_ok = (
                                (p_param is not None and isinstance(exp_arg, BinExpr) and exp_arg.op == "-"
                                 and isinstance(exp_arg.left, IdentExpr) and exp_arg.left.name == p_param
                                 and _const_int(exp_arg.right) == 2)
                                or (p_const is not None and _const_int(exp_arg) == p_const - 2)
                            )
                            if mod_ok and exp_ok:
                                # Strip outer `% p` ONLY when modulus actually equals `p_expr`!
                                def _matches_p(rhs_e: Expr) -> bool:
                                    return (
                                        (p_param is not None and isinstance(rhs_e, IdentExpr) and rhs_e.name == p_param)
                                        or (p_const is not None and _const_int(rhs_e) == p_const)
                                    )
                                n_inner = num_cand.left if (isinstance(num_cand, BinExpr) and num_cand.op == "%" and _matches_p(num_cand.right)) else num_cand
                                d_inner = den_arg.left if (isinstance(den_arg, BinExpr) and den_arg.op == "%" and _matches_p(den_arg.right)) else den_arg
                                num_p = _parse_univariate_poly(n_inner, x_var, max_deg=1)
                                den_p = _parse_univariate_poly(d_inner, x_var, max_deg=1)
                                x0_c = _init_to_c(x_init)
                                if num_p is not None and den_p is not None and x0_c is not None:
                                    b_i = num_p[0]
                                    a_i = num_p[1] if len(num_p) > 1 else 0
                                    d_i = den_p[0]
                                    c_i = den_p[1] if len(den_p) > 1 else 0
                                    p_c = f"(uint64_t){c_map[p_param]}" if p_param is not None else f"UINT64_C({p_const})"
                                    ret_unsigned = is_unsigned_int_type(ret_ty)
                                    lines = [
                                        "/* [ZC APA] Class 1d riccati_pgl2_log (F_p): PGL_2(F_p) with q != 0 guard -> O(log n) */",
                                    ]
                                    if not n_unsigned:
                                        lines.append(f"if ({n_c} <= INT64_C(0)) {{ return ({'uint64_t' if ret_unsigned else 'int64_t'})({x0_c}); }}")
                                    n_u64 = n_c if n_unsigned else f"(uint64_t){n_c}"
                                    lines.append(
                                        f"uint64_t zc_apa_res = zc_apa_riccati_fp({x0_c}, {_format_c_u64(a_i)}, {_format_c_u64(b_i)}, {_format_c_u64(c_i)}, {_format_c_u64(d_i)}, {n_u64}, {p_c});"
                                    )
                                    lines.append("return zc_apa_res;" if ret_unsigned else "return (int64_t)zc_apa_res;")
                                    cert = {
                                        "kind": "riccati_pgl2_log",
                                        "complexity": "O(log n)",
                                        "witness_matrix": [[a_i, b_i], [c_i, d_i]],
                                        "nilpotent_index": 0,
                                        "domain": "F_p",
                                        "fn_name": fdef.name,
                                        "details": {"q_nonzero_guard": True, "prime": p_const},
                                    }
                                    return ApaPlan(
                                        kind="riccati_pgl2_log",
                                        complexity="O(log n)",
                                        cert=cert,
                                        c_body_lines=tuple(lines),
                                        required_helpers=frozenset({"riccati_fp"}),
                                    )

        # 1d-ii (2-adic odd-denominator Z/2^64Z): `x = (a*x + b) * odd_inv(c*x + d)`
        if _is_i64_or_u64(ret_ty) and isinstance(x_step, BinExpr) and x_step.op == "*":
            for num_cand, inv_cand in ((x_step.left, x_step.right), (x_step.right, x_step.left)):
                if isinstance(inv_cand, CallExpr) and isinstance(inv_cand.callee, IdentExpr) and len(inv_cand.args) == 1:
                    if _is_odd_inv_helper(program_fns.get(inv_cand.callee.name)):
                        num_p = _parse_univariate_poly(num_cand, x_var, max_deg=1)
                        den_p = _parse_univariate_poly(inv_cand.args[0], x_var, max_deg=1)
                        x0_c = _init_to_c(x_init)
                        if num_p is not None and den_p is not None and x0_c is not None:
                            b_i = num_p[0]
                            a_i = num_p[1] if len(num_p) > 1 else 0
                            d_i = den_p[0]
                            c_i = den_p[1] if len(den_p) > 1 else 0
                            # Soundness: require provably always-odd denominator `c*x + d` (`c` even, `d` odd)
                            # so intermediate steps NEVER hit a non-invertible even denominator in Z/2^64Z!
                            if (c_i & 1) != 0 or (d_i & 1) == 0:
                                continue
                            ret_unsigned = is_unsigned_int_type(ret_ty)
                            lines = [
                                "/* [ZC APA] Class 1d riccati_pgl2_log (2-adic Z/2^64Z): odd-denominator guard -> O(log n) */",
                            ]
                            if not n_unsigned:
                                lines.append(f"if ({n_c} <= INT64_C(0)) {{ return ({'uint64_t' if ret_unsigned else 'int64_t'})({x0_c}); }}")
                            n_u64 = n_c if n_unsigned else f"(uint64_t){n_c}"
                            lines.append(
                                f"uint64_t zc_apa_res = zc_apa_riccati_2adic({x0_c}, {_format_c_u64(a_i)}, {_format_c_u64(b_i)}, {_format_c_u64(c_i)}, {_format_c_u64(d_i)}, {n_u64});"
                            )
                            lines.append("return zc_apa_res;" if ret_unsigned else "return (int64_t)zc_apa_res;")
                            cert = {
                                "kind": "riccati_pgl2_log",
                                "complexity": "O(log n)",
                                "witness_matrix": [[a_i, b_i], [c_i, d_i]],
                                "nilpotent_index": 0,
                                "domain": "Z/2^64Z",
                                "fn_name": fdef.name,
                                "details": {"odd_den_guard": True},
                            }
                            return ApaPlan(
                                kind="riccati_pgl2_log",
                                complexity="O(log n)",
                                cert=cert,
                                c_body_lines=tuple(lines),
                                required_helpers=frozenset({"riccati_2adic"}),
                            )

        # 1e: Rank-1 Two-Sided `(L, R, S)` loop `x = l * x * r + s`
        if _is_i64_or_u64(ret_ty):
            inv_vars = {pn for pn in p_names if pn != loop_hi_var and _is_i64_or_u64(p_types[pn])}
            ts = _match_twosided_step(x_step, x_var, inv_vars, c_map)
            x0_c = _init_to_c(x_init)
            if ts is not None and x0_c is not None:
                raw_xc = c_map[x_init.name] if (isinstance(x_init, IdentExpr) and x_init.name in c_map) else x0_c
                return _build_twosided_plan(fdef.name, raw_xc, ts[0], ts[1], ts[2], n_c, n_unsigned, ret_ty)

    # --- General Polynomial / Linear / Carleman / Unipotent Loop ---
    if not _is_i64_or_u64(ret_ty):
        return None
    if not all(_is_i64_or_u64(t) for t in param_types):
        return None

    # Check if loop counter `loop_var` is referenced in any update
    uses_loop_var = False
    all_vars = list(state_vars)
    var_set = set(all_vars) | {loop_var}
    updates: Dict[str, Poly] = {}
    for v in state_vars:
        p_rhs = _parse_poly_expr(sym_env[v], var_set)
        if p_rhs is None:
            return None
        for mon in p_rhs:
            for u, _ in mon:
                if u == loop_var:
                    uses_loop_var = True
        updates[v] = p_rhs
    if uses_loop_var:
        all_vars.append(loop_var)
        updates[loop_var] = poly_add(poly_var(loop_var), poly_const(1))

    carl = lift_carleman_system(all_vars, updates)
    if carl is None:
        return None

    # Build initial C expressions for each state variable
    init_c: Dict[str, str] = {}
    init_const: Dict[str, Optional[int]] = {}
    for v in state_vars:
        ic = _init_to_c(init_exprs[v])
        if ic is None:
            return None
        init_c[v] = ic
        init_const[v] = _const_int(init_exprs[v])
    if uses_loop_var:
        init_c[loop_var] = _format_c_u64(loop_lo)
        init_const[loop_var] = loop_lo

    mat_c = [list(r) for r in carl.matrix]
    out_row = carl.basis.index(((ret_var, 1),))

    # If all initial values are compile-time constants AND `(M - I)^k == 0`, emit O(1) unipotent!
    all_const_init = all(init_const[v] is not None for v in all_vars)
    if carl.nilp_index > 0 and all_const_init:
        v0_ints: List[int] = []
        for mon in carl.basis:
            val = 1
            for vname, exp in mon:
                iv = init_const[vname]
                assert iv is not None
                val *= iv ** exp
            v0_ints.append(val)
        uni = unipotent_binomial_coeffs(mat_c, v0_ints, out_row=out_row)
        if uni is not None:
            nilp_k, binom_coeffs = uni
            base_v = init_const[ret_var]
            assert base_v is not None
            base_val_c = _format_c_u64(base_v) if is_unsigned_int_type(ret_ty) else _format_c_i64(base_v)
            body_lines = _emit_unipotent_c_body(
                n_c=n_c,
                n_unsigned=n_unsigned,
                ret_ty=ret_ty,
                base_n=loop_lo,
                base_val_c=base_val_c,
                coeffs=binom_coeffs,
                is_inclusive=loop_inclusive,
            )
            cert = {
                "kind": "unipotent_o1",
                "complexity": "O(1)",
                "witness_matrix": mat_c,
                "nilpotent_index": nilp_k,
                "domain": "Z/2^64Z",
                "fn_name": fdef.name,
                "details": {"basis": [list(m) for m in carl.basis], "binom_coeffs": binom_coeffs},
            }
            return ApaPlan(
                kind="unipotent_o1",
                complexity="O(1)",
                cert=cert,
                c_body_lines=body_lines,
                required_helpers=frozenset({"binom_2p64"}),
            )

    # Otherwise emit O(log n) matrix exponentiation (Carleman or Linear)
    v0_c: List[str] = []
    for mon in carl.basis:
        if not mon:
            v0_c.append("UINT64_C(1)")
        else:
            factors: List[str] = []
            for vname, exp in mon:
                factors.extend([init_c[vname]] * exp)
            v0_c.append(" * ".join(factors))

    ret_init_c = init_c[ret_var]
    ret_init_cast = ret_init_c if is_unsigned_int_type(ret_ty) else f"(int64_t)({ret_init_c})"
    if n_unsigned:
        if loop_inclusive:
            # Guard against `(UINT64_MAX - 0) + 1 == 0` wraparound
            if loop_lo == 0:
                return None
            guard_lines = [f"if ({n_c} < UINT64_C({loop_lo})) {{ return {ret_init_cast}; }}"]
            steps_expr = f"({n_c} - UINT64_C({loop_lo})) + UINT64_C(1)"
        else:
            guard_lines = [
                f"if ({n_c} == UINT64_C(0)) {{ return {ret_init_cast}; }}"
                if loop_lo == 0
                else f"if ({n_c} <= UINT64_C({loop_lo})) {{ return {ret_init_cast}; }}"
            ]
            steps_expr = n_c if loop_lo == 0 else f"{n_c} - UINT64_C({loop_lo})"
    else:
        if loop_inclusive:
            guard_lines = [f"if ({n_c} < {_format_c_i64(loop_lo)}) {{ return {ret_init_cast}; }}"]
            steps_expr = f"((uint64_t){n_c} - (uint64_t){_format_c_i64(loop_lo)}) + UINT64_C(1)"
        else:
            guard_lines = [f"if ({n_c} <= {_format_c_i64(loop_lo)}) {{ return {ret_init_cast}; }}"]
            steps_expr = f"(uint64_t){n_c} - (uint64_t){_format_c_i64(loop_lo)}"

    kind_name = "carleman_dag_log" if carl.is_strictly_nonlinear else "linear_matrix_log"
    body_lines = _emit_mat_pow_u64_c_body(
        steps_expr=steps_expr,
        prefix_lines=guard_lines,
        mat=mat_c,
        v0_c_exprs=v0_c,
        out_row=out_row,
        ret_ty=ret_ty,
        kind_comment=f"Class {'1d carleman_dag_log' if carl.is_strictly_nonlinear else '1c linear_matrix_log'} -> O(log n)",
    )
    cert = {
        "kind": kind_name,
        "complexity": "O(log n)",
        "witness_matrix": mat_c,
        "nilpotent_index": carl.nilp_index,
        "domain": "Z/2^64Z",
        "fn_name": fdef.name,
        "details": {"basis": [list(m) for m in carl.basis]},
    }
    return ApaPlan(
        kind=kind_name,
        complexity="O(log n)",
        cert=cert,
        c_body_lines=body_lines,
        required_helpers=frozenset(),
    )


# ============================================================================
# Class 1f — Automatic Exact Integer Convolution Lift (O(N*M) -> O((N+M) log (N+M)))
# ============================================================================


def _is_zero_lit(e: Expr) -> bool:
    u = _unwrap_cast(e)
    return isinstance(u, LitExpr) and u.kind == "int" and u.value == 0


def _match_len_expr(e: Expr, target_name: str, int_param_names: Set[str]) -> Optional[str]:
    """Match a loop bound `n` (param name) or `<slice>.len` (for `target_name`)."""
    u = _unwrap_cast(e)
    if isinstance(u, IdentExpr) and u.name in int_param_names:
        return u.name
    if (
        isinstance(u, FieldExpr)
        and u.field == "len"
        and isinstance(u.target, IdentExpr)
        and u.target.name == target_name
    ):
        return f"len:{target_name}"
    return None


def _match_index_pair(e: Expr, arr_name: str) -> Optional[Tuple[str, Optional[str]]]:
    """Match `arr[i]` -> `(i, None)` or `arr[i + j]` -> `(i, j)`."""
    if not isinstance(e, IndexExpr):
        return None
    if not (isinstance(e.target, IdentExpr) and e.target.name == arr_name):
        return None
    idx = _unwrap_cast(e.index)
    if isinstance(idx, IdentExpr):
        return (idx.name, None)
    if isinstance(idx, BinExpr) and idx.op in ("+", "+%"):
        l = _unwrap_cast(idx.left)
        r = _unwrap_cast(idx.right)
        if isinstance(l, IdentExpr) and isinstance(r, IdentExpr):
            return (l.name, r.name)
    return None


def _match_conv_mul_expr(
    e: Expr, a_name: str, b_name: str, iv_i: str, iv_j: str
) -> bool:
    """Match `a[i] * b[j]` or `a[i] *% b[j]` (in either operand order)."""
    u = _unwrap_cast(e)
    if not isinstance(u, BinExpr) or u.op not in ("*", "*%"):
        return False
    m1 = _match_index_pair(u.left, a_name)
    m2 = _match_index_pair(u.right, b_name)
    if m1 == (iv_i, None) and m2 == (iv_j, None):
        return True
    m1s = _match_index_pair(u.left, b_name)
    m2s = _match_index_pair(u.right, a_name)
    if m1s == (iv_j, None) and m2s == (iv_i, None):
        return True
    return False


def _try_lift_convolution_loop(
    fdef: FnDef,
    param_c_names: Sequence[str],
    param_types: Sequence[Type],
    ret_ty: Type,
) -> Optional[ApaPlan]:
    """Detect exact integer Cauchy convolution loops and lift O(N*M) -> O((N+M) log(N+M)) NTT."""
    if not is_unit_or_void(ret_ty):
        return None
    if len(fdef.params) not in (3, 5) or len(param_c_names) != len(fdef.params):
        return None

    # Find exactly 2 const read-only slices (a, b) and 1 mutable slice (c) of identical i64/u64 element type.
    slice_indices: List[int] = []
    int_param_names: Dict[str, str] = {}
    for idx, (p, pt, pc) in enumerate(zip(fdef.params, param_types, param_c_names)):
        if isinstance(pt, SliceTy) and pt.elem in (I64_TY, U64_TY):
            slice_indices.append(idx)
        elif pt in (I64_TY, U64_TY):
            int_param_names[p.name] = pc
        else:
            return None
    if len(slice_indices) != 3:
        return None

    ro_idxs = [i for i in slice_indices if not param_types[i].is_mut]  # type: ignore[attr-defined]
    rw_idxs = [i for i in slice_indices if param_types[i].is_mut]  # type: ignore[attr-defined]
    if len(ro_idxs) != 2 or len(rw_idxs) != 1:
        return None

    a_idx, b_idx = ro_idxs[0], ro_idxs[1]
    c_idx = rw_idxs[0]
    elem_ty = param_types[c_idx].elem  # type: ignore[attr-defined]
    if param_types[a_idx].elem != elem_ty or param_types[b_idx].elem != elem_ty:  # type: ignore[attr-defined]
        return None

    a_name, a_c = fdef.params[a_idx].name, param_c_names[a_idx]
    b_name, b_c = fdef.params[b_idx].name, param_c_names[b_idx]
    c_name, c_c = fdef.params[c_idx].name, param_c_names[c_idx]

    body = fdef.body
    if body.tail_expr is not None or len(body.stmts) not in (1, 2):
        return None

    has_zero_loop = False
    nest_stmt = body.stmts[-1]
    if len(body.stmts) == 2:
        zst = body.stmts[0]
        if not isinstance(zst, ForStmt) or zst.inclusive or zst.body.tail_expr is not None:
            return None
        if len(zst.body.stmts) != 1 or not _is_zero_lit(zst.start):
            return None
        asg = zst.body.stmts[0]
        if not isinstance(asg, AssignStmt) or asg.op not in (None, "="):
            return None
        if _match_index_pair(asg.target, c_name) != (zst.var, None):
            return None
        if not _is_zero_lit(asg.value):
            return None
        has_zero_loop = True

    if not isinstance(nest_stmt, ForStmt) or nest_stmt.inclusive:
        return None
    if not _is_zero_lit(nest_stmt.start) or nest_stmt.body.tail_expr is not None:
        return None
    if len(nest_stmt.body.stmts) != 1 or not isinstance(nest_stmt.body.stmts[0], ForStmt):
        return None

    inner = nest_stmt.body.stmts[0]
    if inner.inclusive or not _is_zero_lit(inner.start) or inner.body.tail_expr is not None:
        return None
    if len(inner.body.stmts) != 1 or not isinstance(inner.body.stmts[0], AssignStmt):
        return None

    acc_asg = inner.body.stmts[0]
    iv_i, iv_j = nest_stmt.var, inner.var
    if iv_i == iv_j:
        return None

    tgt_pair = _match_index_pair(acc_asg.target, c_name)
    if tgt_pair not in ((iv_i, iv_j), (iv_j, iv_i)):
        return None

    n_spec = _match_len_expr(nest_stmt.end, a_name, set(int_param_names.keys()))
    m_spec = _match_len_expr(inner.end, b_name, set(int_param_names.keys()))
    if n_spec is None or m_spec is None:
        # Check swapped (outer loops over b, inner loops over a)
        n_spec_sw = _match_len_expr(nest_stmt.end, b_name, set(int_param_names.keys()))
        m_spec_sw = _match_len_expr(inner.end, a_name, set(int_param_names.keys()))
        if n_spec_sw is not None and m_spec_sw is not None:
            a_name, b_name = b_name, a_name
            a_c, b_c = b_c, a_c
            n_spec, m_spec = n_spec_sw, m_spec_sw
        else:
            return None

    # Validate RHS matches `c[i + j] (+|+%)= a[i] (*|*%) b[j]` or `c[i + j] = c[i + j] (+|+%) a[i] (*|*%) b[j]`
    ok_rhs = False
    if acc_asg.op in ("+=", "+%="):
        ok_rhs = _match_conv_mul_expr(acc_asg.value, a_name, b_name, iv_i, iv_j)
    elif acc_asg.op in (None, "="):
        rhs = _unwrap_cast(acc_asg.value)
        if isinstance(rhs, BinExpr) and rhs.op in ("+", "+%"):
            lp = _match_index_pair(rhs.left, c_name)
            rp = _match_index_pair(rhs.right, c_name)
            if lp in ((iv_i, iv_j), (iv_j, iv_i)) and _match_conv_mul_expr(rhs.right, a_name, b_name, iv_i, iv_j):
                ok_rhs = True
            elif rp in ((iv_i, iv_j), (iv_j, iv_i)) and _match_conv_mul_expr(rhs.left, a_name, b_name, iv_i, iv_j):
                ok_rhs = True
    if not ok_rhs:
        return None

    n_expr_c = f"{a_c}.len" if n_spec.startswith("len:") else f"(size_t){int_param_names[n_spec]}"
    m_expr_c = f"{b_c}.len" if m_spec.startswith("len:") else f"(size_t){int_param_names[m_spec]}"
    is_u64 = elem_ty == U64_TY
    fn_call = "zc_ntt_conv_add_u64" if is_u64 else "zc_ntt_conv_add_i64"
    c_elem = "uint64_t" if is_u64 else "int64_t"

    body_lines: List[str] = [
        "/* [ZC Wave 6 APA Class 1f] Exact 3-Prime NTT + Garner CRT Convolution Lift: O(N*M) -> O((N+M) log(N+M)) */",
        f"size_t zc_ntt_n = {n_expr_c};",
        f"size_t zc_ntt_m = {m_expr_c};",
        f"if (zc_ntt_n > {a_c}.len || zc_ntt_m > {b_c}.len) {{ zc_rt_trap(\"ntt_conv input slice OOB\", (uint64_t)zc_ntt_n, (uint64_t)zc_ntt_m); }}",
        "if (zc_ntt_n > 0u && zc_ntt_m > 0u) {",
        "    size_t zc_ntt_out = zc_ntt_n + zc_ntt_m - 1u;",
        f"    if (zc_ntt_out > {c_c}.len) {{ zc_rt_trap(\"ntt_conv output slice OOB\", (uint64_t)zc_ntt_out, (uint64_t){c_c}.len); }}",
    ]
    if has_zero_loop:
        body_lines.append(f"    memset({c_c}.data, 0, zc_ntt_out * sizeof({c_elem}));")
    body_lines.extend(
        [
            f"    {fn_call}(({c_elem} *){c_c}.data, (size_t){c_c}.len, (const {c_elem} *){a_c}.data, zc_ntt_n, (const {c_elem} *){b_c}.data, zc_ntt_m);",
            "}",
        ]
    )

    cert = {
        "kind": "ntt_convolution_1f",
        "complexity": "O((N+M) log(N+M))",
        "primes": [998244353, 1004535809, 469762049],
        "domain": "u64" if is_u64 else "i64",
        "has_zero_init": has_zero_loop,
        "fn_name": fdef.name,
    }
    return ApaPlan(
        kind="ntt_convolution_1f",
        complexity="O((N+M) log(N+M))",
        cert=cert,
        c_body_lines=tuple(body_lines),
        required_helpers=frozenset({"ntt_conv"}),
    )


# ============================================================================
# Class 1g — Statically-Certified Holonomic Order-1 Product Lift
#            (O(N) -> O(sqrt(N) log N) via 3-Prime NTT BSGS for ANY prime < 2^31)
# ============================================================================


def _is_prime_u31(p: int) -> bool:
    """Exact deterministic primality test for 3 <= p < 2^31 (pure int)."""
    if p < 3 or p >= (1 << 31) or (p & 1) == 0:
        return False
    d = 3
    while d * d <= p:
        if p % d == 0:
            return False
        d += 2
    return True


def _match_linear_iter_expr(e: Expr, iv: str) -> Optional[Tuple[int, int]]:
    """Match `a * iv + b`, `iv + b`, `a * iv`, `iv`, or integer constant `b`.

    Returns `(a, b)` as exact Python ints, or `None`.
    """
    u = _unwrap_cast(e)
    if isinstance(u, LitExpr) and u.kind == "int":
        return (0, int(u.value))
    if isinstance(u, IdentExpr) and u.name == iv:
        return (1, 0)
    if isinstance(u, BinExpr) and u.op in ("*", "*%"):
        l = _unwrap_cast(u.left)
        r = _unwrap_cast(u.right)
        if isinstance(l, LitExpr) and l.kind == "int" and isinstance(r, IdentExpr) and r.name == iv:
            return (int(l.value), 0)
        if isinstance(r, LitExpr) and r.kind == "int" and isinstance(l, IdentExpr) and l.name == iv:
            return (int(r.value), 0)
        return None
    if isinstance(u, BinExpr) and u.op in ("+", "+%"):
        l_lin = _match_linear_iter_expr(u.left, iv)
        r_lin = _match_linear_iter_expr(u.right, iv)
        if l_lin is not None and r_lin is not None:
            return (l_lin[0] + r_lin[0], l_lin[1] + r_lin[1])
        return None
    return None


def _try_lift_holonomic_order1_loop(
    fdef: FnDef,
    param_c_names: Sequence[str],
    param_types: Sequence[Type],
    ret_ty: Type,
) -> Optional[ApaPlan]:
    """Match pure scalar `.zc` order-1 holonomic product loops:

        mut acc: u64 := <init_const>;
        for i in <lo>..<n> {
            acc = (acc * (<a> * i + <b>)) % <P>;
        }
        return acc;

    Statically proves rank=1, deg=1, zero side effects, and prime `3 <= P < 2^31`
    directly from the complete AST (`STATIC_AST_PROVED`), then emits exact
    O(sqrt(N) log N) 3-Prime NTT Bostan–Gaudry–Schost BSGS evaluation backed by
    the Lean 4-generated `zcvid_blackbox_core_gen.h` arithmetic core.
    """
    if len(param_types) != 1 or param_types[0] not in (U64_TY, I64_TY):
        return None
    if ret_ty not in (U64_TY, I64_TY):
        return None
    if fdef.body is None or not fdef.params:
        return None

    n_param_name = fdef.params[0].name
    n_c_name = param_c_names[0]
    body = fdef.body

    stmts = body.stmts
    if len(stmts) == 2 and body.tail_expr is not None:
        init_stmt, loop_stmt = stmts[0], stmts[1]
        ret_expr: Expr = body.tail_expr
    elif len(stmts) == 3 and isinstance(stmts[2], ReturnStmt) and stmts[2].value is not None:
        init_stmt, loop_stmt = stmts[0], stmts[1]
        ret_expr = stmts[2].value
    else:
        return None

    if not isinstance(init_stmt, LetStmt) or not isinstance(init_stmt.bind, IdentBind) or init_stmt.init is None:
        return None
    if not isinstance(loop_stmt, ForStmt):
        return None

    acc_name = init_stmt.bind.name
    iv_name = loop_stmt.var
    if acc_name == iv_name or acc_name == n_param_name or iv_name == n_param_name:
        return None

    init_u = _unwrap_cast(init_stmt.init)
    if not (isinstance(init_u, LitExpr) and init_u.kind == "int" and int(init_u.value) >= 0):
        return None
    init_val = int(init_u.value)

    ret_u = _unwrap_cast(ret_expr)
    if not (isinstance(ret_u, IdentExpr) and ret_u.name == acc_name):
        return None

    lo_u = _unwrap_cast(loop_stmt.start)
    end_u = _unwrap_cast(loop_stmt.end)
    if not (isinstance(lo_u, LitExpr) and lo_u.kind == "int" and int(lo_u.value) >= 0):
        return None
    if not (isinstance(end_u, IdentExpr) and end_u.name == n_param_name):
        return None
    lo_val = int(lo_u.value)
    inclusive = bool(getattr(loop_stmt, "inclusive", False))

    if loop_stmt.body.tail_expr is not None or len(loop_stmt.body.stmts) != 1:
        return None
    asg = loop_stmt.body.stmts[0]
    if not isinstance(asg, AssignStmt) or asg.op not in (None, "="):
        return None
    lhs_u = _unwrap_cast(asg.target)
    if not (isinstance(lhs_u, IdentExpr) and lhs_u.name == acc_name):
        return None

    rhs_u = _unwrap_cast(asg.value)
    if not (isinstance(rhs_u, BinExpr) and rhs_u.op in ("%", "%%")):
        return None
    mod_u = _unwrap_cast(rhs_u.right)
    if not (isinstance(mod_u, LitExpr) and mod_u.kind == "int"):
        return None
    mod_p = int(mod_u.value)
    if not _is_prime_u31(mod_p):
        return None

    mul_u = _unwrap_cast(rhs_u.left)
    if not (isinstance(mul_u, BinExpr) and mul_u.op in ("*", "*%")):
        return None
    ml = _unwrap_cast(mul_u.left)
    mr = _unwrap_cast(mul_u.right)
    if isinstance(ml, IdentExpr) and ml.name == acc_name:
        lin = _match_linear_iter_expr(mr, iv_name)
    elif isinstance(mr, IdentExpr) and mr.name == acc_name:
        lin = _match_linear_iter_expr(ml, iv_name)
    else:
        return None
    if lin is None:
        return None

    a_coef, b_coef = lin
    a_mod = a_coef % mod_p
    b_mod = (a_mod * (lo_val % mod_p) + (b_coef % mod_p)) % mod_p
    init_mod = init_val % mod_p
    c_ret = "uint64_t" if ret_ty == U64_TY else "int64_t"

    if param_types[0] == U64_TY:
        if inclusive:
            guard = f"if ({n_c_name} < UINT64_C({lo_val})) {{ return ({c_ret})UINT64_C({init_mod}); }}"
            steps_expr = f"({n_c_name} - UINT64_C({lo_val})) + UINT64_C(1)"
        else:
            guard = f"if ({n_c_name} <= UINT64_C({lo_val})) {{ return ({c_ret})UINT64_C({init_mod}); }}"
            steps_expr = f"{n_c_name} - UINT64_C({lo_val})"
    else:
        if inclusive:
            guard = f"if ({n_c_name} < INT64_C({lo_val})) {{ return ({c_ret})UINT64_C({init_mod}); }}"
            steps_expr = f"((uint64_t){n_c_name} - UINT64_C({lo_val})) + UINT64_C(1)"
        else:
            guard = f"if ({n_c_name} <= INT64_C({lo_val})) {{ return ({c_ret})UINT64_C({init_mod}); }}"
            steps_expr = f"(uint64_t){n_c_name} - UINT64_C({lo_val})"

    body_lines = (
        "/* [ZC Wave 6 APA Class 1g — STATIC_AST_PROVED] Holonomic Order-1 BSGS NTT Lift: O(N) -> O(sqrt(N) log N) */",
        guard,
        f"uint64_t zc_h_steps = {steps_expr};",
        f"uint64_t zc_h_prod = zc_bb_linear_prod_bsgs_mod(UINT64_C({a_mod}), UINT64_C({b_mod}), zc_h_steps, UINT64_C({mod_p}));",
        f"return ({c_ret})zcvid_bb_gen_mul_mod(UINT64_C({init_mod}), zc_h_prod, UINT64_C({mod_p}));",
    )
    cert = {
        "kind": "holonomic_bsgs_1g",
        "cert_level": "STATIC_AST_PROVED",
        "complexity": "O(sqrt(N) log N)",
        "alpha": a_mod,
        "beta": b_mod,
        "mod_p": mod_p,
        "init_val": init_mod,
        "loop_lo": lo_val,
        "inclusive": inclusive,
        "fn_name": fdef.name,
    }
    return ApaPlan(
        kind="holonomic_bsgs_1g",
        complexity="O(sqrt(N) log N)",
        cert=cert,
        c_body_lines=body_lines,
        required_helpers=frozenset({"blackbox_accel"}),
    )


# ============================================================================
# Top-Level Entry Point Called by `zclang/codegen_c11.py`
# ============================================================================


def analyze_fn_apa(
    fdef: FnDef,
    finfo: FnTypeInfo,
    param_c_names: Sequence[str],
    param_types: Sequence[Type],
    ret_ty: Type,
    program_fns: Optional[Dict[str, FnDef]] = None,
    tce_ctx: Optional[Dict[str, Any]] = None,
) -> Optional[ApaPlan]:
    """Analyze a ZC `FnDef` for Certified Algebraic Recursion Lifting (Classes 1a–1f).

    Returns an `ApaPlan` (with structured certificate + portable ISO C11 body)
    when exact algebraic lifting is sound, or `None` otherwise.
    """
    _ = finfo
    if fdef.name == "main" or fdef.extern_abi is not None:
        return None

    # 0. Class 1f: Exact integer Cauchy convolution loop -> 3-Prime NTT + Garner CRT O((N+M) log(N+M))
    if is_unit_or_void(ret_ty):
        conv_plan = _try_lift_convolution_loop(fdef, param_c_names, param_types, ret_ty)
        if conv_plan is not None:
            return conv_plan

    if not isinstance(ret_ty, PrimTy) or ret_ty not in (I64_TY, U64_TY, F64_TY):
        return None
    if any(not isinstance(pt, PrimTy) or pt not in (I64_TY, U64_TY, F64_TY) for pt in param_types):
        return None

    pfns = program_fns if program_fns is not None else {fdef.name: fdef}

    # 1. Single-argument recursive functions (1a unipotent, 1c standard & tropical, mutual)
    plan = _analyze_scalar_1arg_recursion(fdef, param_c_names, param_types, ret_ty, pfns, tce_ctx)
    if plan is not None:
        return plan

    # 2. Multi-argument recursive functions (1b Chebyshev 2-adic/F_p, 1d Riccati, 1e Two-Sided, tail linear)
    plan = _analyze_multiarg_tail_recursion(fdef, param_c_names, param_types, ret_ty)
    if plan is not None:
        return plan

    # 3. Single-loop iterative functions (1a/1b/1c/1d Carleman & Riccati/1e Two-Sided)
    plan = _analyze_iterative_loop_fn(fdef, param_c_names, param_types, ret_ty, pfns)
    if plan is not None:
        return plan

    # 4. Class 1g: Statically-certified Holonomic Order-1 product loop -> O(sqrt(N) log N) BSGS NTT
    hol_plan = _try_lift_holonomic_order1_loop(fdef, param_c_names, param_types, ret_ty)
    if hol_plan is not None:
        return hol_plan

    # 5. Universal domain-agnostic symbolic loop-operator lift (affine & tropical max/min-plus -> O(log n))
    from zclang.agnostic_complexity import analyze_agnostic_loop_fn

    ag_plan = analyze_agnostic_loop_fn(fdef, param_c_names, param_types, ret_ty)
    if ag_plan is not None:
        return ApaPlan(
            kind=ag_plan.kind,
            complexity=ag_plan.complexity,
            cert=ag_plan.cert,
            c_body_lines=ag_plan.c_body_lines,
            required_helpers=ag_plan.required_helpers,
        )

    return None
