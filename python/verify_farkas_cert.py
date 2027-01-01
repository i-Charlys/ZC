#!/usr/bin/env python3
"""
verify_farkas_cert.py - Brique 9: Farkas-Certified Polyhedral Proof-Carrying
                        BCE, Overflow, Disjointness & 2D-Stencil Verifier + Exact Solver.

Pure Python standard library only (`fractions.Fraction` / `int`, ZERO `numpy`, ZERO floats).

Structure:
  Part 1 (~75 lines): TINY TRUSTED INDEPENDENT VERIFIER (`verify_cert_bundle`)
                      mirroring `lean4/ZcFarkasCertBce.lean` line-for-line.
  Part 2:             Exact Rational Two-Phase Bland Simplex Farkas LP Solver
                      (`solve_farkas_upper`, `solve_farkas_lower`, `solve_farkas_infeasible`,
                      and bundle generators).
  Part 3:             CLI (`python3 -B python/verify_farkas_cert.py <cert.json>`) +
                      comprehensive self-test suite (positive + adversarial corrupted bundles).
"""

from fractions import Fraction
import json
from math import gcd, lcm
import random
import sys


# =============================================================================
# PART 1: TINY TRUSTED INDEPENDENT VERIFIER (<80 lines, exact `int` only)
# Mirrors `lean4/ZcFarkasCertBce.lean` line-for-line (zero solver dependency).
# =============================================================================

def _is_int(v):
    return type(v) is int

def _is_int_vec(v, n=None):
    return isinstance(v, list) and (n is None or len(v) == n) and all(_is_int(x) for x in v)

def _check_poly(A, b):
    if not isinstance(A, list) or not _is_int_vec(b, len(A)):
        return None
    if not A:
        return 0
    d = len(A[0]) if _is_int_vec(A[0]) else None
    return d if d is not None and all(_is_int_vec(r, d) for r in A) else None

def _check_upper(A, b, p, q, c, c0, U):
    d = _check_poly(A, b)
    if d is None or not (_is_int(q) and q > 0 and _is_int(c0) and _is_int(U)):
        return False
    if not _is_int_vec(p, len(A)) or any(pi < 0 for pi in p) or not _is_int_vec(c):
        return False
    for j in range(max(d, len(c))):
        if sum(p[i] * (A[i][j] if j < d else 0) for i in range(len(A))) != q * (c[j] if j < len(c) else 0):
            return False
    return sum(p[i] * b[i] for i in range(len(A))) + q * c0 <= q * U

def _check_infeasible(A, b, p):
    d = _check_poly(A, b)
    if d is None or not _is_int_vec(p, len(A)) or any(pi < 0 for pi in p):
        return False
    return all(sum(p[i] * A[i][j] for i in range(len(A))) == 0 for j in range(d)) and sum(p[i] * b[i] for i in range(len(A))) < 0

def _is_expr(e):
    return isinstance(e, dict) and _is_int_vec(e.get("c")) and _is_int(e.get("c0"))

def _sub_expr(e1, e2, delta=0):
    if not (_is_expr(e1) and _is_expr(e2)):
        raise ValueError("invalid affine expr")
    c1, c2 = e1["c"], e2["c"]
    return [((c1[j] if j < len(c1) else 0) - (c2[j] if j < len(c2) else 0)) for j in range(max(len(c1), len(c2)))], e1["c0"] - e2["c0"] + delta

def _check_bce(A, b, idx, len_spec, cert_lo, cert_hi):
    if not _is_expr(idx) or not _check_upper(A, b, cert_lo["p"], cert_lo["q"], [-x for x in idx["c"]], -idx["c0"], 0):
        return False
    if _is_int(len_spec):
        return _check_upper(A, b, cert_hi["p"], cert_hi["q"], idx["c"], idx["c0"], len_spec - 1)
    c_diff, c0_diff = _sub_expr(idx, len_spec, delta=1)
    return _check_upper(A, b, cert_hi["p"], cert_hi["q"], c_diff, c0_diff, 0)

def verify_cert_bundle(cert_dict):
    try:
        kind = cert_dict["kind"]
        if kind == "bundle":
            certs = cert_dict["certificates"]
            if not isinstance(certs, list):
                return False
            for c in certs:
                if not isinstance(c, dict) or c.get("kind") == "bundle":
                    return False
                if "poly" in c:
                    poly = c["poly"]
                    if not isinstance(poly, dict) or poly.get("A") != c.get("A") or poly.get("b") != c.get("b"):
                        return False
                if not verify_cert_bundle(c):
                    return False
            return True
        A, b = cert_dict["A"], cert_dict["b"]
        if kind == "upper":
            e, w = cert_dict["expr"], cert_dict["cert"]
            return _is_expr(e) and _check_upper(A, b, w["p"], w["q"], e["c"], e["c0"], cert_dict["U"])
        if kind == "lower":
            e, w = cert_dict["expr"], cert_dict["cert"]
            return _is_expr(e) and _is_int(cert_dict["L"]) and _check_upper(A, b, w["p"], w["q"], [-x for x in e["c"]], -e["c0"], -cert_dict["L"])
        if kind == "bce":
            return _check_bce(A, b, cert_dict["idx"], cert_dict["len"], cert_dict["cert_lo"], cert_dict["cert_hi"])
        if kind == "overflow":
            e, lo, hi = cert_dict["expr"], cert_dict["lo"], cert_dict["hi"]
            return (_is_expr(e) and _is_int(lo) and _is_int(hi) and lo <= hi
                    and _check_upper(A, b, cert_dict["cert_lo"]["p"], cert_dict["cert_lo"]["q"], [-x for x in e["c"]], -e["c0"], -lo)
                    and _check_upper(A, b, cert_dict["cert_hi"]["p"], cert_dict["cert_hi"]["q"], e["c"], e["c0"], hi))
        if kind == "disjoint":
            r1, r2, w, dflag = cert_dict["r1"], cert_dict["r2"], cert_dict["cert"], cert_dict["dir"]
            if not (type(dflag) is bool or dflag in ("r1_before_r2", "r2_before_r1")) or not all(_is_expr(x) for x in (r1["lo"], r1["hi"], r2["lo"], r2["hi"])):
                return False
            e1, e2 = (r1["hi"], r2["lo"]) if (dflag is True or dflag == "r1_before_r2") else (r2["hi"], r1["lo"])
            return _check_upper(A, b, w["p"], w["q"], *_sub_expr(e1, e2), 0)
        if kind == "infeasible":
            return _check_infeasible(A, b, cert_dict["cert"]["p"])
        if kind == "2d_stencil":
            rc, cc = cert_dict["row_cert"], cert_dict["col_cert"]
            return _check_bce(A, b, cert_dict["row"], cert_dict["H"], rc["lo"], rc["hi"]) and _check_bce(A, b, cert_dict["col"], cert_dict["W"], cc["lo"], cc["hi"])
        return False
    except (KeyError, TypeError, ValueError):
        return False


# =============================================================================
# PART 2: EXACT RATIONAL TWO-PHASE BLAND SIMPLEX & FARKAS LP SOLVER
# =============================================================================

def _pivot(T, basis, p, q):
    """Exact rational Gauss-Jordan pivot on (p, q)."""
    piv = T[p][q]
    row_p = [v / piv if v else v for v in T[p]]
    T[p] = row_p
    # tableaux are sparse: only the columns the pivot row fills can change
    filled = [(k, v) for k, v in enumerate(row_p) if v]
    for i in range(len(T)):
        if i == p:
            continue
        factor = T[i][q]
        if factor:
            row_i = list(T[i])
            for k, v in filled:
                row_i[k] -= factor * v
            T[i] = row_i
    basis[p] = q


def _simplex_minimize(T, basis, n_active_cols, max_iter=50000):
    """
    Run exact rational simplex with Bland's anti-cycling rule on columns [0..n_active_cols-1].
    Row len(T)-1 is the reduced-cost row; column len(T[0])-1 is RHS.
    Returns:
      ("optimal", None)
      ("unbounded", entering_col)
    """
    n_rows = len(T) - 1
    rhs_col = len(T[0]) - 1
    for _ in range(max_iter):
        # Bland's entering rule: smallest index q < n_active_cols with reduced cost < 0
        q = None
        obj_row = T[n_rows]
        for k in range(n_active_cols):
            if obj_row[k] < 0:
                q = k
                break
        if q is None:
            return "optimal", None

        # Bland's leaving rule: minimum ratio T[i][rhs] / T[i][q] for T[i][q] > 0,
        # tie-break by smallest basic variable index basis[i].
        p = None
        best_ratio = None
        for i in range(n_rows):
            a_iq = T[i][q]
            if a_iq > 0:
                ratio = T[i][rhs_col] / a_iq
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[p]):
                    best_ratio = ratio
                    p = i
        if p is None:
            return "unbounded", q

        _pivot(T, basis, p, q)

    raise RuntimeError("Simplex iteration limit exceeded")


_LP_MEMO = {}


def _copy_lp(v):
    if isinstance(v, list):
        return list(v)
    if isinstance(v, tuple):
        return tuple(_copy_lp(x) for x in v)
    return v


def _solve_standard_lp(M, rhs, obj):
    """`_solve_standard_lp_uncached`, remembered: the compiler asks the same LP several times."""
    key = (tuple(map(tuple, M)), tuple(rhs), tuple(obj))
    hit = _LP_MEMO.get(key)
    if hit is None:
        if len(_LP_MEMO) >= 4096:
            _LP_MEMO.clear()
        hit = _LP_MEMO[key] = _solve_standard_lp_uncached(M, rhs, obj)
    return _copy_lp(hit)


def _solve_standard_lp_uncached(M, rhs, obj):
    """
    Solve exact rational standard-form LP:
        min  obj^T y
        s.t. M y = rhs,  y >= 0
    where M is (d x m), rhs is length d, obj is length m.

    Returns a tuple (status, payload):
      ("optimal",    (y, opt_val, dual_x))    -- M y = rhs, y >= 0, M^T dual_x <= obj, rhs^T dual_x = obj^T y
      ("unbounded",  (y0, ray, ray_cost))     -- M y0 = rhs, y0 >= 0, M ray = 0, ray >= 0, obj^T ray = ray_cost < 0
      ("infeasible", dual_ray)                -- M^T dual_ray <= 0, rhs^T dual_ray > 0
    """
    d = len(M)
    m = len(obj)
    assert len(rhs) == d

    # Sign-flip rows so rhs_tilde >= 0
    signs = [1 if rhs[j] >= 0 else -1 for j in range(d)]
    total_cols = m + d  # columns [0..m-1] = y, [m..m+d-1] = artificials

    # Build Phase 1 tableau: minimize sum(a_j)
    T = []
    for j in range(d):
        s = Fraction(signs[j])
        row = [s * Fraction(M[j][k]) for k in range(m)]
        row.extend(Fraction(1 if j == j2 else 0) for j2 in range(d))
        row.append(s * Fraction(rhs[j]))
        T.append(row)

    basis = [m + j for j in range(d)]

    # Phase 1 reduced-cost row: g_k = 0 (k < m), g_{m+j} = 1, subtract sum of constraint rows
    obj_row = [Fraction(0)] * (total_cols + 1)
    for j in range(d):
        obj_row[m + j] = Fraction(1)
    for j in range(d):
        for k in range(total_cols + 1):
            obj_row[k] -= T[j][k]
    T.append(obj_row)

    status, _ = _simplex_minimize(T, basis, total_cols)
    assert status == "optimal"

    phase1_val = -T[d][total_cols]
    if phase1_val > 0:
        # Phase 1 infeasible -> extract exact Farkas ray: pi_j = 1 - T[d][m + j]
        dual_ray = [Fraction(signs[j]) * (Fraction(1) - T[d][m + j]) for j in range(d)]
        return "infeasible", dual_ray

    # Drive any degenerate artificial variables out of the basis when possible
    for i in range(d):
        if basis[i] >= m:
            for k in range(m):
                if T[i][k] != 0:
                    _pivot(T, basis, i, k)
                    break

    # Build Phase 2 objective row keeping artificial columns as passive shadow columns
    # g_k = obj[k] for k < m, g_{m+j} = 0 for artificials
    g = [Fraction(obj[k]) for k in range(m)] + [Fraction(0)] * d
    obj_row2 = list(g) + [Fraction(0)]
    for i in range(d):
        cb = g[basis[i]]
        if cb != 0:
            for k in range(total_cols + 1):
                obj_row2[k] -= cb * T[i][k]
    T[d] = obj_row2

    status2, entering = _simplex_minimize(T, basis, m)
    if status2 == "unbounded":
        y0 = [Fraction(0)] * m
        ray = [Fraction(0)] * m
        for i in range(d):
            if basis[i] < m:
                y0[basis[i]] = T[i][total_cols]
                ray[basis[i]] = -T[i][entering]
        ray[entering] = Fraction(1)
        ray_cost = T[d][entering]
        return "unbounded", (y0, ray, ray_cost)

    y = [Fraction(0)] * m
    for i in range(d):
        if basis[i] < m:
            y[basis[i]] = T[i][total_cols]
    opt_val = -T[d][total_cols]
    # Exact primal optimal solution from shadow artificial columns: pi_j = 0 - T[d][m + j]
    dual_x = [Fraction(signs[j]) * (-T[d][m + j]) for j in range(d)]
    return "optimal", (y, opt_val, dual_x)


def _clear_denominators(y_frac):
    """Convert non-negative list[Fraction] to reduced exact integer certificate (p, q) with q > 0."""
    q = 1
    for v in y_frac:
        q = lcm(q, v.denominator)
    p = [int(v * q) for v in y_frac]
    g = q
    for pi in p:
        g = gcd(g, pi)
    if g > 1:
        q //= g
        p = [pi // g for pi in p]
    return p, q


def solve_farkas_infeasible(A, b):
    """
    Decide whether P = { x : A x <= b } is infeasible.
    Returns:
      (p, None)            if infeasible, where p is list[int] >= 0 with A^T p = 0 and b^T p < 0.
      (None, feasible_x)   if feasible, where feasible_x is list[Fraction] with A x <= b.
    """
    m = len(A)
    if len(b) != m:
        raise ValueError("Length mismatch between A and b")
    d = len(A[0]) if m > 0 else 0
    if any(len(row) != d for row in A):
        raise ValueError("Ragged matrix A: all rows must have equal length")
    if m == 0:
        return None, [Fraction(0)] * d
    if d == 0:
        for i, bi in enumerate(b):
            if bi < 0:
                p = [0] * m
                p[i] = 1
                return p, None
        return None, []

    # Solve A^T y = 0, b^T y = -1, y >= 0 via _solve_standard_lp with zero objective
    M = [[A[i][j] for i in range(m)] for j in range(d)] + [list(b)]
    rhs = [0] * d + [-1]
    obj = [0] * m
    status, payload = _solve_standard_lp(M, rhs, obj)
    if status == "optimal":
        y, _, _ = payload
        p, _ = _clear_denominators(y)
        assert _check_infeasible(A, b, p)
        return p, None
    assert status == "infeasible"
    dual_ray = payload
    # dual_ray = (w_0..w_{d-1}, alpha) with A w + alpha * b <= 0 and -alpha > 0 => alpha < 0
    alpha = dual_ray[d]
    assert alpha < 0
    feasible_x = [dual_ray[j] / (-alpha) for j in range(d)]
    return None, feasible_x


def solve_farkas_upper(A, b, c, c0, U):
    """
    Exact rational Farkas certificate generator for `dot(c, x) + c0 <= U` on `A x <= b`.

    Returns `(cert, counterexample)`:
      - When a Farkas upper certificate exists:
          cert = (p, q)  (exact integer list `p >= 0`, positive `int` `q > 0`),
          counterexample = None.
      - When invalid (a feasible point violates the bound):
          cert = None,
          counterexample = x (exact `list[Fraction]` with `A x <= b` and `dot(c, x) + c0 > U`).
      - When `A x <= b` is infeasible AND `c` is outside the conic hull of rows of `A`:
          cert = None, counterexample = None (caller may request `solve_farkas_infeasible`).
    """
    m = len(A)
    d = len(c)
    if len(b) != m:
        raise ValueError("Length mismatch between A and b")
    if any(len(row) != d for row in A):
        raise ValueError("Dimension mismatch between rows of A and c")

    if d == 0:
        if c0 <= U:
            return ([0] * m, 1), None
        for i, bi in enumerate(b):
            if bi < 0:
                need = c0 - U
                mult = (need + (-bi) - 1) // (-bi)
                p = [0] * m
                p[i] = mult
                return (p, 1), None
        return None, []

    if m == 0:
        if all(cj == 0 for cj in c):
            if c0 <= U:
                return ([], 1), None
            return None, [Fraction(0)] * d
        x_cex = [Fraction(0)] * d
        for j, cj in enumerate(c):
            if cj != 0:
                x_cex[j] = Fraction(U - c0 + 1, cj)
                break
        return None, x_cex

    # Solve dual LP: min b^T y  s.t.  A^T y = c,  y >= 0
    M = [[A[i][j] for i in range(m)] for j in range(d)]
    status, payload = _solve_standard_lp(M, c, b)

    if status == "optimal":
        y, opt_val, dual_x = payload
        if opt_val + Fraction(c0) <= Fraction(U):
            p, q = _clear_denominators(y)
            assert _check_upper(A, b, p, q, c, c0, U)
            return (p, q), None
        return None, dual_x

    if status == "unbounded":
        y0, ray, ray_cost = payload
        # ray_cost = b^T ray < 0; pick t >= 0 so b^T (y0 + t * ray) + c0 <= U
        cur_val = sum(Fraction(b[i]) * y0[i] for i in range(m)) + Fraction(c0)
        if cur_val <= Fraction(U):
            y = y0
        else:
            t = (cur_val - Fraction(U)) / (-ray_cost)
            y = [y0[i] + t * ray[i] for i in range(m)]
        p, q = _clear_denominators(y)
        assert _check_upper(A, b, p, q, c, c0, U)
        return (p, q), None

    # status == "infeasible": dual_ray satisfies A * dual_ray <= 0 and c^T * dual_ray > 0
    dual_ray = payload
    infeas_p, x0 = solve_farkas_infeasible(A, b)
    if infeas_p is not None:
        return None, None
    # Construct exact counterexample x0 + lam * dual_ray violating dot(c, x) + c0 <= U
    cur = sum(Fraction(c[j]) * x0[j] for j in range(d)) + Fraction(c0)
    slope = sum(Fraction(c[j]) * dual_ray[j] for j in range(d))
    assert slope > 0
    if cur > Fraction(U):
        lam = Fraction(0)
    else:
        lam = (Fraction(U) - cur + Fraction(1)) / slope
    x_cex = [x0[j] + lam * dual_ray[j] for j in range(d)]
    return None, x_cex


def solve_farkas_lower(A, b, c, c0, L):
    """Exact rational Farkas certificate generator for `L <= dot(c, x) + c0` on `A x <= b`."""
    return solve_farkas_upper(A, b, [-x for x in c], -c0, -L)


def generate_bce_bundle(A, b, idx_c, idx_c0, len_spec):
    """Generate a proof-carrying JSON bundle for BCE `0 <= idx(x) < len`."""
    cert_lo, cex_lo = solve_farkas_lower(A, b, idx_c, idx_c0, 0)
    if cert_lo is None:
        return None, cex_lo
    if _is_int(len_spec):
        cert_hi, cex_hi = solve_farkas_upper(A, b, idx_c, idx_c0, len_spec - 1)
    else:
        if not _is_expr(len_spec) or len(len_spec["c"]) != len(idx_c):
            raise ValueError("Invalid or dimension-mismatched affine len_spec")
        c_diff = [idx_c[j] - len_spec["c"][j] for j in range(len(idx_c))]
        c0_diff = idx_c0 - len_spec["c0"] + 1
        cert_hi, cex_hi = solve_farkas_upper(A, b, c_diff, c0_diff, 0)
    if cert_hi is None:
        return None, cex_hi
    bundle = {
        "kind": "bce",
        "A": A,
        "b": b,
        "idx": {"c": idx_c, "c0": idx_c0},
        "len": len_spec,
        "cert_lo": {"p": cert_lo[0], "q": cert_lo[1]},
        "cert_hi": {"p": cert_hi[0], "q": cert_hi[1]},
    }
    return bundle, None


def generate_overflow_bundle(A, b, c, c0, lo, hi):
    """Generate a proof-carrying JSON bundle for overflow-freedom `lo <= expr(x) <= hi`."""
    cert_lo, cex_lo = solve_farkas_lower(A, b, c, c0, lo)
    if cert_lo is None:
        return None, cex_lo
    cert_hi, cex_hi = solve_farkas_upper(A, b, c, c0, hi)
    if cert_hi is None:
        return None, cex_hi
    bundle = {
        "kind": "overflow",
        "A": A,
        "b": b,
        "expr": {"c": c, "c0": c0},
        "lo": lo,
        "hi": hi,
        "cert_lo": {"p": cert_lo[0], "q": cert_lo[1]},
        "cert_hi": {"p": cert_hi[0], "q": cert_hi[1]},
    }
    return bundle, None


def generate_disjoint_bundle(A, b, r1, r2):
    """Generate a proof-carrying JSON bundle for disjoint slices `[r1.lo, r1.hi)` and `[r2.lo, r2.hi)`."""
    if not (isinstance(r1, dict) and isinstance(r2, dict) and all(
        _is_expr(x) for x in (r1.get("lo"), r1.get("hi"), r2.get("lo"), r2.get("hi"))
    )):
        raise ValueError("Invalid disjoint slice range specification")
    c12, c012 = _sub_expr(r1["hi"], r2["lo"])
    cert12, _ = solve_farkas_upper(A, b, c12, c012, 0)
    if cert12 is not None:
        return {
            "kind": "disjoint",
            "A": A,
            "b": b,
            "r1": r1,
            "r2": r2,
            "dir": "r1_before_r2",
            "cert": {"p": cert12[0], "q": cert12[1]},
        }, None
    c21, c021 = _sub_expr(r2["hi"], r1["lo"])
    cert21, cex = solve_farkas_upper(A, b, c21, c021, 0)
    if cert21 is not None:
        return {
            "kind": "disjoint",
            "A": A,
            "b": b,
            "r1": r1,
            "r2": r2,
            "dir": "r2_before_r1",
            "cert": {"p": cert21[0], "q": cert21[1]},
        }, None
    return None, cex


def generate_2d_stencil_bundle(A, b, row, col, H, W):
    """Generate a proof-carrying JSON bundle for 2D stencil lifting `0 <= row*W + col < H*W`."""
    rb, cex_r = generate_bce_bundle(A, b, row["c"], row["c0"], H)
    if rb is None:
        return None, cex_r
    cb, cex_c = generate_bce_bundle(A, b, col["c"], col["c0"], W)
    if cb is None:
        return None, cex_c
    return {
        "kind": "2d_stencil",
        "A": A,
        "b": b,
        "row": row,
        "col": col,
        "H": H,
        "W": W,
        "row_cert": {"lo": rb["cert_lo"], "hi": rb["cert_hi"]},
        "col_cert": {"lo": cb["cert_lo"], "hi": cb["cert_hi"]},
    }, None


# =============================================================================
# PART 3: SELF-TEST SUITE & CLI
# =============================================================================

def _check_counterexample(A, b, c, c0, U, x):
    """Verify exact rational counterexample satisfies A x <= b and dot(c, x) + c0 > U."""
    for row, bi in zip(A, b):
        val = sum(Fraction(a) * xi for a, xi in zip(row, x))
        assert val <= Fraction(bi), f"Counterexample violates constraint: {val} > {bi}"
    obj = sum(Fraction(cj) * xi for cj, xi in zip(c, x)) + Fraction(c0)
    assert obj > Fraction(U), f"Counterexample does not violate bound: {obj} <= {U}"


def run_self_tests():
    # 1. Exact rational fractional Farkas LP synthesis: strided 2*i + 3*j + 1 < n
    A_stride = [[-1, 0, 0], [0, -1, 0], [4, 6, -2]]
    b_stride = [0, 0, -4]
    bce_bundle, cex = generate_bce_bundle(A_stride, b_stride, [2, 3, 0], 1, {"c": [0, 0, 1], "c0": 0})
    assert cex is None and bce_bundle is not None
    assert bce_bundle["cert_hi"]["q"] == 2  # genuine fractional witness y_2 = 1/2
    assert verify_cert_bundle(bce_bundle) is True

    # 2. Tight non-trivial fractional simplex LP (3D polyhedron with denominator q = 6)
    #    Constraints: 2*x + y <= 10, x + 2*y <= 11, -x <= 0, -y <= 0
    #    Maximize x + y -> optimal is (10 + 11) / 3 = 7, witness y = [1/3, 1/3, 0, 0] -> q = 3
    A_frac = [[2, 1], [1, 2], [-1, 0], [0, -1]]
    b_frac = [10, 11, 0, 0]
    cert, cex = solve_farkas_upper(A_frac, b_frac, [1, 1], 0, 7)
    assert cex is None and cert is not None
    p, q = cert
    assert q == 3 and p == [1, 1, 0, 0]
    assert verify_cert_bundle({
        "kind": "upper", "A": A_frac, "b": b_frac,
        "expr": {"c": [1, 1], "c0": 0}, "U": 7, "cert": {"p": p, "q": q}
    }) is True

    # 2b. Tighter bound U = 6 MUST fail and return exact rational counterexample (x=3, y=4 -> 7 > 6)!
    cert_fail, cex_fail = solve_farkas_upper(A_frac, b_frac, [1, 1], 0, 6)
    assert cert_fail is None and cex_fail is not None
    _check_counterexample(A_frac, b_frac, [1, 1], 0, 6, cex_fail)

    # 3. 2D Stencil (y + 1) * W + (x - 1) auto-synthesized and verified
    A_st = [[-1, 0, 0, 0], [1, 0, -1, 0], [0, -1, 0, 0], [0, 1, 0, -1]]
    b_st = [-1, -2, -1, -1]
    st_bundle, cex_st = generate_2d_stencil_bundle(
        A_st, b_st,
        row={"c": [1, 0, 0, 0], "c0": 1},
        col={"c": [0, 1, 0, 0], "c0": -1},
        H={"c": [0, 0, 1, 0], "c0": 0},
        W={"c": [0, 0, 0, 1], "c0": 0},
    )
    assert cex_st is None and st_bundle is not None
    assert verify_cert_bundle(st_bundle) is True

    # 3b. Off-by-1 2D stencil (y + 2) * W + (x - 1) MUST fail with exact counterexample!
    st_bad, cex_st_bad = generate_2d_stencil_bundle(
        A_st, b_st,
        row={"c": [1, 0, 0, 0], "c0": 2},
        col={"c": [0, 1, 0, 0], "c0": -1},
        H={"c": [0, 0, 1, 0], "c0": 0},
        W={"c": [0, 0, 0, 1], "c0": 0},
    )
    assert st_bad is None and cex_st_bad is not None
    # Verify counterexample has y + 2 >= H
    assert cex_st_bad[0] + 2 >= cex_st_bad[2]

    # 4. Overflow-freedom bundle (i32)
    A_ov = [[-1, 0], [1, 0], [0, -1], [0, 1]]
    b_ov = [1000000, 1000000, 1000000, 1000000]
    ov_bundle, cex_ov = generate_overflow_bundle(
        A_ov, b_ov, [1000, -500], 42, -2147483648, 2147483647
    )
    assert cex_ov is None and ov_bundle is not None
    assert verify_cert_bundle(ov_bundle) is True

    # 5. Disjoint slice bundles (both orderings + overlapping rejection)
    A_sp = [[-1, 0], [1, -1]]
    b_sp = [0, 0]
    r_left = {"lo": {"c": [0, 0], "c0": 0}, "hi": {"c": [1, 0], "c0": 0}}
    r_right = {"lo": {"c": [1, 0], "c0": 0}, "hi": {"c": [0, 1], "c0": 0}}
    disj_b1, cex_d1 = generate_disjoint_bundle(A_sp, b_sp, r_left, r_right)
    assert cex_d1 is None and disj_b1 is not None and disj_b1["dir"] == "r1_before_r2"
    assert verify_cert_bundle(disj_b1) is True

    disj_b2, cex_d2 = generate_disjoint_bundle(A_sp, b_sp, r_right, r_left)
    assert cex_d2 is None and disj_b2 is not None and disj_b2["dir"] == "r2_before_r1"
    assert verify_cert_bundle(disj_b2) is True

    r_overlap = {"lo": {"c": [0, 0], "c0": 0}, "hi": {"c": [1, 0], "c0": 1}}
    disj_bad, cex_dbad = generate_disjoint_bundle(A_sp, b_sp, r_overlap, r_right)
    assert disj_bad is None and cex_dbad is not None

    # 6. Infeasible dead branch synthesis & verification
    A_dead = [[1, 1], [-2, -2]]
    b_dead = [4, -9]
    p_inf, x_feas = solve_farkas_infeasible(A_dead, b_dead)
    assert x_feas is None and p_inf is not None
    inf_bundle = {"kind": "infeasible", "A": A_dead, "b": b_dead, "cert": {"p": p_inf}}
    assert verify_cert_bundle(inf_bundle) is True

    # 6b. Infeasible polyhedron used inside solve_farkas_upper (unbounded dual ray case!)
    cert_inf_up, cex_inf_up = solve_farkas_upper(A_dead, b_dead, [1, 1], 0, -1000)
    assert cex_inf_up is None and cert_inf_up is not None
    assert verify_cert_bundle({
        "kind": "upper", "A": A_dead, "b": b_dead,
        "expr": {"c": [1, 1], "c0": 0}, "U": -1000,
        "cert": {"p": cert_inf_up[0], "q": cert_inf_up[1]},
    }) is True

    # 7. Unbounded primal direction counterexample (Phase 1 infeasible dual)
    A_unb = [[-1, 0]]  # only x >= 0; y is unconstrained!
    b_unb = [0]
    cert_unb, cex_unb = solve_farkas_upper(A_unb, b_unb, [1, 2], 0, 100)
    assert cert_unb is None and cex_unb is not None
    _check_counterexample(A_unb, b_unb, [1, 2], 0, 100, cex_unb)

    # 8. Rank-deficient A^T (redundant constraint + unused variable)
    A_rd = [[1, 0, 0], [2, 0, 0], [-1, 0, 0]]
    b_rd = [5, 10, 0]
    cert_rd, cex_rd = solve_farkas_upper(A_rd, b_rd, [1, 0, 0], 0, 5)
    assert cex_rd is None and cert_rd is not None
    assert verify_cert_bundle({
        "kind": "upper", "A": A_rd, "b": b_rd,
        "expr": {"c": [1, 0, 0], "c0": 0}, "U": 5,
        "cert": {"p": cert_rd[0], "q": cert_rd[1]},
    }) is True

    # 9. Empty polyhedron (m = 0) & 0D polyhedron (d = 0)
    cert_m0, cex_m0 = solve_farkas_upper([], [], [0, 0], 3, 5)
    assert cert_m0 == ([], 1) and cex_m0 is None
    cert_m0_fail, cex_m0_fail = solve_farkas_upper([], [], [1, 0], 0, 5)
    assert cert_m0_fail is None and cex_m0_fail is not None
    _check_counterexample([], [], [1, 0], 0, 5, cex_m0_fail)

    cert_d0, cex_d0 = solve_farkas_upper([[]], [-1], [], 10, 0)
    assert cert_d0 == ([10], 1) and cex_d0 is None

    # 10. Adversarial Corrupted Certificates (100% rejection by trusted verifier!)
    # 10a. Negative multiplier p[i] < 0
    bad_neg = json.loads(json.dumps(bce_bundle))
    bad_neg["cert_lo"]["p"][0] = -1
    assert verify_cert_bundle(bad_neg) is False

    # 10b. Zero or negative denominator q <= 0
    for bad_q in (0, -1, -2):
        bad_q_b = json.loads(json.dumps(bce_bundle))
        bad_q_b["cert_hi"]["q"] = bad_q
        assert verify_cert_bundle(bad_q_b) is False

    # 10c. Off-by-1 b loosening
    bad_b = json.loads(json.dumps(bce_bundle))
    bad_b["b"][2] = -3  # 4i + 6j - 2n <= -3 no longer proves 2i + 3j + 1 < n!
    assert verify_cert_bundle(bad_b) is False

    # 10d. Mismatched row combination
    bad_comb = json.loads(json.dumps(bce_bundle))
    bad_comb["cert_hi"]["p"][0] = 1
    assert verify_cert_bundle(bad_comb) is False

    # 10e. Type-confusion attacks: float or bool masquerading as int!
    bad_float = json.loads(json.dumps(bce_bundle))
    bad_float["cert_hi"]["q"] = json.loads("2.0")
    assert verify_cert_bundle(bad_float) is False

    bad_bool = json.loads(json.dumps(bce_bundle))
    bad_bool["cert_hi"]["p"][2] = True
    assert verify_cert_bundle(bad_bool) is False

    bad_bool_expr = json.loads(json.dumps(bce_bundle))
    bad_bool_expr["idx"]["c0"] = True
    assert verify_cert_bundle(bad_bool_expr) is False

    bad_int_dir = json.loads(json.dumps(disj_b1))
    bad_int_dir["dir"] = 1
    assert verify_cert_bundle(bad_int_dir) is False

    # 10f. Ragged A matrix or mismatched lengths
    bad_ragged = {
        "kind": "upper", "A": [[1, 0], [1]], "b": [1, 1],
        "expr": {"c": [1, 0], "c0": 0}, "U": 1, "cert": {"p": [1, 0], "q": 1}
    }
    assert verify_cert_bundle(bad_ragged) is False

    bad_len = json.loads(json.dumps(bce_bundle))
    bad_len["cert_lo"]["p"].append(0)
    assert verify_cert_bundle(bad_len) is False

    # 10g. Corrupted infeasible bundle (dot(p, b) == 0 is NOT infeasible!)
    bad_inf = {"kind": "infeasible", "A": [[1, 1], [-2, -2]], "b": [4, -8], "cert": {"p": [2, 1]}}
    assert verify_cert_bundle(bad_inf) is False

    # 10h. Corrupted overflow bundle (lo > hi)
    bad_ov = json.loads(json.dumps(ov_bundle))
    bad_ov["lo"], bad_ov["hi"] = 10, 5
    assert verify_cert_bundle(bad_ov) is False

    # 10i. Corrupted 2D stencil bundle (tampered col_cert)
    bad_st = json.loads(json.dumps(st_bundle))
    bad_st["col_cert"]["hi"]["p"] = [0, 0, 0, 0]
    assert verify_cert_bundle(bad_st) is False

    # 10j. Disjoint bundle with missing/corrupted unused endpoints -> MUST REJECT
    bad_disj_unused = json.loads(json.dumps(disj_b1))
    bad_disj_unused["r1"]["lo"] = "GARBAGE"
    assert verify_cert_bundle(bad_disj_unused) is False

    bad_disj_float = json.loads(json.dumps(disj_b1))
    bad_disj_float["r2"]["hi"]["c"] = [json.loads("0.0"), 1]
    assert verify_cert_bundle(bad_disj_float) is False

    bad_disj_missing = json.loads(json.dumps(disj_b1))
    del bad_disj_missing["r1"]["lo"]
    assert verify_cert_bundle(bad_disj_missing) is False

    # 10k. Unknown kind / malformed / non-dict roots
    assert verify_cert_bundle({"kind": "magic", "A": [], "b": []}) is False
    assert verify_cert_bundle({}) is False
    for bad_root in (None, [], 42, "hello", True):
        assert verify_cert_bundle(bad_root) is False

    # 10l. Solver/generator input validation rejects ragged matrices & malformed ranges
    for fn, args in [
        (solve_farkas_upper, ([[1, 0], [1]], [1, 1], [1, 0], 0, 1)),
        (solve_farkas_infeasible, ([[1, 0], [1]], [1, 1])),
        (solve_farkas_infeasible, ([[1, 0]], [1, 2])),
        (generate_bce_bundle, ([[-1, 0], [1, -1]], [0, -1], [1, 0], 0, {"c": [0], "c0": 0})),
        (generate_disjoint_bundle, ([[-1, 0], [1, -1]], [0, 0], {"lo": "BAD", "hi": {"c": [1, 0], "c0": 0}}, r_right)),
    ]:
        raised = False
        try:
            fn(*args)
        except ValueError:
            raised = True
        assert raised, f"{fn.__name__} failed to raise ValueError on invalid input"

    # 11. Beale's classic cycling LP (verifies Bland's anti-cycling rule!)
    A_beale = [
        [1, -32, -4, 36], [1, -24, -1, 6], [0, 0, 1, 0],
        [-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1],
    ]
    b_beale = [0, 0, 1, 0, 0, 0, 0]
    c_beale = [3, -80, 2, -24]
    cert_bl, cex_bl = solve_farkas_upper(A_beale, b_beale, c_beale, 0, 5)
    assert cert_bl is not None and cex_bl is None
    assert verify_cert_bundle({
        "kind": "upper", "A": A_beale, "b": b_beale,
        "expr": {"c": c_beale, "c0": 0}, "U": 5, "cert": {"p": cert_bl[0], "q": cert_bl[1]}
    }) is True
    cert_bl_fail, cex_bl_fail = solve_farkas_upper(A_beale, b_beale, c_beale, 0, 4)
    assert cert_bl_fail is None and cex_bl_fail is not None
    _check_counterexample(A_beale, b_beale, c_beale, 0, 4, cex_bl_fail)

    # 12. Deterministic randomized fuzzing (250 polyhedra: degenerate, rank-deficient, unbounded, infeasible)
    rng = random.Random(202609)
    for trial in range(250):
        d = rng.choice([0, 1, 2, 3, 4, 5])
        m = rng.choice([0, 1, 2, 3, 5, 8])
        A_r, b_r = [], []
        for i in range(m):
            if trial % 3 == 0:
                row = [rng.choice([-2, -1, 0, 0, 1, 2]) for _ in range(d)]
                bi = rng.choice([0, 0, -1, 1])
            elif trial % 3 == 1 and A_r and rng.randint(0, 1) == 0:
                k = rng.choice([-2, -1, 0, 1, 2])
                row = [k * v for v in rng.choice(A_r)]
                bi = rng.randint(-3, 3)
            else:
                row = [rng.randint(-4, 4) for _ in range(d)]
                bi = rng.randint(-6, 6)
            A_r.append(row)
            b_r.append(bi)
        c_r = [rng.randint(-3, 3) for _ in range(d)]
        c0_r = rng.randint(-4, 4)
        U_r = rng.randint(-8, 8)
        cert_r, cex_r = solve_farkas_upper(A_r, b_r, c_r, c0_r, U_r)
        if cert_r is not None:
            assert cex_r is None
            assert verify_cert_bundle({
                "kind": "upper", "A": A_r, "b": b_r,
                "expr": {"c": c_r, "c0": c0_r}, "U": U_r,
                "cert": {"p": cert_r[0], "q": cert_r[1]},
            }) is True
        elif cex_r is not None:
            _check_counterexample(A_r, b_r, c_r, c0_r, U_r, cex_r)
        else:
            p_inf_r, x_f_r = solve_farkas_infeasible(A_r, b_r)
            assert p_inf_r is not None and x_f_r is None
            assert verify_cert_bundle({"kind": "infeasible", "A": A_r, "b": b_r, "cert": {"p": p_inf_r}}) is True

    # 13. JSON round-trip serialization verification
    for name, bnd in [
        ("bce", bce_bundle),
        ("2d_stencil", st_bundle),
        ("overflow", ov_bundle),
        ("disjoint", disj_b1),
        ("infeasible", inf_bundle),
    ]:
        reloaded = json.loads(json.dumps(bnd))
        assert verify_cert_bundle(reloaded) is True, f"JSON round-trip failed for {name}"

    print("[PASS] Exact rational Two-Phase Bland Simplex Farkas solver (Beale cycling + 250 fuzzed polyhedra)")
    print("[PASS] Tiny independent proof-carrying bundle verifier (bce, overflow, disjoint, infeasible, 2d_stencil)")
    print("[PASS] Adversarial corrupted/type-confused certificates (100% rejected)")
    print("ALL BRIQUE 9 PYTHON FARKAS CERTIFICATE TESTS PASSED!")


def main(argv):
    if len(argv) == 1:
        run_self_tests()
        return 0
    if len(argv) == 2:
        try:
            with open(argv[1], "r", encoding="utf-8") as fh:
                bundle = json.load(fh)
        except (OSError, json.JSONDecodeError) as exc:
            print(f"INVALID ({exc})", file=sys.stderr)
            return 1
        ok = verify_cert_bundle(bundle)
        if ok and isinstance(bundle, dict) and bundle.get("kind") == "bundle":
            print(f"VALID ({len(bundle['certificates'])} certificates)")
        else:
            print("VALID" if ok else "INVALID")
        return 0 if ok else 1
    print(f"Usage: {argv[0]} [cert.json]", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
