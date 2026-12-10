"""Exact Rational LDL^T Sum-of-Squares (SOS) Non-Linear Certificate Engine for ZC.

Pure stdlib Python 3 — STRICT ZERO-FLOAT POLICY:
  - ZERO floating-point literals
  - ZERO `float()` calls
  - ZERO `/` (true-division) operators anywhere in this module
  - Exact arbitrary-precision `int`, `//`, and `fractions.Fraction` ONLY.

Inspired by `leanprover/sos` (`SOS.LDL`, `SOS.Certificate`, `SOS.Engine`) and
`leanprover/lp` (`LP.Verify`) indexed in `zcmath/math_rag.db`.

Formal Lean 4.36.0 Core backing: `lean4/ZcvidSosLdlCert.lean`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isqrt
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple


# ============================================================================
# 1. Exact Rational Helpers (ZERO `/`, ZERO float)
# ============================================================================

Monomial = Tuple[Tuple[str, int], ...]
CONST_MONOMIAL: Monomial = ()


def _to_frac(v: Fraction | int) -> Fraction:
    if isinstance(v, Fraction):
        return v
    if isinstance(v, bool) or not isinstance(v, int):
        raise TypeError(f"expected exact int or Fraction, got {type(v).__name__}")
    return Fraction(v, 1)


def _frac_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division `a / b` without Python's `/` operator."""
    if b == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def _lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return abs(a * b) // gcd(abs(a), abs(b))


def _frac_to_pair(v: Fraction) -> List[int]:
    return [int(v.numerator), int(v.denominator)]


def _pair_to_frac(pair: Any) -> Optional[Fraction]:
    if (
        isinstance(pair, (list, tuple))
        and len(pair) == 2
        and type(pair[0]) is int
        and type(pair[1]) is int
        and pair[1] > 0
    ):
        return Fraction(pair[0], pair[1])
    return None


def _monomial_canonical(items: Iterable[Tuple[str, int]]) -> Monomial:
    acc: Dict[str, int] = {}
    for var, exp in items:
        if exp < 0:
            raise ValueError(f"negative exponent {exp} for variable {var!r}")
        if exp > 0:
            acc[var] = acc.get(var, 0) + exp
    return tuple(sorted(acc.items()))


def monomial_mul(m1: Monomial, m2: Monomial) -> Monomial:
    if not m1:
        return m2
    if not m2:
        return m1
    acc: Dict[str, int] = dict(m1)
    for var, exp in m2:
        acc[var] = acc.get(var, 0) + exp
    return tuple(sorted(acc.items()))


def monomial_degree(m: Monomial) -> int:
    return sum(exp for _, exp in m)


def format_monomial(m: Monomial) -> str:
    if not m:
        return "1"
    parts: List[str] = []
    for var, exp in m:
        if exp == 1:
            parts.append(var)
        else:
            parts.append(f"{var}^{exp}")
    return "*".join(parts)


# ============================================================================
# 2. Exact Multivariate Rational Polynomial (`Poly`)
# ============================================================================


@dataclass(frozen=True)
class Poly:
    """Immutable canonical multivariate polynomial over Q (sorted non-zero terms)."""

    terms: Tuple[Tuple[Monomial, Fraction], ...]

    @classmethod
    def zero(cls) -> "Poly":
        return cls(())

    @classmethod
    def const(cls, value: Fraction | int) -> "Poly":
        f = _to_frac(value)
        if f == 0:
            return cls(())
        return cls(((CONST_MONOMIAL, f),))

    @classmethod
    def var(cls, name: str) -> "Poly":
        return cls(((((name, 1),), Fraction(1, 1)),))

    @classmethod
    def from_monomial(cls, mono: Monomial, coeff: Fraction | int = 1) -> "Poly":
        f = _to_frac(coeff)
        if f == 0:
            return cls(())
        return cls(((_monomial_canonical(mono), f),))

    @classmethod
    def from_dict(cls, mapping: Mapping[Monomial, Fraction | int]) -> "Poly":
        acc: Dict[Monomial, Fraction] = {}
        for m, c in mapping.items():
            fc = _to_frac(c)
            if fc == 0:
                continue
            cm = _monomial_canonical(m)
            nv = acc.get(cm, Fraction(0, 1)) + fc
            if nv == 0:
                acc.pop(cm, None)
            else:
                acc[cm] = nv
        ordered = tuple(sorted(acc.items(), key=lambda kv: (monomial_degree(kv[0]), kv[0])))
        return cls(ordered)

    def as_dict(self) -> Dict[Monomial, Fraction]:
        return dict(self.terms)

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def degree(self) -> int:
        if not self.terms:
            return 0
        return max(monomial_degree(m) for m, _ in self.terms)

    def vars(self) -> Tuple[str, ...]:
        vs = set()
        for m, _ in self.terms:
            for v, _ in m:
                vs.add(v)
        return tuple(sorted(vs))

    def coeff(self, mono: Monomial) -> Fraction:
        cm = _monomial_canonical(mono)
        for m, c in self.terms:
            if m == cm:
                return c
        return Fraction(0, 1)

    def neg(self) -> "Poly":
        return Poly(tuple((m, -c) for m, c in self.terms))

    def scale(self, k: Fraction | int) -> "Poly":
        fk = _to_frac(k)
        if fk == 0 or not self.terms:
            return Poly.zero()
        return Poly(tuple((m, c * fk) for m, c in self.terms))

    def add(self, other: "Poly") -> "Poly":
        acc = self.as_dict()
        for m, c in other.terms:
            nv = acc.get(m, Fraction(0, 1)) + c
            if nv == 0:
                acc.pop(m, None)
            else:
                acc[m] = nv
        return Poly.from_dict(acc)

    def sub(self, other: "Poly") -> "Poly":
        return self.add(other.neg())

    def mul(self, other: "Poly") -> "Poly":
        if not self.terms or not other.terms:
            return Poly.zero()
        acc: Dict[Monomial, Fraction] = {}
        for m1, c1 in self.terms:
            for m2, c2 in other.terms:
                mm = monomial_mul(m1, m2)
                nv = acc.get(mm, Fraction(0, 1)) + (c1 * c2)
                if nv == 0:
                    acc.pop(mm, None)
                else:
                    acc[mm] = nv
        return Poly.from_dict(acc)

    def square(self) -> "Poly":
        return self.mul(self)

    def eval_at(self, env: Mapping[str, Fraction | int]) -> Fraction:
        total = Fraction(0, 1)
        for m, c in self.terms:
            term = c
            for var, exp in m:
                val = _to_frac(env[var])
                term *= val ** exp
            total += term
        return total

    def to_json_list(self) -> List[Dict[str, Any]]:
        return [
            {
                "mono": [[v, int(e)] for v, e in m],
                "coeff": _frac_to_pair(c),
            }
            for m, c in self.terms
        ]

    @classmethod
    def from_json_list(cls, data: Any) -> Optional["Poly"]:
        if not isinstance(data, list):
            return None
        acc: Dict[Monomial, Fraction] = {}
        for item in data:
            if not isinstance(item, dict):
                return None
            raw_m = item.get("mono")
            raw_c = item.get("coeff")
            fc = _pair_to_frac(raw_c)
            if fc is None or not isinstance(raw_m, list):
                return None
            mono_items: List[Tuple[str, int]] = []
            for pair in raw_m:
                if (
                    not isinstance(pair, list)
                    or len(pair) != 2
                    or not isinstance(pair[0], str)
                    or type(pair[1]) is not int
                    or pair[1] <= 0
                ):
                    return None
                mono_items.append((pair[0], pair[1]))
            m = _monomial_canonical(mono_items)
            acc[m] = acc.get(m, Fraction(0, 1)) + fc
        return cls.from_dict(acc)

    def format_human(self) -> str:
        if not self.terms:
            return "0"
        parts: List[str] = []
        for m, c in self.terms:
            m_str = format_monomial(m)
            c_str = str(c.numerator) if c.denominator == 1 else f"({c.numerator}/{c.denominator})"
            if not m:
                parts.append(c_str)
            elif c == 1:
                parts.append(m_str)
            elif c == -1:
                parts.append(f"-{m_str}")
            else:
                parts.append(f"{c_str}*{m_str}")
        return " + ".join(parts)


# ============================================================================
# 3. Exact Rational Symmetric Matrix LDL^T Decomposition (`ldl_decompose`)
#    Shared single source of truth from `zclang/nonlinear_cert.py` (Section 8)
# ============================================================================

from zclang.nonlinear_cert import (
    LdlResult,
    certify_sos_psd_matrix,
    is_unit_lower_triangular,
    ldl_decompose,
    reconstruct_ldl_matrix,
)


def ldl_to_weighted_squares(
    L: Sequence[Sequence[Fraction | int]],
    D: Sequence[Fraction | int],
    monomials: Sequence[Monomial],
) -> Tuple[Tuple[Fraction, Poly], ...]:
    """Compute `(D_j, w_j)` with `w = L^T m(x)` so `m^T L D L^T m = sum_j D_j * w_j^2`.

    Mirrors `SOS.LDL.transposeMulBasis` + `SOS.LDL.reconstruct` from `leanprover/sos`.
    """
    n = len(monomials)
    if len(L) != n or len(D) != n:
        raise ValueError("dimension mismatch in ldl_to_weighted_squares")
    terms: List[Tuple[Fraction, Poly]] = []
    for j in range(n):
        dj = _to_frac(D[j])
        if dj == 0:
            continue
        acc: Dict[Monomial, Fraction] = {}
        for i in range(j, n):
            lij = _to_frac(L[i][j])
            if lij != 0:
                mi = _monomial_canonical(monomials[i])
                acc[mi] = acc.get(mi, Fraction(0, 1)) + lij
        wj = Poly.from_dict(acc)
        if not wj.is_zero():
            terms.append((dj, wj))
    return tuple(terms)


def eval_ldl_poly(
    L: Sequence[Sequence[Fraction | int]],
    D: Sequence[Fraction | int],
    monomials: Sequence[Monomial],
) -> Poly:
    """Symbolically expand `m(x)^T L D L^T m(x)` as an exact `Poly`."""
    n = len(monomials)
    if n == 0:
        return Poly.zero()
    Q = reconstruct_ldl_matrix(L, D)
    acc: Dict[Monomial, Fraction] = {}
    for i in range(n):
        mi = _monomial_canonical(monomials[i])
        for j in range(n):
            qij = Q[i][j]
            if qij == 0:
                continue
            mm = monomial_mul(mi, _monomial_canonical(monomials[j]))
            nv = acc.get(mm, Fraction(0, 1)) + qij
            if nv == 0:
                acc.pop(mm, None)
            else:
                acc[mm] = nv
    return Poly.from_dict(acc)


# ============================================================================
# 4. Gram Matrix Construction for Degree <= 2 Polynomials
# ============================================================================


def build_deg2_monomial_basis(
    vars_order: Sequence[str],
    *,
    include_const: bool = True,
) -> Tuple[Monomial, ...]:
    """Build canonical degree-<=1 monomial basis `(1, x_1, ..., x_d)` (or homogeneous)."""
    out: List[Monomial] = []
    if include_const:
        out.append(CONST_MONOMIAL)
    for v in vars_order:
        out.append(((v, 1),))
    return tuple(out)


def poly_to_unique_gram(
    poly: Poly,
    monomials: Sequence[Monomial],
) -> Optional[Tuple[Tuple[Fraction, ...], ...]]:
    """Build the unique symmetric Gram matrix `Q` such that `m(x)^T Q m(x) = poly(x)`.

    Valid for degree-<=2 polynomials over linear/constant basis `monomials`.
    Returns `None` if `poly` contains terms not representable by `m_i * m_j`.
    """
    n = len(monomials)
    pair_slots: Dict[Monomial, List[Tuple[int, int]]] = {}
    for i in range(n):
        mi = _monomial_canonical(monomials[i])
        for j in range(i, n):
            mj = _monomial_canonical(monomials[j])
            prod = monomial_mul(mi, mj)
            pair_slots.setdefault(prod, []).append((i, j))

    Q = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    half = Fraction(1, 2)
    for m, c in poly.terms:
        slots = pair_slots.get(m)
        if not slots or len(slots) != 1:
            return None
        i, j = slots[0]
        if i == j:
            Q[i][i] = c
        else:
            Q[i][j] = c * half
            Q[j][i] = c * half
    return tuple(tuple(row) for row in Q)


# ============================================================================
# 5. Independent Certificate Structure, Verifier, Integer Scaling & Lean Export
# ============================================================================


@dataclass(frozen=True)
class SosLdlCertificate:
    """Serializable exact rational SOS-LDL^T + Positivstellensatz certificate."""

    target_poly: Poly
    monomials: Tuple[Monomial, ...]
    L: Tuple[Tuple[Fraction, ...], ...]
    D: Tuple[Fraction, ...]
    multipliers: Tuple[Fraction, ...]
    constraints: Tuple[Poly, ...]
    constraint_origins: Tuple[Tuple[str, Tuple[int, ...]], ...] = ()

    def verify(self) -> bool:
        return verify_sos_ldl_cert(
            self.target_poly,
            self.monomials,
            self.L,
            self.D,
            self.multipliers,
            self.constraints,
        )

    def to_int_scaled(self) -> Dict[str, Any]:
        """Clear all denominators to obtain a pure-integer O(k^3) re-checkable certificate.

        Computes positive integer scales `l_scale` (so `L_int = l_scale * L` is integer),
        `d_scale` (so `D_int = d_scale * D` is integer >= 0), and global `q_scale` such that:
          `q_scale * target_poly = sum_j D_scaled[j] * (L_int^T m)_j^2 + sum_k lam_int[k] * g_int[k]`
        with ALL entries exact arbitrary-precision `int`!
        """
        l_scale = 1
        for row in self.L:
            for v in row:
                l_scale = _lcm(l_scale, v.denominator)
        d_scale = 1
        for d in self.D:
            d_scale = _lcm(d_scale, d.denominator)

        # Global scale for `m^T L D L^T m` is `l_scale^2 * d_scale`
        q_scale = l_scale * l_scale * d_scale
        for lam, g in zip(self.multipliers, self.constraints):
            q_scale = _lcm(q_scale, lam.denominator)
            for _, c in g.terms:
                q_scale = _lcm(q_scale, lam.denominator * c.denominator)
        for _, c in self.target_poly.terms:
            q_scale = _lcm(q_scale, c.denominator)

        L_int = [
            [int((v * l_scale).numerator) for v in row]
            for row in self.L
        ]
        # Scale D so that `sum_j D_int[j] * (L_int^T m)_j^2 == q_scale * (m^T L D L^T m)`
        d_mult = q_scale // (l_scale * l_scale)
        D_int = [int((d * d_mult).numerator) for d in self.D]

        # Scale multipliers and constraints so `lam_int[k] * g_int[k] == q_scale * lam[k] * g[k]`
        lam_int: List[int] = []
        g_int: List[List[Tuple[Monomial, int]]] = []
        for lam, g in zip(self.multipliers, self.constraints):
            g_den = 1
            for _, c in g.terms:
                g_den = _lcm(g_den, c.denominator)
            g_scaled = [(m, int((c * g_den).numerator)) for m, c in g.terms]
            lam_scaled_frac = lam * Fraction(q_scale, g_den)
            assert lam_scaled_frac.denominator == 1
            lam_int.append(int(lam_scaled_frac.numerator))
            g_int.append(g_scaled)

        target_int = [(m, int((c * q_scale).numerator)) for m, c in self.target_poly.terms]
        return {
            "q_scale": q_scale,
            "l_scale": l_scale,
            "monomials": self.monomials,
            "L_int": L_int,
            "D_int": D_int,
            "lam_int": lam_int,
            "g_int": g_int,
            "target_int": target_int,
        }

    def to_json_dict(self) -> Dict[str, Any]:
        """Serialize certificate to strictly JSON-safe exact integer/pair structures."""
        return {
            "kind": "sos_ldl",
            "target_poly": self.target_poly.to_json_list(),
            "monomials": [
                [[v, int(e)] for v, e in m]
                for m in self.monomials
            ],
            "L": [[_frac_to_pair(v) for v in row] for row in self.L],
            "D": [_frac_to_pair(d) for d in self.D],
            "multipliers": [_frac_to_pair(lam) for lam in self.multipliers],
            "constraints": [g.to_json_list() for g in self.constraints],
            "constraint_origins": [
                [kind, [int(idx) for idx in idxs]]
                for kind, idxs in self.constraint_origins
            ],
        }

    @classmethod
    def from_json_dict(cls, data: Any) -> Optional["SosLdlCertificate"]:
        if not isinstance(data, dict) or data.get("kind") != "sos_ldl":
            return None
        target_poly = Poly.from_json_list(data.get("target_poly"))
        if target_poly is None:
            return None

        raw_monos = data.get("monomials")
        if not isinstance(raw_monos, list):
            return None
        monomials: List[Monomial] = []
        for rm in raw_monos:
            if not isinstance(rm, list):
                return None
            m_items: List[Tuple[str, int]] = []
            for pair in rm:
                if (
                    not isinstance(pair, list)
                    or len(pair) != 2
                    or not isinstance(pair[0], str)
                    or type(pair[1]) is not int
                    or pair[1] <= 0
                ):
                    return None
                m_items.append((pair[0], pair[1]))
            monomials.append(_monomial_canonical(m_items))

        raw_L = data.get("L")
        raw_D = data.get("D")
        raw_mults = data.get("multipliers")
        raw_cons = data.get("constraints")
        if not (
            isinstance(raw_L, list)
            and isinstance(raw_D, list)
            and isinstance(raw_mults, list)
            and isinstance(raw_cons, list)
        ):
            return None

        L_rows: List[Tuple[Fraction, ...]] = []
        for row in raw_L:
            if not isinstance(row, list):
                return None
            f_row: List[Fraction] = []
            for entry in row:
                fe = _pair_to_frac(entry)
                if fe is None:
                    return None
                f_row.append(fe)
            L_rows.append(tuple(f_row))

        D_vals: List[Fraction] = []
        for entry in raw_D:
            fe = _pair_to_frac(entry)
            if fe is None:
                return None
            D_vals.append(fe)

        mult_vals: List[Fraction] = []
        for entry in raw_mults:
            fe = _pair_to_frac(entry)
            if fe is None:
                return None
            mult_vals.append(fe)

        cons_vals: List[Poly] = []
        for rc in raw_cons:
            gp = Poly.from_json_list(rc)
            if gp is None:
                return None
            cons_vals.append(gp)

        origins: List[Tuple[str, Tuple[int, ...]]] = []
        raw_origins = data.get("constraint_origins", [])
        if isinstance(raw_origins, list):
            for ro in raw_origins:
                if (
                    isinstance(ro, list)
                    and len(ro) == 2
                    and isinstance(ro[0], str)
                    and isinstance(ro[1], list)
                    and all(type(x) is int for x in ro[1])
                ):
                    origins.append((ro[0], tuple(ro[1])))

        return cls(
            target_poly=target_poly,
            monomials=tuple(monomials),
            L=tuple(L_rows),
            D=tuple(D_vals),
            multipliers=tuple(mult_vals),
            constraints=tuple(cons_vals),
            constraint_origins=tuple(origins),
        )

    def to_lean4_snippet(self, theorem_name: str = "zc_sos_cert_exported") -> str:
        """Export this exact certificate to a Pure Lean 4.36.0 Core snippet."""
        scaled = self.to_int_scaled()
        vars_list = sorted(
            set(self.target_poly.vars()).union(*(g.vars() for g in self.constraints))
        )
        var_binders = " ".join(f"({v} : Int)" for v in vars_list) if vars_list else ""

        def _lean_mono(m: Monomial) -> str:
            if not m:
                return "1"
            factors: List[str] = []
            for v, exp in m:
                for _ in range(exp):
                    factors.append(v)
            return " * ".join(factors)

        def _lean_poly_int(terms: Sequence[Tuple[Monomial, int]]) -> str:
            if not terms:
                return "0"
            parts: List[str] = []
            for m, c in terms:
                if not m:
                    parts.append(f"({c} : Int)")
                else:
                    parts.append(f"({c} : Int) * ({_lean_mono(m)})")
            return " + ".join(parts)

        L_str = "[" + ", ".join(
            "[" + ", ".join(str(x) for x in row) + "]"
            for row in scaled["L_int"]
        ) + "]"
        D_str = "[" + ", ".join(str(x) for x in scaled["D_int"]) + "]"
        m_str = "[" + ", ".join(_lean_mono(m) for m in scaled["monomials"]) + "]"
        lam_str = "[" + ", ".join(str(x) for x in scaled["lam_int"]) + "]"
        g_hyps_lines = [
            f"    (hg{idx} : 0 ≤ {_lean_poly_int(gt)})"
            for idx, gt in enumerate(scaled["g_int"])
        ]
        g_list = "[" + ", ".join(_lean_poly_int(gt) for gt in scaled["g_int"]) + "]"
        target_str = _lean_poly_int(scaled["target_int"])
        q_scale = scaled["q_scale"]
        l_scale = scaled["l_scale"]

        # Build proof term for `ZcvidSosLdlCert.nonnegVec guards`
        if not scaled["g_int"]:
            guards_pf = "(fun _ hx => by cases hx)"
        else:
            guards_pf_lines = ["(by", "      intro z hz"]
            cur_h = "hz"
            for idx in range(len(scaled["g_int"])):
                guards_pf_lines.append(f"      cases {cur_h} with")
                guards_pf_lines.append(f"      | head => exact hg{idx}")
                nxt_h = f"ht{idx}"
                guards_pf_lines.append(f"      | tail _ {nxt_h} =>")
                cur_h = nxt_h
            guards_pf_lines.append(f"      cases {cur_h})")
            guards_pf = "\n".join(guards_pf_lines)

        lines = [
            f"-- Exported exact SOS-LDL^T certificate (q_scale = {q_scale}, l_scale = {l_scale})",
            f"-- Target polynomial (scaled by q_scale): {target_str}",
            f"def {theorem_name}_L : List (List Int) := {L_str}",
            f"def {theorem_name}_D : List Int := {D_str}",
            f"def {theorem_name}_lam : List Int := {lam_str}",
            f"theorem {theorem_name}_D_nonneg : ZcvidSosLdlCert.checkNonnegVec {theorem_name}_D = true := by decide",
            f"theorem {theorem_name}_lam_nonneg : ZcvidSosLdlCert.checkNonnegVec {theorem_name}_lam = true := by decide",
            f"theorem {theorem_name}_L_lower : ZcvidSosLdlCert.checkScaledUnitLowerTri {theorem_name}_L {l_scale} = true := by decide",
            f"theorem {theorem_name}_sound {var_binders}",
        ]
        lines.extend(g_hyps_lines)
        lines.extend([
            f"    : 0 ≤ ZcvidSosLdlCert.evalLdl {theorem_name}_L {theorem_name}_D {m_str} + ZcvidSosLdlCert.dot {theorem_name}_lam {g_list} := by",
            f"  refine ZcvidSosLdlCert.checked_sos_cert_sound {theorem_name}_L {theorem_name}_D {m_str} {theorem_name}_lam {g_list}",
            f"    (ZcvidSosLdlCert.evalLdl {theorem_name}_L {theorem_name}_D {m_str} + ZcvidSosLdlCert.dot {theorem_name}_lam {g_list}) 1",
            f"    (by omega) {theorem_name}_D_nonneg {theorem_name}_lam_nonneg",
            f"    {guards_pf}",
            "    (by rw [Int.one_mul])",
        ])
        return "\n".join(lines)


def verify_int_scaled_cert(scaled: Mapping[str, Any]) -> bool:
    """Independent O(k^3) pure-integer re-checker for `SosLdlCertificate.to_int_scaled()`."""
    q_scale = scaled.get("q_scale")
    l_scale = scaled.get("l_scale")
    monomials = scaled.get("monomials")
    L_int = scaled.get("L_int")
    D_int = scaled.get("D_int")
    lam_int = scaled.get("lam_int")
    g_int = scaled.get("g_int")
    target_int = scaled.get("target_int")

    if (
        type(q_scale) is not int
        or q_scale <= 0
        or type(l_scale) is not int
        or l_scale <= 0
        or not isinstance(monomials, (list, tuple))
        or not isinstance(L_int, list)
        or not isinstance(D_int, list)
        or not isinstance(lam_int, list)
        or not isinstance(g_int, list)
        or not isinstance(target_int, list)
    ):
        return False

    k = len(monomials)
    if len(L_int) != k or len(D_int) != k or len(lam_int) != len(g_int):
        return False

    # 1. Check L_int is scaled unit lower-triangular: diag == l_scale, upper == 0
    for i in range(k):
        if not isinstance(L_int[i], list) or len(L_int[i]) != k:
            return False
        for j in range(k):
            v = L_int[i][j]
            if type(v) is not int:
                return False
            if i == j and v != l_scale:
                return False
            if j > i and v != 0:
                return False

    # 2. Check D_int >= 0 and lam_int >= 0
    if any(type(d) is not int or d < 0 for d in D_int):
        return False
    if any(type(lam) is not int or lam < 0 for lam in lam_int):
        return False

    # 3. Accumulate exact integer coefficients of `sum_j D_int[j] * (L_int^T m)_j^2 + sum_r lam_int[r] * g_int[r]`
    acc: Dict[Monomial, int] = {}
    for i in range(k):
        mi = _monomial_canonical(monomials[i])
        for j in range(k):
            mj = _monomial_canonical(monomials[j])
            qij = 0
            lim = min(i, j) + 1
            for r in range(lim):
                qij += L_int[i][r] * D_int[r] * L_int[j][r]
            if qij != 0:
                mm = monomial_mul(mi, mj)
                acc[mm] = acc.get(mm, 0) + qij

    for lam, terms in zip(lam_int, g_int):
        if lam == 0:
            continue
        for m, c in terms:
            if type(c) is not int:
                return False
            cm = _monomial_canonical(m)
            acc[cm] = acc.get(cm, 0) + lam * c

    rhs_clean = {m: c for m, c in acc.items() if c != 0}
    lhs_clean: Dict[Monomial, int] = {}
    for m, c in target_int:
        if type(c) is not int:
            return False
        if c != 0:
            cm = _monomial_canonical(m)
            lhs_clean[cm] = lhs_clean.get(cm, 0) + c
    lhs_clean = {m: c for m, c in lhs_clean.items() if c != 0}
    return rhs_clean == lhs_clean


def verify_sos_ldl_cert(
    poly: Poly,
    monomials: Sequence[Monomial],
    L: Sequence[Sequence[Fraction | int]],
    D: Sequence[Fraction | int],
    multipliers: Sequence[Fraction | int],
    constraints: Sequence[Poly],
) -> bool:
    """Independently verify an exact rational SOS-LDL^T + Positivstellensatz certificate.

    Checks:
      1. `L` is n x n unit lower-triangular (`L[i][i] == 1`, `L[i][j] == 0` for `j > i`).
      2. `D[i] >= 0` for all `i`.
      3. `len(multipliers) == len(constraints)` and `multipliers[k] >= 0` for all `k`.
      4. Exact symbolic polynomial identity over Q:
         `poly(x) == m(x)^T L D L^T m(x) + sum_k multipliers[k] * constraints[k](x)`.
    """
    n = len(monomials)
    if len(L) != n or len(D) != n:
        return False
    if len(multipliers) != len(constraints):
        return False

    try:
        if not is_unit_lower_triangular(L):
            return False
        Df = [_to_frac(d) for d in D]
        if any(d < 0 for d in Df):
            return False
        lam_f = [_to_frac(lam) for lam in multipliers]
        if any(lam < 0 for lam in lam_f):
            return False
    except TypeError:
        return False

    rhs = eval_ldl_poly(L, Df, monomials)
    for lam, g in zip(lam_f, constraints):
        if lam != 0:
            rhs = rhs.add(g.scale(lam))

    return poly.sub(rhs).is_zero()


# ============================================================================
# 6. Self-Contained Exact Rational Phase-1 Bland Simplex LP Solver
#    Solves: find y >= 0 such that A y = b (ZERO floats, ZERO `/`)
# ============================================================================


def _solve_eq_nonneg_lp(
    A: Sequence[Sequence[Fraction]],
    b: Sequence[Fraction],
    *,
    max_pivots: int = 2000,
) -> Optional[Tuple[Fraction, ...]]:
    """Find an exact rational vector `y >= 0` satisfying `A y = b`, or `None` if infeasible.

    Uses Phase-1 Simplex with Bland's anti-cycling rule in exact `Fraction` arithmetic.
    """
    m = len(A)
    if m == 0:
        return ()
    n = len(A[0])
    if len(b) != m:
        return None
    if n == 0:
        return () if all(bi == 0 for bi in b) else None

    # Normalize signs so every RHS entry b_i >= 0
    rows: List[List[Fraction]] = []
    rhs: List[Fraction] = []
    for i in range(m):
        if b[i] < 0:
            rows.append([-v for v in A[i]])
            rhs.append(-b[i])
        else:
            rows.append(list(A[i]))
            rhs.append(b[i])

    # Tableau columns: [0..n-1] original y_j, [n..n+m-1] artificial a_i, [n+m] RHS
    total_cols = n + m
    tab: List[List[Fraction]] = []
    basis: List[int] = []
    for i in range(m):
        row = list(rows[i]) + [Fraction(1, 1) if k == i else Fraction(0, 1) for k in range(m)] + [rhs[i]]
        tab.append(row)
        basis.append(n + i)

    # Objective row: minimize sum(a_i) => reduced cost r_j = c_j - sum_i c_{B_i} T_{ij}
    # Initially c_j = 0 for j < n, c_{n+i} = 1, so r_j = -sum_i T_{ij} for j < n, 0 for artificials.
    obj: List[Fraction] = [Fraction(0, 1)] * (total_cols + 1)
    for j in range(n):
        obj[j] = -sum((tab[i][j] for i in range(m)), Fraction(0, 1))
    obj[total_cols] = -sum((tab[i][total_cols] for i in range(m)), Fraction(0, 1))

    def _pivot(piv_row: int, piv_col: int) -> None:
        piv_val = tab[piv_row][piv_col]
        if piv_val != 1:
            tab[piv_row] = [_frac_div(v, piv_val) for v in tab[piv_row]]
        prow = tab[piv_row]
        for r in range(m):
            if r == piv_row:
                continue
            factor = tab[r][piv_col]
            if factor != 0:
                trow = tab[r]
                for c in range(total_cols + 1):
                    if prow[c] != 0:
                        trow[c] -= factor * prow[c]
        ofac = obj[piv_col]
        if ofac != 0:
            for c in range(total_cols + 1):
                if prow[c] != 0:
                    obj[c] -= ofac * prow[c]
        basis[piv_row] = piv_col

    zero = Fraction(0, 1)
    for _ in range(max_pivots):
        # Bland's rule: first column with strictly negative reduced cost
        enter = -1
        for j in range(total_cols):
            if obj[j] < zero:
                enter = j
                break
        if enter == -1:
            break

        # Minimum ratio test, tie-break by smallest basic variable index
        leave = -1
        best_ratio: Optional[Fraction] = None
        for i in range(m):
            aij = tab[i][enter]
            if aij > zero:
                ratio = _frac_div(tab[i][total_cols], aij)
                if (
                    best_ratio is None
                    or ratio < best_ratio
                    or (ratio == best_ratio and basis[i] < basis[leave])
                ):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            return None
        _pivot(leave, enter)
    else:
        return None

    # Optimal Phase-1 objective must be 0 (stored as -sum(a_i) in obj[total_cols])
    if obj[total_cols] != zero:
        return None

    y = [Fraction(0, 1)] * n
    for i in range(m):
        bcol = basis[i]
        val = tab[i][total_cols]
        if bcol < n:
            if val < zero:
                return None
            y[bcol] = val
        elif val != zero:
            return None

    # Exact independent check of A y == b and y >= 0
    for i in range(m):
        lhs = sum((A[i][j] * y[j] for j in range(n)), Fraction(0, 1))
        if lhs != b[i]:
            return None
    if any(v < zero for v in y):
        return None
    return tuple(y)


# ============================================================================
# 7. Exact Degree-<=2 SOS-LDL^T + Positivstellensatz Certificate Synthesizer
# ============================================================================


def _filter_connected_guards(
    target_vars: Tuple[str, ...],
    linear_guards: Sequence[Poly],
    quad_guards: Sequence[Poly],
) -> Tuple[List[Tuple[int, Poly]], List[Tuple[int, Poly]]]:
    """Keep guards connected to `target_vars` via shared variables (ELINA component filter)."""
    if not target_vars:
        return (
            [(i, g) for i, g in enumerate(linear_guards) if not g.is_zero()],
            [(i, g) for i, g in enumerate(quad_guards) if not g.is_zero()],
        )
    reachable = set(target_vars)
    changed = True
    while changed:
        changed = False
        for g in linear_guards:
            gvs = set(g.vars())
            if gvs & reachable and not gvs.issubset(reachable):
                reachable.update(gvs)
                changed = True
        for g in quad_guards:
            gvs = set(g.vars())
            if gvs & reachable and not gvs.issubset(reachable):
                reachable.update(gvs)
                changed = True

    lin_kept: List[Tuple[int, Poly]] = []
    for i, g in enumerate(linear_guards):
        if g.is_zero() or g.degree() > 1:
            continue
        gvs = set(g.vars())
        if not gvs or (gvs & reachable):
            lin_kept.append((i, g))

    quad_kept: List[Tuple[int, Poly]] = []
    for i, g in enumerate(quad_guards):
        if g.is_zero() or g.degree() > 2:
            continue
        gvs = set(g.vars())
        if not gvs or (gvs & reachable):
            quad_kept.append((i, g))

    return lin_kept, quad_kept


def _build_schmudgen_guard_pool(
    target_vars: Tuple[str, ...],
    linear_guards: Sequence[Poly],
    quad_guards: Sequence[Poly],
    *,
    max_linear_for_pairs: int = 18,
) -> Tuple[List[Poly], List[Tuple[str, Tuple[int, ...]]]]:
    """Build nonnegative degree-<=2 guard cone `{L_a, G_b, L_a * L_b (a < b)}`."""
    lin_kept, quad_kept = _filter_connected_guards(target_vars, linear_guards, quad_guards)

    pool: List[Poly] = []
    origins: List[Tuple[str, Tuple[int, ...]]] = []
    seen: set[Poly] = set()

    def _add(p: Poly, origin: Tuple[str, Tuple[int, ...]]) -> None:
        if p.is_zero() or p.degree() > 2 or p in seen:
            return
        seen.add(p)
        pool.append(p)
        origins.append(origin)

    # Prefer linear guards mentioning target_vars directly first
    tset = set(target_vars)
    lin_prioritized = sorted(
        lin_kept,
        key=lambda item: (0 if (set(item[1].vars()) <= tset) else 1, item[0]),
    )
    for orig_idx, g in lin_prioritized:
        _add(g, ("linear", (orig_idx,)))

    for orig_idx, g in quad_kept:
        _add(g, ("quad", (orig_idx,)))

    pair_src = lin_prioritized[:max_linear_for_pairs]
    for a_pos in range(len(pair_src)):
        idx_a, ga = pair_src[a_pos]
        if ga.degree() == 0:
            continue
        for b_pos in range(a_pos + 1, len(pair_src)):
            idx_b, gb = pair_src[b_pos]
            if gb.degree() == 0:
                continue
            prod = ga.mul(gb)
            _add(prod, ("linear_prod", (idx_a, idx_b)))

    return pool, origins


def _try_direct_ldl(
    target_poly: Poly,
    vars_order: Sequence[str],
    *,
    multipliers: Sequence[Fraction] = (),
    constraints: Sequence[Poly] = (),
    origins: Sequence[Tuple[str, Tuple[int, ...]]] = (),
    orig_target: Optional[Poly] = None,
) -> Optional[SosLdlCertificate]:
    """Attempt direct O(k^3) exact rational LDL^T on the unique degree-2 Gram matrix."""
    kept_m: List[Fraction] = []
    kept_c: List[Poly] = []
    kept_o: List[Tuple[str, Tuple[int, ...]]] = []
    for idx, (lam, g) in enumerate(zip(multipliers, constraints)):
        if lam > 0:
            kept_m.append(lam)
            kept_c.append(g)
            if idx < len(origins):
                kept_o.append(origins[idx])

    if target_poly.is_zero():
        basis = build_deg2_monomial_basis(vars_order, include_const=True)
        n = len(basis)
        L_id = tuple(
            tuple(Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(n))
            for i in range(n)
        )
        D_zero = tuple(Fraction(0, 1) for _ in range(n))
        cert = SosLdlCertificate(
            target_poly=orig_target if orig_target is not None else target_poly,
            monomials=basis,
            L=L_id,
            D=D_zero,
            multipliers=tuple(kept_m),
            constraints=tuple(kept_c),
            constraint_origins=tuple(kept_o),
        )
        return cert if cert.verify() else None

    # Use compact homogeneous basis when polynomial has no constant or linear terms
    has_low_deg = any(monomial_degree(m) <= 1 for m, _ in target_poly.terms)
    basis = build_deg2_monomial_basis(vars_order, include_const=has_low_deg)
    Q = poly_to_unique_gram(target_poly, basis)
    if Q is None:
        return None
    ldl = ldl_decompose(Q)
    if ldl is None:
        return None

    cert = SosLdlCertificate(
        target_poly=orig_target if orig_target is not None else target_poly,
        monomials=basis,
        L=ldl.L,
        D=ldl.D,
        multipliers=tuple(kept_m),
        constraints=tuple(kept_c),
        constraint_origins=tuple(kept_o),
    )
    return cert if cert.verify() else None


def _try_conic_match_lp(
    target_poly: Poly,
    pool: Sequence[Poly],
    origins: Sequence[Tuple[str, Tuple[int, ...]]],
    vars_order: Sequence[str],
) -> Optional[SosLdlCertificate]:
    """Stage 2: Solve exact rational LP `sum_k lam_k * g_k(x) == target_poly(x)`, `lam_k >= 0`."""
    if not pool:
        return None
    all_monos_set = set(m for m, _ in target_poly.terms)
    for g in pool:
        for m, _ in g.terms:
            all_monos_set.add(m)
    all_monos = sorted(all_monos_set, key=lambda m: (monomial_degree(m), m))

    A: List[List[Fraction]] = []
    b: List[Fraction] = []
    for m in all_monos:
        A.append([g.coeff(m) for g in pool])
        b.append(target_poly.coeff(m))

    sol = _solve_eq_nonneg_lp(A, b)
    if sol is None:
        return None

    return _try_direct_ldl(
        Poly.zero(),
        vars_order,
        multipliers=sol,
        constraints=pool,
        origins=origins,
        orig_target=target_poly,
    )


def _try_psd_quad_plus_linear_lp(
    target_poly: Poly,
    pool: Sequence[Poly],
    origins: Sequence[Tuple[str, Tuple[int, ...]]],
    vars_order: Sequence[str],
) -> Optional[SosLdlCertificate]:
    """Stage 3A: If homogeneous degree-2 part `P_2` is PSD, match `P_1 + (c_0 - s_0)` via linear guards."""
    lin_indices = [idx for idx, g in enumerate(pool) if g.degree() <= 1]
    if not lin_indices:
        return None

    p2_terms = {m: c for m, c in target_poly.terms if monomial_degree(m) == 2}
    p2 = Poly.from_dict(p2_terms)
    if not p2.is_zero():
        hom_basis = build_deg2_monomial_basis(vars_order, include_const=False)
        Q2 = poly_to_unique_gram(p2, hom_basis)
        if Q2 is None or ldl_decompose(Q2) is None:
            return None

    # Solve: sum_{a} lam_a * L_a(x) + s_0 * 1 == P_1(x) + c_0, with lam_a >= 0, s_0 >= 0
    lin_monos_set = {CONST_MONOMIAL}
    for m, _ in target_poly.terms:
        if monomial_degree(m) <= 1:
            lin_monos_set.add(m)
    for idx in lin_indices:
        for m, _ in pool[idx].terms:
            lin_monos_set.add(m)
    lin_monos = sorted(lin_monos_set, key=lambda m: (monomial_degree(m), m))

    A: List[List[Fraction]] = []
    b: List[Fraction] = []
    for m in lin_monos:
        row = [pool[idx].coeff(m) for idx in lin_indices]
        row.append(Fraction(1, 1) if m == CONST_MONOMIAL else Fraction(0, 1))
        A.append(row)
        b.append(target_poly.coeff(m))

    sol = _solve_eq_nonneg_lp(A, b)
    if sol is None:
        return None

    rem = target_poly
    used_m: List[Fraction] = []
    used_c: List[Poly] = []
    used_o: List[Tuple[str, Tuple[int, ...]]] = []
    for pos, idx in enumerate(lin_indices):
        lam = sol[pos]
        if lam > 0:
            rem = rem.sub(pool[idx].scale(lam))
            used_m.append(lam)
            used_c.append(pool[idx])
            used_o.append(origins[idx])

    return _try_direct_ldl(
        rem,
        vars_order,
        multipliers=used_m,
        constraints=used_c,
        origins=used_o,
        orig_target=target_poly,
    )


def _try_single_guard_s_procedure(
    target_poly: Poly,
    pool: Sequence[Poly],
    origins: Sequence[Tuple[str, Tuple[int, ...]]],
    vars_order: Sequence[str],
) -> Optional[SosLdlCertificate]:
    """Stage 3B: Exact rational 1-guard S-procedure `P(x) - lam * g_k(x)` PSD."""
    if not pool:
        return None
    basis = build_deg2_monomial_basis(vars_order, include_const=True)
    Qp = poly_to_unique_gram(target_poly, basis)
    if Qp is None:
        return None
    k = len(basis)

    for idx, g in enumerate(pool):
        if g.degree() != 2:
            continue
        Qg = poly_to_unique_gram(g, basis)
        if Qg is None:
            continue
        # Gather exact candidate rational multipliers from diagonal/off-diagonal ratios
        cands: List[Fraction] = [Fraction(1, 1), Fraction(2, 1), Fraction(1, 2)]
        ratios: List[Fraction] = []
        for i in range(k):
            for j in range(i, k):
                if Qg[i][j] != 0:
                    r = _frac_div(Qp[i][j], Qg[i][j])
                    if r > 0:
                        ratios.append(r)
        ratios = sorted(set(ratios))
        cands.extend(ratios)
        half = Fraction(1, 2)
        for r1, r2 in zip(ratios, ratios[1:]):
            cands.append((r1 + r2) * half)

        seen_lams: set[Fraction] = set()
        for lam in cands:
            if lam <= 0 or lam in seen_lams:
                continue
            seen_lams.add(lam)
            rem = target_poly.sub(g.scale(lam))
            cert = _try_direct_ldl(
                rem,
                vars_order,
                multipliers=(lam,),
                constraints=(g,),
                origins=(origins[idx],),
                orig_target=target_poly,
            )
            if cert is not None:
                return cert
    return None


def _try_dsos_lp(
    target_poly: Poly,
    pool: Sequence[Poly],
    origins: Sequence[Tuple[str, Tuple[int, ...]]],
    vars_order: Sequence[str],
    *,
    scale_weights: Optional[Sequence[Fraction]] = None,
) -> Optional[SosLdlCertificate]:
    """Stage 4: Exact Rational (Scaled) Diagonally-Dominant SOS + Schmüdgen LP -> LDL^T.

    Finds `lam >= 0` such that `M = Q(target_poly - sum_r lam_r * g_r)` satisfies
    `M_ii >= sum_{j != i} (s_i / s_j) * |M_ij|` for all `i`, which guarantees `M >= 0` (PSD)
    so `ldl_decompose(M)` succeeds with an exact rational LDL^T certificate.
    """
    basis = build_deg2_monomial_basis(vars_order, include_const=True)
    k = len(basis)
    Qp = poly_to_unique_gram(target_poly, basis)
    if Qp is None:
        return None

    Qgs: List[Tuple[Tuple[Fraction, ...], ...]] = []
    valid_indices: List[int] = []
    for idx, g in enumerate(pool):
        Qg = poly_to_unique_gram(g, basis)
        if Qg is not None:
            Qgs.append(Qg)
            valid_indices.append(idx)

    m_guards = len(Qgs)
    if m_guards == 0:
        return None

    weights = (
        tuple(scale_weights)
        if scale_weights is not None and len(scale_weights) == k
        else tuple(Fraction(1, 1) for _ in range(k))
    )

    # Pairs (i, j) with 0 <= i < j < k
    pairs: List[Tuple[int, int]] = [(i, j) for i in range(k) for j in range(i + 1, k)]
    n_pairs = len(pairs)
    pair_idx: Dict[Tuple[int, int], int] = {p: idx for idx, p in enumerate(pairs)}

    # Variable layout:
    #   [0 .. m_guards-1]                  : lam_r >= 0
    #   [m_guards .. m_guards+n_pairs-1]   : t_plus_p >= 0
    #   [m_guards+n_pairs .. +2*n_pairs-1] : t_minus_p >= 0
    #   [m_guards+2*n_pairs .. +k-1]       : diag_slack_i >= 0
    off_tp = m_guards
    off_tm = m_guards + n_pairs
    off_sl = m_guards + 2 * n_pairs
    n_vars = off_sl + k

    A: List[List[Fraction]] = []
    b: List[Fraction] = []

    # Off-diagonal equations: sum_r lam_r * Qg_r[i][j] + t+_p - t-_p = Qp[i][j]
    for p_id, (i, j) in enumerate(pairs):
        row = [Fraction(0, 1)] * n_vars
        for r in range(m_guards):
            row[r] = Qgs[r][i][j]
        row[off_tp + p_id] = Fraction(1, 1)
        row[off_tm + p_id] = Fraction(-1, 1)
        A.append(row)
        b.append(Qp[i][j])

    # Diagonal dominance equations:
    #   sum_r lam_r * Qg_r[i][i] + sum_{j != i} (s_i / s_j) * (t+ + t-) + slack_i = Qp[i][i]
    for i in range(k):
        row = [Fraction(0, 1)] * n_vars
        for r in range(m_guards):
            row[r] = Qgs[r][i][i]
        for j in range(k):
            if i == j:
                continue
            p_id = pair_idx[(i, j) if i < j else (j, i)]
            ratio = _frac_div(weights[i], weights[j])
            row[off_tp + p_id] += ratio
            row[off_tm + p_id] += ratio
        row[off_sl + i] = Fraction(1, 1)
        A.append(row)
        b.append(Qp[i][i])

    sol = _solve_eq_nonneg_lp(A, b)
    if sol is None:
        return None

    rem = target_poly
    used_m: List[Fraction] = []
    used_c: List[Poly] = []
    used_o: List[Tuple[str, Tuple[int, ...]]] = []
    for r in range(m_guards):
        lam = sol[r]
        if lam > 0:
            orig_i = valid_indices[r]
            rem = rem.sub(pool[orig_i].scale(lam))
            used_m.append(lam)
            used_c.append(pool[orig_i])
            used_o.append(origins[orig_i])

    return _try_direct_ldl(
        rem,
        vars_order,
        multipliers=used_m,
        constraints=used_c,
        origins=used_o,
        orig_target=target_poly,
    )


def _compute_diag_scale_weights(target_poly: Poly, vars_order: Sequence[str]) -> Optional[Tuple[Fraction, ...]]:
    """Compute exact integer-sqrt diagonal congruence weights `s_i` when non-trivial."""
    basis = build_deg2_monomial_basis(vars_order, include_const=True)
    Qp = poly_to_unique_gram(target_poly, basis)
    if Qp is None:
        return None
    weights: List[Fraction] = []
    non_unit = False
    for i in range(len(basis)):
        d = Qp[i][i]
        if d > 0:
            rn = max(1, isqrt(d.numerator))
            rd = max(1, isqrt(d.denominator))
            w = Fraction(rn, rd)
            if w != 1:
                non_unit = True
            weights.append(w)
        else:
            weights.append(Fraction(1, 1))
    return tuple(weights) if non_unit else None


def prove_quadratic_nonneg(
    target_poly: Poly,
    linear_guards: Sequence[Poly] = (),
    quad_guards: Sequence[Poly] = (),
) -> Optional[SosLdlCertificate]:
    """Synthesize and independently verify an exact SOS-LDL^T certificate for `target_poly >= 0`.

    Given degree-<=2 `target_poly`, linear guards `L_a(x) >= 0`, and quadratic guards `G_b(x) >= 0`,
    attempts 4 exact zero-float synthesis stages:
      1. Direct O(k^3) exact rational LDL^T on unique Gram matrix `Q(target_poly)`.
      2. Exact Schmüdgen conic matching LP (`sum lam_k g_k = target_poly`, `lam_k >= 0`).
      3. PSD quadratic part + linear-guard LP, plus 1-guard exact rational S-procedure.
      4. General Diagonally-Dominant SOS (DSOS & scaled-DSOS) + Schmüdgen LP -> exact LDL^T.

    Every returned `SosLdlCertificate` passes `verify_sos_ldl_cert(...)` before returning;
    returns `None` (strictly fail-closed) if no exact certificate exists.
    """
    if target_poly.degree() > 2:
        return None

    t_vars = target_poly.vars()

    # Stage 1: Direct unconstrained exact rational LDL^T
    cert = _try_direct_ldl(target_poly, t_vars)
    if cert is not None:
        return cert

    if not linear_guards and not quad_guards:
        return None

    # Build Schmüdgen degree-<=2 guard pool (component-filtered)
    pool, origins = _build_schmudgen_guard_pool(t_vars, linear_guards, quad_guards)
    if not pool:
        return None

    all_vars = tuple(sorted(set(t_vars).union(*(g.vars() for g in pool))))

    # Stage 2: Pure conic / Schmüdgen polynomial match LP (R(x) == 0)
    cert = _try_conic_match_lp(target_poly, pool, origins, all_vars)
    if cert is not None:
        return cert

    # Stage 3A: PSD homogeneous degree-2 part + linear-guard LP
    cert = _try_psd_quad_plus_linear_lp(target_poly, pool, origins, all_vars)
    if cert is not None:
        return cert

    # Stage 3B: Exact rational 1-guard quadratic S-procedure
    cert = _try_single_guard_s_procedure(target_poly, pool, origins, all_vars)
    if cert is not None:
        return cert

    # Stage 4A: General unit-scaled DSOS + Schmüdgen LP -> exact LDL^T
    cert = _try_dsos_lp(target_poly, pool, origins, all_vars)
    if cert is not None:
        return cert

    # Stage 4B: Diagonal-congruence scaled DSOS + Schmüdgen LP -> exact LDL^T
    sw = _compute_diag_scale_weights(target_poly, all_vars)
    if sw is not None:
        cert = _try_dsos_lp(target_poly, pool, origins, all_vars, scale_weights=sw)
        if cert is not None:
            return cert

    return None


@dataclass(frozen=True)
class SosLdlCertResult:
    """High-level certification outcome for an SOS-LDL^T non-negativity query."""

    certified: bool
    certificate: Optional[SosLdlCertificate]
    reason: str


def certify_sos_quadratic_nonneg(
    target_poly: Poly,
    linear_guards: Sequence[Poly] = (),
    quad_guards: Sequence[Poly] = (),
) -> SosLdlCertResult:
    """Synthesize and independently verify an exact SOS-LDL^T certificate for `target_poly >= 0`."""
    if target_poly.degree() > 2:
        return SosLdlCertResult(certified=False, certificate=None, reason="DEGREE_EXCEEDS_2")
    cert = prove_quadratic_nonneg(target_poly, linear_guards=linear_guards, quad_guards=quad_guards)
    if cert is None:
        return SosLdlCertResult(certified=False, certificate=None, reason="NO_EXACT_SOS_CERT")
    if not cert.verify():
        return SosLdlCertResult(certified=False, certificate=None, reason="VERIFICATION_FAILED")
    if not verify_int_scaled_cert(cert.to_int_scaled()):
        return SosLdlCertResult(certified=False, certificate=None, reason="INT_SCALED_VERIFICATION_FAILED")
    return SosLdlCertResult(certified=True, certificate=cert, reason="CERTIFIED")


def certify_2d_index_sos(
    i_var: str = "i",
    j_var: str = "j",
    rows_var: str = "rows",
    cols_var: str = "cols",
) -> SosLdlCertResult:
    """Certify `0 <= i < rows ∧ 0 <= j < cols => i * cols + j < rows * cols` over Z."""
    i_p = Poly.var(i_var)
    j_p = Poly.var(j_var)
    r_p = Poly.var(rows_var)
    c_p = Poly.var(cols_var)
    one = Poly.const(1)
    target = r_p.mul(c_p).sub(i_p.mul(c_p)).sub(j_p).sub(one)
    guards = (i_p, r_p.sub(i_p).sub(one), j_p, c_p.sub(j_p).sub(one))
    return certify_sos_quadratic_nonneg(target, linear_guards=guards)


__all__ = [
    "CONST_MONOMIAL",
    "LdlResult",
    "Monomial",
    "Poly",
    "SosLdlCertResult",
    "SosLdlCertificate",
    "build_deg2_monomial_basis",
    "certify_2d_index_sos",
    "certify_sos_psd_matrix",
    "certify_sos_quadratic_nonneg",
    "eval_ldl_poly",
    "format_monomial",
    "is_unit_lower_triangular",
    "ldl_decompose",
    "ldl_to_weighted_squares",
    "monomial_degree",
    "monomial_mul",
    "poly_to_unique_gram",
    "prove_quadratic_nonneg",
    "reconstruct_ldl_matrix",
    "verify_int_scaled_cert",
    "verify_sos_ldl_cert",
]
