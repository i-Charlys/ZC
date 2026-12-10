"""Exact Rational Hybrid LDL^T + Farkas/CG Dual Certificate Engine for ZC.

Pure stdlib Python 3 — STRICT ZERO-FLOAT & ZERO-`/` POLICY:
  - ZERO floating-point literals
  - ZERO `float()` calls
  - ZERO `/` (true-division) operators anywhere in this module
  - Exact arbitrary-precision `int`, `//`, and `fractions.Fraction` ONLY.

Implements the Bridge B (`cvxlean <-> leanprover_sos LDL^T <-> leanprover_lp Farkas`)
hybrid dual architecture backed formally by `lean4/ZcvidHybridLdlFarkasCert.lean`:
  1. Derives exact Farkas + Chvátal-Gomory (CG) integer cuts `a^T x <= floor(p^T b / q)`
     from linear premises `A x <= b` (`cg_cut_sound`), converting them into sound `Poly` guards.
  2. Combines `K >= 1` exact rational `LDL^T` SOS + Farkas/Schmüdgen conic blocks
     (`sos_block_nonneg`) with exact integer-ceiling tightening over `Z`:
       `D * target_poly(x) + (D - 1) = sum_{b=1..K} block_b(x) >= 0  ==>  target_poly(x) >= 0`
     whenever `D >= 1` and `target_poly` has strictly integer coefficients
     (`int_ceiling_hybrid_sound`, `hybrid_ldl_farkas_cert_sound`).
  3. Strictly beats BOTH pure linear Farkas (handles non-linear quadratic terms) AND
     pure real SOS-`LDL^T` (closes integer Chvátal-Gomory and discrete quadratic gaps).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import importlib.util
from math import gcd
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

from zclang.sos_cert import (
    Poly,
    SosLdlCertificate,
    prove_quadratic_nonneg,
    verify_int_scaled_cert,
)


# ============================================================================
# 1. Lazy Loader for Exact Rational Farkas LP Engine
# ============================================================================

_FARKAS_MOD: Any = None


def _get_farkas_mod() -> Any:
    global _FARKAS_MOD
    if _FARKAS_MOD is None:
        root = Path(__file__).resolve().parent.parent
        mod_path = root.joinpath("python", "verify_farkas_cert.py")
        spec = importlib.util.spec_from_file_location("_zc_hybrid_farkas_cert", str(mod_path))
        if spec is None or spec.loader is None:
            raise RuntimeError(f"cannot load Farkas verifier module at {mod_path}")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        _FARKAS_MOD = mod
    return _FARKAS_MOD


def _is_int(v: Any) -> bool:
    return type(v) is int


def _is_int_vec(v: Any, length: int) -> bool:
    return isinstance(v, list) and len(v) == length and all(_is_int(x) for x in v)


def _row_gcd(row: Sequence[int]) -> int:
    g = 0
    for v in row:
        if v != 0:
            g = gcd(g, abs(v))
    return g


def poly_has_int_coeffs(poly: Poly) -> bool:
    """Return True iff every coefficient of `poly` is an exact integer (`denominator == 1`)."""
    return all(c.denominator == 1 for _, c in poly.terms)


def linear_row_to_guard_poly(var_order: Sequence[str], row: Sequence[int], rhs: int) -> Poly:
    """Convert `row . x <= rhs` into exact non-negative guard `rhs - row . x >= 0`."""
    mapping: Dict[Tuple[Tuple[str, int], ...], Fraction] = {}
    if rhs != 0:
        mapping[()] = Fraction(rhs, 1)
    for var, coeff in zip(var_order, row):
        if coeff != 0:
            mapping[((var, 1),)] = Fraction(-coeff, 1)
    return Poly.from_dict(mapping)


# ============================================================================
# 2. Exact Farkas + Chvátal-Gomory Integer Cut Derivation & Verification
# ============================================================================


def verify_cg_cut(
    cur_A: Sequence[Sequence[int]],
    cur_b: Sequence[int],
    cut: Dict[str, Any],
) -> bool:
    """Independently verify one Chvátal-Gomory cut against `(cur_A, cur_b)` (`cg_cut_sound`)."""
    if not isinstance(cut, dict) or cut.get("kind") != "cg_cut":
        return False
    m = len(cur_A)
    d = len(cur_A[0]) if m > 0 else 0
    a = cut.get("a")
    rhs = cut.get("rhs")
    p = cut.get("p")
    q = cut.get("q")
    if not (_is_int_vec(a, d) and _is_int(rhs) and _is_int_vec(p, m) and _is_int(q) and q > 0):
        return False
    if any(pi < 0 for pi in p):
        return False
    for j in range(d):
        lhs = sum(p[i] * cur_A[i][j] for i in range(m))
        if lhs != q * a[j]:
            return False
    pb = sum(p[i] * cur_b[i] for i in range(m))
    return rhs == (pb // q)


def derive_farkas_cg_cuts(
    var_order: Sequence[str],
    A: Sequence[Sequence[int]],
    b: Sequence[int],
    *,
    max_rounds: int = 2,
    max_lp_vars: int = 8,
) -> List[Dict[str, Any]]:
    """Derive independently verified Chvátal-Gomory integer cuts from `A x <= b`.

    Stage A: Single-row GCD tightening (`g = gcd(row) > 1`, `b_i % g != 0`).
    Stage B: Coordinate-wise Farkas LP bound tightening (`q * (+/- x_k) <= p^T b`).
    """
    d = len(var_order)
    if d == 0 or not A or len(A) != len(b):
        return []

    cur_A: List[List[int]] = [list(r) for r in A]
    cur_b: List[int] = [int(v) for v in b]
    existing: Set[Tuple[Tuple[int, ...], int]] = {
        (tuple(r), bi) for r, bi in zip(cur_A, cur_b)
    }
    cuts: List[Dict[str, Any]] = []

    farkas = _get_farkas_mod()

    for _round in range(max_rounds):
        added = False

        # (A) Single-row exact GCD integer cuts
        m_cur = len(cur_A)
        for r_idx in range(m_cur):
            row = cur_A[r_idx]
            bi = cur_b[r_idx]
            g = _row_gcd(row)
            if g > 1 and (bi % g) != 0:
                new_row = [v // g for v in row]
                new_b = bi // g
                key = (tuple(new_row), new_b)
                if key not in existing:
                    p_vec = [0] * len(cur_A)
                    p_vec[r_idx] = 1
                    cut = {
                        "kind": "cg_cut",
                        "a": new_row,
                        "rhs": new_b,
                        "p": p_vec,
                        "q": g,
                    }
                    if verify_cg_cut(cur_A, cur_b, cut):
                        cuts.append(cut)
                        cur_A.append(new_row)
                        cur_b.append(new_b)
                        existing.add(key)
                        added = True

        # (B) Farkas-LP coordinate bound CG cuts (bounded dimension for speed)
        if d <= max_lp_vars and len(cur_A) <= 64:
            for k in range(d):
                for sign in (1, -1):
                    m_now = len(cur_A)
                    c_vec = [0] * d
                    c_vec[k] = sign
                    M_lp = [[cur_A[i][j] for i in range(m_now)] for j in range(d)]
                    st_lp, pl_lp = farkas._solve_standard_lp(M_lp, c_vec, cur_b)
                    if st_lp == "optimal":
                        y_frac, _, _ = pl_lp
                        p_int, q_int = farkas._clear_denominators(y_frac)
                        pb = sum(p_int[i] * cur_b[i] for i in range(m_now))
                        if q_int > 1 and (pb % q_int) != 0:
                            new_b = pb // q_int
                            key = (tuple(c_vec), new_b)
                            if key not in existing:
                                cut = {
                                    "kind": "cg_cut",
                                    "a": list(c_vec),
                                    "rhs": new_b,
                                    "p": list(p_int),
                                    "q": int(q_int),
                                }
                                if verify_cg_cut(cur_A, cur_b, cut):
                                    cuts.append(cut)
                                    cur_A.append(list(c_vec))
                                    cur_b.append(new_b)
                                    existing.add(key)
                                    added = True

        if not added:
            break

    return cuts


# ============================================================================
# 3. Hybrid LDL^T + Farkas/CG Dual Certificate & Independent Verifier
# ============================================================================


def _build_allowed_guard_set(
    base_linear_guards: Sequence[Poly],
    cg_guards: Sequence[Poly],
    quad_guards: Sequence[Poly],
) -> Set[Poly]:
    """Build exact set of sound guard polynomials derivable from premises + verified CG cuts."""
    all_lin: List[Poly] = list(base_linear_guards) + list(cg_guards)
    allowed: Set[Poly] = set()
    for g in all_lin:
        allowed.add(g)
    for g in quad_guards:
        allowed.add(g)
    # Pairwise Schmüdgen products of linear/CG guards (degree <= 2)
    n_lin = len(all_lin)
    for i in range(n_lin):
        gi = all_lin[i]
        if gi.degree() > 1:
            continue
        for j in range(i, n_lin):
            gj = all_lin[j]
            if gj.degree() > 1:
                continue
            allowed.add(gi.mul(gj))
    return allowed


@dataclass(frozen=True)
class HybridLdlFarkasCert:
    """Serializable exact Hybrid `LDL^T` + Farkas/CG dual certificate.

    Certifies `target_poly(x) >= 0` for all `x in Z^d` satisfying `A x <= b` and `quad_guards >= 0`:
      1. Every cut in `cg_cuts` is verified sequentially from `(vars, A, b)` (`cg_cut_sound`).
      2. Every block in `sos_blocks` passes `verify()` and `verify_int_scaled_cert(...)`, and
         every active constraint polynomial in `block.constraints` belongs to the verified guard
         universe (original linear guards, verified CG cuts, their degree-<=2 products, or `quad_guards`).
      3. `sum(block.target_poly) == ceiling_denom * target_poly + (ceiling_denom - 1)`.
      4. If `ceiling_denom > 1`, `target_poly` MUST have strictly integer coefficients so
         `target_poly(x) in Z` (`int_ceiling_hybrid_sound`).
    """

    target_poly: Poly
    ceiling_denom: int
    vars_order: Tuple[str, ...]
    A: Tuple[Tuple[int, ...], ...]
    b: Tuple[int, ...]
    cg_cuts: Tuple[Dict[str, Any], ...]
    quad_guards: Tuple[Poly, ...]
    sos_blocks: Tuple[SosLdlCertificate, ...]
    strategy: str = "hybrid_ldl_farkas"

    def verify(self) -> bool:
        return verify_hybrid_ldl_farkas_cert(self)

    def to_json_dict(self) -> Dict[str, Any]:
        return {
            "kind": "hybrid_ldl_farkas",
            "strategy": self.strategy,
            "target_poly": self.target_poly.to_json_list(),
            "ceiling_denom": int(self.ceiling_denom),
            "vars": list(self.vars_order),
            "A": [list(row) for row in self.A],
            "b": list(self.b),
            "cg_cuts": [dict(c) for c in self.cg_cuts],
            "quad_guards": [g.to_json_list() for g in self.quad_guards],
            "sos_blocks": [blk.to_json_dict() for blk in self.sos_blocks],
        }

    @classmethod
    def from_json_dict(cls, data: Any) -> Optional["HybridLdlFarkasCert"]:
        if not isinstance(data, dict) or data.get("kind") != "hybrid_ldl_farkas":
            return None
        target_poly = Poly.from_json_list(data.get("target_poly"))
        if target_poly is None:
            return None
        ceiling_denom = data.get("ceiling_denom")
        if not _is_int(ceiling_denom) or ceiling_denom < 1:
            return None
        raw_vars = data.get("vars")
        raw_A = data.get("A")
        raw_b = data.get("b")
        raw_cuts = data.get("cg_cuts")
        raw_quads = data.get("quad_guards")
        raw_blocks = data.get("sos_blocks")
        strategy = data.get("strategy", "hybrid_ldl_farkas")
        if not (
            isinstance(raw_vars, list)
            and all(isinstance(v, str) for v in raw_vars)
            and isinstance(raw_A, list)
            and isinstance(raw_b, list)
            and len(raw_A) == len(raw_b)
            and isinstance(raw_cuts, list)
            and isinstance(raw_quads, list)
            and isinstance(raw_blocks, list)
            and len(raw_blocks) >= 1
            and isinstance(strategy, str)
        ):
            return None
        d = len(raw_vars)
        if not _is_int_vec(raw_b, len(raw_A)):
            return None
        A_rows: List[Tuple[int, ...]] = []
        for row in raw_A:
            if not _is_int_vec(row, d):
                return None
            A_rows.append(tuple(row))
        quads: List[Poly] = []
        for rq in raw_quads:
            qp = Poly.from_json_list(rq)
            if qp is None:
                return None
            quads.append(qp)
        blocks: List[SosLdlCertificate] = []
        for rb in raw_blocks:
            blk = SosLdlCertificate.from_json_dict(rb)
            if blk is None:
                return None
            blocks.append(blk)
        cuts: List[Dict[str, Any]] = []
        for rc in raw_cuts:
            if not isinstance(rc, dict):
                return None
            cuts.append(dict(rc))
        return cls(
            target_poly=target_poly,
            ceiling_denom=int(ceiling_denom),
            vars_order=tuple(raw_vars),
            A=tuple(A_rows),
            b=tuple(raw_b),
            cg_cuts=tuple(cuts),
            quad_guards=tuple(quads),
            sos_blocks=tuple(blocks),
            strategy=strategy,
        )


def verify_hybrid_ldl_farkas_cert(cert: HybridLdlFarkasCert) -> bool:
    """Strictly fail-closed O(k^3) exact verifier for `HybridLdlFarkasCert`."""
    if not _is_int(cert.ceiling_denom) or cert.ceiling_denom < 1:
        return False
    if not cert.sos_blocks:
        return False
    if len(cert.A) != len(cert.b):
        return False
    d = len(cert.vars_order)
    for row in cert.A:
        if len(row) != d or any(not _is_int(x) for x in row):
            return False
    if any(not _is_int(bi) for bi in cert.b):
        return False

    # Soundness guard: integer-ceiling tightening `D > 1` is ONLY valid when `target_poly in Z[x]`!
    if cert.ceiling_denom > 1 and not poly_has_int_coeffs(cert.target_poly):
        return False

    # 1. Verify every Farkas + Chvátal-Gomory integer cut sequentially
    cur_A: List[List[int]] = [list(row) for row in cert.A]
    cur_b: List[int] = [int(bi) for bi in cert.b]
    base_lin_guards: List[Poly] = [
        linear_row_to_guard_poly(cert.vars_order, row, bi)
        for row, bi in zip(cur_A, cur_b)
    ]
    cg_guards: List[Poly] = []
    for cut in cert.cg_cuts:
        if not verify_cg_cut(cur_A, cur_b, cut):
            return False
        a_cut = list(cut["a"])
        rhs_cut = int(cut["rhs"])
        cur_A.append(a_cut)
        cur_b.append(rhs_cut)
        cg_guards.append(linear_row_to_guard_poly(cert.vars_order, a_cut, rhs_cut))

    # 2. Build exact verified guard universe (anti-tampering: no forged guard injection!)
    allowed_guards = _build_allowed_guard_set(base_lin_guards, cg_guards, cert.quad_guards)

    # 3. Verify every `SosLdlCertificate` block (rational + integer-scaled + guard membership)
    block_sum = Poly.zero()
    for blk in cert.sos_blocks:
        if not blk.verify():
            return False
        if not verify_int_scaled_cert(blk.to_int_scaled()):
            return False
        for lam, g_poly in zip(blk.multipliers, blk.constraints):
            if lam < 0:
                return False
            if lam > 0 and g_poly not in allowed_guards:
                return False
        block_sum = block_sum.add(blk.target_poly)

    # 4. Verify exact algebraic sum identity: sum(blocks) == D * target + (D - 1)
    expected = cert.target_poly.scale(cert.ceiling_denom).add(Poly.const(cert.ceiling_denom - 1))
    return block_sum == expected


# ============================================================================
# 4. Hybrid Synthesis Entrypoints
# ============================================================================


def prove_hybrid_ldl_farkas(
    target_poly: Poly,
    *,
    vars_order: Sequence[str] = (),
    A: Sequence[Sequence[int]] = (),
    b: Sequence[int] = (),
    quad_guards: Sequence[Poly] = (),
    allow_int_ceiling: bool = True,
    ceiling_denoms: Sequence[int] = (2, 4, 8, 12),
) -> Optional[HybridLdlFarkasCert]:
    """Synthesize and independently verify an exact `HybridLdlFarkasCert` for `target_poly >= 0`.

    Stages:
      1. Derive verified Farkas/CG integer cuts from `A x <= b` (`derive_farkas_cg_cuts`).
      2. If CG cuts were derived, synthesize `LDL^T` + Farkas/CG cert at `D = 1`.
      3. If `allow_int_ceiling` and `target_poly in Z[x]`, synthesize exact integer-ceiling
         `D * target_poly + (D - 1) >= 0` certificate for `D in ceiling_denoms`.
    """
    if target_poly.degree() > 2:
        return None

    v_ord = tuple(vars_order)
    A_tup = tuple(tuple(int(x) for x in row) for row in A)
    b_tup = tuple(int(bi) for bi in b)
    q_tup = tuple(quad_guards)

    base_lin_guards: List[Poly] = [
        linear_row_to_guard_poly(v_ord, row, bi)
        for row, bi in zip(A_tup, b_tup)
    ]
    cg_cuts = derive_farkas_cg_cuts(v_ord, A_tup, b_tup)
    cg_guards: List[Poly] = [
        linear_row_to_guard_poly(v_ord, c["a"], int(c["rhs"]))
        for c in cg_cuts
    ]
    all_lin_guards: List[Poly] = base_lin_guards + cg_guards

    # Stage 1: Exact Farkas/CG cuts + LDL^T SOS at D = 1
    if cg_cuts:
        blk = prove_quadratic_nonneg(
            target_poly,
            linear_guards=all_lin_guards,
            quad_guards=q_tup,
        )
        if blk is not None:
            cert = HybridLdlFarkasCert(
                target_poly=target_poly,
                ceiling_denom=1,
                vars_order=v_ord,
                A=A_tup,
                b=b_tup,
                cg_cuts=tuple(cg_cuts),
                quad_guards=q_tup,
                sos_blocks=(blk,),
                strategy="hybrid_cg_cut_ldl",
            )
            if cert.verify():
                return cert

    # Stage 2: Exact Integer-Ceiling Tightening + Farkas/CG + LDL^T (strictly `target_poly in Z[x]`)
    if allow_int_ceiling and poly_has_int_coeffs(target_poly):
        for denom in ceiling_denoms:
            if denom < 2:
                continue
            shifted = target_poly.scale(denom).add(Poly.const(denom - 1))
            blk = prove_quadratic_nonneg(
                shifted,
                linear_guards=all_lin_guards,
                quad_guards=q_tup,
            )
            if blk is not None:
                cert = HybridLdlFarkasCert(
                    target_poly=target_poly,
                    ceiling_denom=int(denom),
                    vars_order=v_ord,
                    A=A_tup,
                    b=b_tup,
                    cg_cuts=tuple(cg_cuts),
                    quad_guards=q_tup,
                    sos_blocks=(blk,),
                    strategy="hybrid_int_ceiling_ldl_farkas",
                )
                if cert.verify():
                    return cert

    return None


def certify_additive_hybrid_blocks(
    target_poly: Poly,
    block_targets: Sequence[Poly],
    *,
    ceiling_denom: int = 1,
    vars_order: Sequence[str] = (),
    A: Sequence[Sequence[int]] = (),
    b: Sequence[int] = (),
    quad_guards: Sequence[Poly] = (),
) -> Optional[HybridLdlFarkasCert]:
    """Certify a multi-block additive hybrid decomposition `D * target + (D - 1) = sum(block_targets)`.

    Each block in `block_targets` is independently certified via exact rational `LDL^T` or
    Farkas/Schmüdgen conic duals (mirroring Bridge B `K_5 + K_5 + Q_3 + Q_3` where `K_5`
    uses `LDL^T` PSD blocks and `Q_3` uses Farkas negative-cycle linear guards).
    """
    if ceiling_denom < 1 or not block_targets:
        return None
    if ceiling_denom > 1 and not poly_has_int_coeffs(target_poly):
        return None

    v_ord = tuple(vars_order)
    A_tup = tuple(tuple(int(x) for x in row) for row in A)
    b_tup = tuple(int(bi) for bi in b)
    q_tup = tuple(quad_guards)

    base_lin_guards: List[Poly] = [
        linear_row_to_guard_poly(v_ord, row, bi)
        for row, bi in zip(A_tup, b_tup)
    ]
    cg_cuts = derive_farkas_cg_cuts(v_ord, A_tup, b_tup)
    cg_guards: List[Poly] = [
        linear_row_to_guard_poly(v_ord, c["a"], int(c["rhs"]))
        for c in cg_cuts
    ]
    all_lin_guards: List[Poly] = base_lin_guards + cg_guards

    blocks: List[SosLdlCertificate] = []
    for bt in block_targets:
        blk = prove_quadratic_nonneg(
            bt,
            linear_guards=all_lin_guards,
            quad_guards=q_tup,
        )
        if blk is None:
            return None
        blocks.append(blk)

    cert = HybridLdlFarkasCert(
        target_poly=target_poly,
        ceiling_denom=int(ceiling_denom),
        vars_order=v_ord,
        A=A_tup,
        b=b_tup,
        cg_cuts=tuple(cg_cuts),
        quad_guards=q_tup,
        sos_blocks=tuple(blocks),
        strategy="hybrid_multiblock_ldl_farkas",
    )
    if cert.verify():
        return cert
    return None


__all__ = [
    "HybridLdlFarkasCert",
    "certify_additive_hybrid_blocks",
    "derive_farkas_cg_cuts",
    "linear_row_to_guard_poly",
    "poly_has_int_coeffs",
    "prove_hybrid_ldl_farkas",
    "verify_cg_cut",
    "verify_hybrid_ldl_farkas_cert",
]
