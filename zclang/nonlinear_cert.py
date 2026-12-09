"""Exact Integer-Interval Krawczyk-Newton, Weighted Automaton Spectral WCET,
2x2 Collatz-Wielandt Perron Bracket, and U_8 Anti-Collusion Certifier for ZC.

Pure stdlib Python 3 — ZERO floating-point literals, ZERO float(), ZERO `/`
(exact arbitrary-precision `int`, `//`, and `fractions.Fraction` only).

Formal Lean 4.36.0 backing: `lean4/ZcvidZcmathTransferCert.lean`.
C11 runtime mirror:         `csrc/zcvid_spectral_cert.h`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


DEFAULT_SCALE: int = 1000000000

U8_MASKS: tuple[int, ...] = (
    31, 47, 55, 59, 61, 62, 77, 78, 83,
    85, 90, 99, 102, 105, 116, 120, 135, 139,
    150, 153, 156, 165, 170, 172, 177, 178, 192,
)

_U8_SET: frozenset[int] = frozenset(U8_MASKS)


def fdiv(a: int, b: int) -> int:
    """Exact floor division for positive divisor `b > 0`."""
    if b <= 0:
        raise ValueError("fdiv requires b > 0")
    return a // b


def cdiv(a: int, b: int) -> int:
    """Exact ceiling division for positive divisor `b > 0`."""
    if b <= 0:
        raise ValueError("cdiv requires b > 0")
    return -((-a) // b)


def gcd_int(a: int, b: int) -> int:
    """Exact non-negative Euclidean GCD over `int`."""
    x = abs(a)
    y = abs(b)
    while y != 0:
        x, y = y, x % y
    return x


# ============================================================================
# 1. Exact Outward-Rounded Integer-Interval Arithmetic (`IntInterval`)
# ============================================================================


@dataclass(frozen=True)
class IntInterval:
    """Scaled integer interval `[lo / scale, hi / scale]` with outward rounding."""

    lo: int
    hi: int
    scale: int = DEFAULT_SCALE

    def __post_init__(self) -> None:
        if self.scale <= 0:
            raise ValueError("scale must be strictly positive")
        if self.lo > self.hi:
            raise ValueError(f"invalid interval: lo={self.lo} > hi={self.hi}")

    @classmethod
    def pt(cls, x: int, scale: int = DEFAULT_SCALE) -> "IntInterval":
        return cls(lo=x, hi=x, scale=scale)

    @classmethod
    def from_fraction(
        cls,
        value: Fraction,
        scale: int = DEFAULT_SCALE,
    ) -> "IntInterval":
        if scale <= 0:
            raise ValueError("scale must be strictly positive")
        num = value.numerator * scale
        den = value.denominator
        return cls(lo=fdiv(num, den), hi=cdiv(num, den), scale=scale)

    def _check_scale(self, other: "IntInterval") -> None:
        if self.scale != other.scale:
            raise ValueError(
                f"mismatched interval scales: {self.scale} != {other.scale}"
            )

    def add(self, other: "IntInterval") -> "IntInterval":
        self._check_scale(other)
        return IntInterval(
            lo=self.lo + other.lo,
            hi=self.hi + other.hi,
            scale=self.scale,
        )

    def sub(self, other: "IntInterval") -> "IntInterval":
        self._check_scale(other)
        return IntInterval(
            lo=self.lo - other.hi,
            hi=self.hi - other.lo,
            scale=self.scale,
        )

    def neg(self) -> "IntInterval":
        return IntInterval(lo=-self.hi, hi=-self.lo, scale=self.scale)

    def mul(self, other: "IntInterval") -> "IntInterval":
        self._check_scale(other)
        p1 = self.lo * other.lo
        p2 = self.lo * other.hi
        p3 = self.hi * other.lo
        p4 = self.hi * other.hi
        mn = min(p1, p2, p3, p4)
        mx = max(p1, p2, p3, p4)
        return IntInterval(
            lo=fdiv(mn, self.scale),
            hi=cdiv(mx, self.scale),
            scale=self.scale,
        )

    def sq(self) -> "IntInterval":
        if self.lo >= 0:
            return IntInterval(
                lo=fdiv(self.lo * self.lo, self.scale),
                hi=cdiv(self.hi * self.hi, self.scale),
                scale=self.scale,
            )
        if self.hi <= 0:
            return IntInterval(
                lo=fdiv(self.hi * self.hi, self.scale),
                hi=cdiv(self.lo * self.lo, self.scale),
                scale=self.scale,
            )
        dom = max(-self.lo, self.hi)
        return IntInterval(
            lo=0,
            hi=cdiv(dom * dom, self.scale),
            scale=self.scale,
        )

    def inv(self) -> "IntInterval":
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("interval reciprocal across zero")
        ss = self.scale * self.scale
        if self.lo > 0:
            return IntInterval(
                lo=fdiv(ss, self.hi),
                hi=cdiv(ss, self.lo),
                scale=self.scale,
            )
        return IntInterval(
            lo=fdiv(-ss, -self.hi),
            hi=cdiv(-ss, -self.lo),
            scale=self.scale,
        )

    def div(self, other: "IntInterval") -> "IntInterval":
        self._check_scale(other)
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("interval division across zero")
        lows: list[int] = []
        highs: list[int] = []
        for num in (self.lo, self.hi):
            for den in (other.lo, other.hi):
                if den > 0:
                    lows.append(fdiv(num * self.scale, den))
                    highs.append(cdiv(num * self.scale, den))
                else:
                    lows.append(fdiv(-(num * self.scale), -den))
                    highs.append(cdiv(-(num * self.scale), -den))
        return IntInterval(lo=min(lows), hi=max(highs), scale=self.scale)

    def abs_max(self) -> int:
        return max(abs(self.lo), abs(self.hi))

    def subset_strict(self, outer: "IntInterval") -> bool:
        self._check_scale(outer)
        return outer.lo < self.lo and self.hi < outer.hi

    def contains_pt(self, x: int) -> bool:
        return self.lo <= x <= self.hi

    def contains_fraction(self, value: Fraction) -> bool:
        lhs = self.lo * value.denominator
        mid = value.numerator * self.scale
        rhs = self.hi * value.denominator
        return lhs <= mid <= rhs

    def to_fraction_bounds(self) -> tuple[Fraction, Fraction]:
        return (Fraction(self.lo, self.scale), Fraction(self.hi, self.scale))


def poly_eval_iiv(coeffs: Sequence[int], x: IntInterval) -> IntInterval:
    """Exact Horner evaluation of scaled polynomial sum_{k=0..deg} coeffs[k] * x^k."""
    if not coeffs:
        raise ValueError("coeffs must be non-empty")
    acc = IntInterval.pt(coeffs[-1], x.scale)
    for k in range(len(coeffs) - 2, -1, -1):
        acc = acc.mul(x).add(IntInterval.pt(coeffs[k], x.scale))
    return acc


def poly_deriv_eval_iiv(coeffs: Sequence[int], x: IntInterval) -> IntInterval:
    """Exact Horner evaluation of derivative p'(x)."""
    if not coeffs:
        raise ValueError("coeffs must be non-empty")
    deg = len(coeffs) - 1
    if deg == 0:
        return IntInterval.pt(0, x.scale)
    acc = IntInterval.pt(deg * coeffs[deg], x.scale)
    for k in range(deg - 1, 0, -1):
        acc = acc.mul(x).add(IntInterval.pt(k * coeffs[k], x.scale))
    return acc


# ============================================================================
# 2. Exact Krawczyk-Newton Nonlinear Root & Fixed-Point Certifier (1D & ND)
# ============================================================================


@dataclass(frozen=True)
class Krawczyk1DCert:
    certified: bool
    k_box: IntInterval | None
    contraction_num: int
    scale: int
    reason: str


def verify_krawczyk_1d(
    mid: int,
    radius: int,
    inv_deriv_y: int,
    f_mid: IntInterval,
    df_box: IntInterval,
    scale: int = DEFAULT_SCALE,
) -> Krawczyk1DCert:
    """Exact 1D Krawczyk-Newton root/fixed-point certifier.

    Computes K(X) = (mid - Y * f(mid)) + (1 - Y * F'(X)) * [-radius, +radius]
    and certifies existence + uniqueness iff |1 - Y*F'(X)| < 1 and K(X) subset_strict X.
    """
    if scale <= 0 or radius <= 0:
        return Krawczyk1DCert(
            certified=False,
            k_box=None,
            contraction_num=scale,
            scale=scale,
            reason="INVALID_BOX",
        )
    if f_mid.scale != scale or df_box.scale != scale:
        return Krawczyk1DCert(
            certified=False,
            k_box=None,
            contraction_num=scale,
            scale=scale,
            reason="SCALE_MISMATCH",
        )

    x_box = IntInterval(mid - radius, mid + radius, scale)
    rad_box = IntInterval(-radius, radius, scale)
    y_pt = IntInterval.pt(inv_deriv_y, scale)

    step = y_pt.mul(f_mid)
    e_box = IntInterval.pt(scale, scale).sub(y_pt.mul(df_box))
    lin = e_box.mul(rad_box)
    k_box = IntInterval.pt(mid, scale).sub(step).add(lin)
    norm_e = e_box.abs_max()

    if norm_e >= scale:
        return Krawczyk1DCert(
            certified=False,
            k_box=k_box,
            contraction_num=norm_e,
            scale=scale,
            reason="NON_CONTRACTIVE",
        )
    if not k_box.subset_strict(x_box):
        return Krawczyk1DCert(
            certified=False,
            k_box=k_box,
            contraction_num=norm_e,
            scale=scale,
            reason="NOT_CONTAINED",
        )
    return Krawczyk1DCert(
        certified=True,
        k_box=k_box,
        contraction_num=norm_e,
        scale=scale,
        reason="CERTIFIED",
    )


def _approx_inv_scaled(val: int, scale: int) -> int | None:
    """Exact integer nearest approximation to scale^2 / val (zero float)."""
    if val == 0:
        return None
    ss = scale * scale
    abs_val = abs(val)
    q = (ss + (abs_val // 2)) // abs_val
    return -q if val < 0 else q


def certify_polynomial_root_1d(
    coeffs: Sequence[int],
    mid: int,
    radius: int,
    scale: int = DEFAULT_SCALE,
    inv_deriv_y: int | None = None,
) -> Krawczyk1DCert:
    """Certify existence & uniqueness of a polynomial root in [mid-radius, mid+radius]."""
    if scale <= 0 or radius <= 0 or not coeffs:
        return Krawczyk1DCert(
            certified=False,
            k_box=None,
            contraction_num=scale,
            scale=scale,
            reason="INVALID_BOX",
        )
    x_box = IntInterval(mid - radius, mid + radius, scale)
    f_mid = poly_eval_iiv(coeffs, IntInterval.pt(mid, scale))
    df_box = poly_deriv_eval_iiv(coeffs, x_box)

    if inv_deriv_y is None:
        df_mid = poly_deriv_eval_iiv(coeffs, IntInterval.pt(mid, scale))
        df_center = (df_mid.lo + df_mid.hi) // 2
        inv_deriv_y = _approx_inv_scaled(df_center, scale)
        if inv_deriv_y is None:
            return Krawczyk1DCert(
                certified=False,
                k_box=None,
                contraction_num=scale,
                scale=scale,
                reason="SINGULAR_DERIVATIVE",
            )

    return verify_krawczyk_1d(mid, radius, inv_deriv_y, f_mid, df_box, scale)


def certify_quadratic_invariant(
    a: int,
    b: int,
    c: int,
    mid: int,
    radius: int,
    scale: int = DEFAULT_SCALE,
) -> Krawczyk1DCert:
    """Certify root of quadratic invariant (c + b*x + a*x^2 = 0, scaled by `scale`)."""
    return certify_polynomial_root_1d((c, b, a), mid, radius, scale)


def certify_cubic_invariant(
    a: int,
    b: int,
    c: int,
    d: int,
    mid: int,
    radius: int,
    scale: int = DEFAULT_SCALE,
) -> Krawczyk1DCert:
    """Certify root of cubic invariant (d + c*x + b*x^2 + a*x^3 = 0, scaled by `scale`)."""
    return certify_polynomial_root_1d((d, c, b, a), mid, radius, scale)


def certify_sdf_ray_root(
    sdf_mid: IntInterval,
    sdf_deriv_box: IntInterval,
    t_mid: int,
    t_radius: int,
    scale: int = DEFAULT_SCALE,
    inv_deriv_y: int | None = None,
) -> Krawczyk1DCert:
    """Certify unique ray-surface root for a 1-Lipschitz SDF (|d/dt SDF| <= 1)."""
    if sdf_deriv_box.scale != scale or sdf_mid.scale != scale:
        return Krawczyk1DCert(
            certified=False,
            k_box=None,
            contraction_num=scale,
            scale=scale,
            reason="SCALE_MISMATCH",
        )
    if sdf_deriv_box.abs_max() > scale:
        return Krawczyk1DCert(
            certified=False,
            k_box=None,
            contraction_num=scale,
            scale=scale,
            reason="LIPSCHITZ_VIOLATION",
        )
    if inv_deriv_y is None:
        center_d = (sdf_deriv_box.lo + sdf_deriv_box.hi) // 2
        inv_deriv_y = _approx_inv_scaled(center_d, scale)
        if inv_deriv_y is None:
            return Krawczyk1DCert(
                certified=False,
                k_box=None,
                contraction_num=scale,
                scale=scale,
                reason="SINGULAR_DERIVATIVE",
            )
    return verify_krawczyk_1d(
        t_mid, t_radius, inv_deriv_y, sdf_mid, sdf_deriv_box, scale
    )


@dataclass(frozen=True)
class KrawczykNDCert:
    certified: bool
    dim: int
    k_boxes: tuple[IntInterval, ...]
    max_row_norm: int
    scale: int
    reason: str


def verify_krawczyk_nd(
    mid: Sequence[int],
    radius: Sequence[int],
    y_mat: Sequence[Sequence[int]],
    f_mid: Sequence[IntInterval],
    j_box: Sequence[Sequence[IntInterval]],
    scale: int = DEFAULT_SCALE,
) -> KrawczykNDCert:
    """Exact N-dimensional Krawczyk-Newton nonlinear fixed-point / root certifier.

    Certifies existence & uniqueness of F(x*) = 0 in mid +/- radius iff
    ||I - Y * F'(X)||_inf < 1 AND K(X) subset_strict X componentwise.
    """
    dim = len(mid)
    if (
        dim == 0
        or scale <= 0
        or len(radius) != dim
        or len(y_mat) != dim
        or len(f_mid) != dim
        or len(j_box) != dim
    ):
        return KrawczykNDCert(
            certified=False,
            dim=dim,
            k_boxes=(),
            max_row_norm=scale,
            scale=scale,
            reason="INVALID_BOX",
        )
    for i in range(dim):
        if radius[i] <= 0 or f_mid[i].scale != scale:
            return KrawczykNDCert(
                certified=False,
                dim=dim,
                k_boxes=(),
                max_row_norm=scale,
                scale=scale,
                reason="INVALID_BOX",
            )
        if len(y_mat[i]) != dim or len(j_box[i]) != dim:
            return KrawczykNDCert(
                certified=False,
                dim=dim,
                k_boxes=(),
                max_row_norm=scale,
                scale=scale,
                reason="INVALID_BOX",
            )
        for j in range(dim):
            if j_box[i][j].scale != scale:
                return KrawczykNDCert(
                    certified=False,
                    dim=dim,
                    k_boxes=(),
                    max_row_norm=scale,
                    scale=scale,
                    reason="SCALE_MISMATCH",
                )

    x_boxes = [IntInterval(mid[i] - radius[i], mid[i] + radius[i], scale) for i in range(dim)]
    rad_boxes = [IntInterval(-radius[i], radius[i], scale) for i in range(dim)]

    k_boxes: list[IntInterval] = []
    max_row_norm = 0
    all_contained = True

    for i in range(dim):
        step_i = IntInterval.pt(0, scale)
        for j in range(dim):
            step_i = step_i.add(IntInterval.pt(y_mat[i][j], scale).mul(f_mid[j]))

        row_norm = 0
        lin_i = IntInterval.pt(0, scale)
        for k in range(dim):
            yj = IntInterval.pt(0, scale)
            for j in range(dim):
                yj = yj.add(IntInterval.pt(y_mat[i][j], scale).mul(j_box[j][k]))
            eye = IntInterval.pt(scale if i == k else 0, scale)
            e_ik = eye.sub(yj)
            row_norm += e_ik.abs_max()
            lin_i = lin_i.add(e_ik.mul(rad_boxes[k]))

        if row_norm > max_row_norm:
            max_row_norm = row_norm

        k_i = IntInterval.pt(mid[i], scale).sub(step_i).add(lin_i)
        k_boxes.append(k_i)
        if not k_i.subset_strict(x_boxes[i]):
            all_contained = False

    if max_row_norm >= scale:
        return KrawczykNDCert(
            certified=False,
            dim=dim,
            k_boxes=tuple(k_boxes),
            max_row_norm=max_row_norm,
            scale=scale,
            reason="NON_CONTRACTIVE",
        )
    if not all_contained:
        return KrawczykNDCert(
            certified=False,
            dim=dim,
            k_boxes=tuple(k_boxes),
            max_row_norm=max_row_norm,
            scale=scale,
            reason="NOT_CONTAINED",
        )
    return KrawczykNDCert(
        certified=True,
        dim=dim,
        k_boxes=tuple(k_boxes),
        max_row_norm=max_row_norm,
        scale=scale,
        reason="CERTIFIED",
    )


def certify_nonlinear_control_fixed_point_2d(
    mid: tuple[int, int],
    radius: tuple[int, int],
    y_mat: tuple[tuple[int, int], tuple[int, int]],
    f_mid: tuple[IntInterval, IntInterval],
    j_box: tuple[tuple[IntInterval, IntInterval], tuple[IntInterval, IntInterval]],
    scale: int = DEFAULT_SCALE,
) -> KrawczykNDCert:
    """Certify a 2D coupled nonlinear control equilibrium F(x*, y*) = 0."""
    return verify_krawczyk_nd(mid, radius, y_mat, f_mid, j_box, scale)


# ============================================================================
# 3. Weighted Automaton Transfer Induction & 2x2 Collatz-Wielandt Spectral Cert
# ============================================================================


@dataclass(frozen=True)
class AutomatonSpectralCert:
    certified: bool
    num_states: int
    num_edges: int
    lambda_rate: Fraction
    kappa: tuple[int, ...]
    failing_state: int | None
    reason: str


def verify_weighted_automaton_super_eigenvector(
    num_states: int,
    edges: Sequence[tuple[int, int, int]],
    kappa: Sequence[int],
    lambda_rate: Fraction,
) -> AutomatonSpectralCert:
    """O(|V| + |E|) exact integer super-eigenvector verifier for weighted automata.

    Checks kappa[q] > 0 and sum_{q->q'} w(q,q') * kappa[q'] <= lambda_rate * kappa[q]
    for every state q, certifying worst-case n-step run/WCET/memory/MoR bound
    <= lambda_rate^n * kappa[q0] with zero floating-point eigenvalues.
    """
    if num_states <= 0 or len(kappa) != num_states or lambda_rate <= 0:
        return AutomatonSpectralCert(
            certified=False,
            num_states=num_states,
            num_edges=len(edges),
            lambda_rate=lambda_rate,
            kappa=tuple(kappa),
            failing_state=None,
            reason="INVALID_ARG",
        )

    for q, wq in enumerate(kappa):
        if wq <= 0:
            return AutomatonSpectralCert(
                certified=False,
                num_states=num_states,
                num_edges=len(edges),
                lambda_rate=lambda_rate,
                kappa=tuple(kappa),
                failing_state=q,
                reason="NON_POSITIVE_KAPPA",
            )

    row_sums = [0] * num_states
    for src, dst, weight in edges:
        if src < 0 or src >= num_states or dst < 0 or dst >= num_states or weight < 0:
            return AutomatonSpectralCert(
                certified=False,
                num_states=num_states,
                num_edges=len(edges),
                lambda_rate=lambda_rate,
                kappa=tuple(kappa),
                failing_state=src,
                reason="BAD_EDGE",
            )
        row_sums[src] += weight * kappa[dst]

    l_num = lambda_rate.numerator
    l_den = lambda_rate.denominator
    for q in range(num_states):
        if row_sums[q] * l_den > l_num * kappa[q]:
            return AutomatonSpectralCert(
                certified=False,
                num_states=num_states,
                num_edges=len(edges),
                lambda_rate=lambda_rate,
                kappa=tuple(kappa),
                failing_state=q,
                reason="SUPER_EIGENVECTOR_VIOLATED",
            )

    return AutomatonSpectralCert(
        certified=True,
        num_states=num_states,
        num_edges=len(edges),
        lambda_rate=lambda_rate,
        kappa=tuple(kappa),
        failing_state=None,
        reason="CERTIFIED",
    )


def certify_nstep_wcet_bound(
    cert: AutomatonSpectralCert,
    start_state: int,
    steps: int,
) -> Fraction:
    """Exact rational n-step WCET/growth bound `lambda^steps * kappa[start_state]`."""
    if not cert.certified:
        raise ValueError(f"automaton certificate is not valid: {cert.reason}")
    if start_state < 0 or start_state >= cert.num_states or steps < 0:
        raise ValueError("invalid start_state or negative steps")
    return Fraction(
        (cert.lambda_rate.numerator ** steps) * cert.kappa[start_state],
        cert.lambda_rate.denominator ** steps,
    )


def exact_automaton_run_sum(
    num_states: int,
    edges: Sequence[tuple[int, int, int]],
    terminal_weights: Sequence[int],
    steps: int,
) -> tuple[int, ...]:
    """Exact DP weighted runSum after `steps` transitions from every state."""
    if len(terminal_weights) != num_states or steps < 0:
        raise ValueError("invalid terminal_weights or steps")
    cur = list(terminal_weights)
    for _ in range(steps):
        nxt = [0] * num_states
        for src, dst, weight in edges:
            nxt[src] += weight * cur[dst]
        cur = nxt
    return tuple(cur)


@dataclass(frozen=True)
class Perron2x2Cert:
    certified: bool
    bound_type: str
    j_rate: Fraction
    witness: tuple[int, int]
    reason: str


def verify_perron_2x2_witness_lower(
    a: int,
    b: int,
    c: int,
    d: int,
    j_rate: Fraction,
    y0: int,
    y1: int,
) -> bool:
    if a < 0 or b < 0 or c < 0 or d < 0 or j_rate <= 0 or y0 <= 0 or y1 <= 0:
        return False
    jn = j_rate.numerator
    jd = j_rate.denominator
    return (a * y0 + b * y1) * jd >= jn * y0 and (c * y0 + d * y1) * jd >= jn * y1


def verify_perron_2x2_witness_upper(
    u: int,
    v: int,
    w: int,
    x: int,
    j_rate: Fraction,
    z0: int,
    z1: int,
) -> bool:
    if u < 0 or v < 0 or w < 0 or x < 0 or j_rate <= 0 or z0 <= 0 or z1 <= 0:
        return False
    jn = j_rate.numerator
    jd = j_rate.denominator
    return (u * z0 + v * z1) * jd < jn * z0 and (w * z0 + x * z1) * jd < jn * z1


def certify_perron_2x2_lower(
    a: int,
    b: int,
    c: int,
    d: int,
    j_rate: Fraction,
) -> Perron2x2Cert:
    """Exact 2x2 Collatz-Wielandt lower Perron-root certifier (`rho(P) >= j_rate`)."""
    if a <= 0 or b <= 0 or c <= 0 or d <= 0 or j_rate <= 0:
        return Perron2x2Cert(
            certified=False,
            bound_type="lower",
            j_rate=j_rate,
            witness=(0, 0),
            reason="NON_POSITIVE",
        )
    jn = j_rate.numerator
    jd = j_rate.denominator
    aa, bb, cc, dd = a * jd, b * jd, c * jd, d * jd

    if jn <= aa:
        y0, y1 = jn, 1
    elif jn <= dd:
        y0, y1 = 1, jn
    else:
        if (jn - aa) * (jn - dd) > bb * cc:
            return Perron2x2Cert(
                certified=False,
                bound_type="lower",
                j_rate=j_rate,
                witness=(0, 0),
                reason="BOUND_TOO_HIGH",
            )
        g = gcd_int(bb, jn - aa)
        y0 = bb // g
        y1 = (jn - aa) // g

    if not verify_perron_2x2_witness_lower(a, b, c, d, j_rate, y0, y1):
        return Perron2x2Cert(
            certified=False,
            bound_type="lower",
            j_rate=j_rate,
            witness=(0, 0),
            reason="WITNESS_FAILED",
        )
    return Perron2x2Cert(
        certified=True,
        bound_type="lower",
        j_rate=j_rate,
        witness=(y0, y1),
        reason="CERTIFIED",
    )


def certify_perron_2x2_upper(
    u: int,
    v: int,
    w: int,
    x: int,
    j_rate: Fraction,
) -> Perron2x2Cert:
    """Exact 2x2 Collatz-Wielandt upper Perron-root certifier (`rho(Q) < j_rate`)."""
    if u < 0 or v <= 0 or w <= 0 or x < 0 or j_rate <= 0:
        return Perron2x2Cert(
            certified=False,
            bound_type="upper",
            j_rate=j_rate,
            witness=(0, 0),
            reason="NON_POSITIVE",
        )
    jn = j_rate.numerator
    jd = j_rate.denominator
    uu, vv, ww, xx = u * jd, v * jd, w * jd, x * jd
    if jn <= uu or jn <= xx or (jn - uu) * (jn - xx) <= vv * ww:
        return Perron2x2Cert(
            certified=False,
            bound_type="upper",
            j_rate=j_rate,
            witness=(0, 0),
            reason="BOUND_TOO_LOW",
        )

    delta = (jn - uu) * (jn - xx) - vv * ww
    z0 = 2 * vv * ww + delta
    z1 = 2 * ww * (jn - uu)
    g = gcd_int(z0, z1)
    z0 //= g
    z1 //= g

    if not verify_perron_2x2_witness_upper(u, v, w, x, j_rate, z0, z1):
        return Perron2x2Cert(
            certified=False,
            bound_type="upper",
            j_rate=j_rate,
            witness=(0, 0),
            reason="WITNESS_FAILED",
        )
    return Perron2x2Cert(
        certified=True,
        bound_type="upper",
        j_rate=j_rate,
        witness=(z0, z1),
        reason="CERTIFIED",
    )


def certify_perron_2x2_bracket(
    a: int,
    b: int,
    c: int,
    d: int,
    lo_rate: Fraction,
    hi_rate: Fraction,
) -> tuple[Perron2x2Cert, Perron2x2Cert]:
    """Certify simultaneous Perron-root bracket `lo_rate <= rho(P) < hi_rate`."""
    lo_c = certify_perron_2x2_lower(a, b, c, d, lo_rate)
    hi_c = certify_perron_2x2_upper(a, b, c, d, hi_rate)
    return (lo_c, hi_c)


# ============================================================================
# 4. Hemi-Icosahedral Hub U_8 & Ternary Bit-Witness Anti-Collusion Verifier
# ============================================================================


def two_ones_mask_u8(a: int, b: int, c: int) -> int:
    """Bitmask of coordinates k in 0..7 with bit(a,k)+bit(b,k)+bit(c,k) == 2."""
    na = 255 ^ a
    nb = 255 ^ b
    nc = 255 ^ c
    return (a & b & nc) | (a & nb & c) | (na & b & c)


def find_ternary_witness_u8(a: int, b: int, c: int) -> int | None:
    """Return smallest bit k in 0..7 with bit(a,k)+bit(b,k)+bit(c,k) == 2, else None."""
    m = two_ones_mask_u8(a, b, c)
    if m == 0:
        return None
    for k in range(8):
        if (m >> k) & 1:
            return k
    return None


def verify_sperner_u8(masks: Sequence[int]) -> tuple[bool, tuple[int, int] | None]:
    n = len(masks)
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            if (masks[i] & masks[j]) == masks[i]:
                return (False, (i, j))
    return (True, None)


def verify_sunflower3_free_u8(
    masks: Sequence[int],
) -> tuple[bool, tuple[int, int, int] | None]:
    n = len(masks)
    for i in range(n):
        for j in range(i + 1, n):
            ab = masks[i] & masks[j]
            for k in range(j + 1, n):
                if masks[i] == masks[j] or masks[i] == masks[k] or masks[j] == masks[k]:
                    continue
                if ab == (masks[i] & masks[k]) and ab == (masks[j] & masks[k]):
                    return (False, (i, j, k))
    return (True, None)


def verify_ternary_witness_family_u8(
    masks: Sequence[int],
) -> tuple[bool, tuple[int, int, int] | None]:
    n = len(masks)
    for i in range(n):
        for j in range(n):
            for k in range(n):
                a, b, c = masks[i], masks[j], masks[k]
                if a == b and b == c:
                    continue
                if two_ones_mask_u8(a, b, c) == 0:
                    return (False, (i, j, k))
    return (True, None)


def schedule_3way_slot_u8(actor_a: int, actor_b: int, actor_c: int) -> int | None:
    """O(1) deterministic conflict-free slot k in 0..7 for any non-identical triple in 0..26."""
    if not (0 <= actor_a < 27 and 0 <= actor_b < 27 and 0 <= actor_c < 27):
        return None
    if actor_a == actor_b and actor_b == actor_c:
        return None
    ma, mb, mc = U8_MASKS[actor_a], U8_MASKS[actor_b], U8_MASKS[actor_c]
    if ma not in _U8_SET or mb not in _U8_SET or mc not in _U8_SET:
        return None
    return find_ternary_witness_u8(ma, mb, mc)
