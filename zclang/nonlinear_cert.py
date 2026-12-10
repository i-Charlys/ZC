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


# ============================================================================
# 5. Multi-Box Overlapping Krawczyk-Newton Analytic Continuation Chain
#    (Transferred from `Av1324C30aBreakthrough.lean`, 100% zero-float)
# ============================================================================


@dataclass(frozen=True)
class KrawczykChainBox:
    """Single interval-parameterized box covering `z in [z_lo, z_hi]`."""

    z_lo: Fraction
    z_hi: Fraction
    mid: tuple[int, ...]
    radius: tuple[int, ...]
    y_mat: tuple[tuple[int, ...], ...]
    f_mid: tuple[IntInterval, ...]
    j_box: tuple[tuple[IntInterval, ...], ...]


@dataclass(frozen=True)
class KrawczykJunction:
    """Pointwise Krawczyk data evaluated at the shared junction `z = b1.z_hi == b2.z_lo`."""

    f_mid: tuple[IntInterval, ...]
    j_box: tuple[tuple[IntInterval, ...], ...]
    y_mat: tuple[tuple[int, ...], ...] | None = None


@dataclass(frozen=True)
class KrawczykChainCert:
    certified: bool
    num_boxes: int
    num_junctions: int
    z_start: Fraction | None
    z_end: Fraction | None
    failing_index: int | None
    max_contraction_num: int
    scale: int
    reason: str


def compute_krawczyk_overlap(
    b1: KrawczykChainBox,
    b2: KrawczykChainBox,
) -> tuple[tuple[int, ...], tuple[int, ...]] | None:
    """Compute exact centered sub-box `(sc, sr)` strictly inside `b1 cap b2`."""
    dim = len(b1.mid)
    if (
        dim == 0
        or len(b2.mid) != dim
        or len(b1.radius) != dim
        or len(b2.radius) != dim
    ):
        return None
    sc: list[int] = []
    sr: list[int] = []
    for i in range(dim):
        lo = max(b1.mid[i] - b1.radius[i], b2.mid[i] - b2.radius[i])
        hi = min(b1.mid[i] + b1.radius[i], b2.mid[i] + b2.radius[i])
        c_i = fdiv(lo + hi, 2)
        r_i = min(c_i - lo, hi - c_i)
        if r_i <= 0:
            return None
        sc.append(c_i)
        sr.append(r_i)
    return (tuple(sc), tuple(sr))


def certify_krawczyk_chain(
    boxes: Sequence[KrawczykChainBox],
    junctions: Sequence[KrawczykJunction],
    z_start: Fraction,
    z_end: Fraction,
    initial_point: Sequence[int] | None = None,
    scale: int = DEFAULT_SCALE,
) -> KrawczykChainCert:
    """Certify multi-box overlapping Krawczyk-Newton analytic continuation on `[z_start, z_end]`.

    Checks:
      1. Boundary coverage: `boxes[0].z_lo == z_start` and `boxes[-1].z_hi == z_end`.
      2. Optional strict initial-point enclosure inside `boxes[0]`.
      3. Uniform ND Krawczyk certification on every box `boxes[k]`.
      4. Exact rational continuity `b1.z_hi == b2.z_lo`, strictly non-empty overlap
         `O_k = b1 cap b2`, and ND Krawczyk certification on `O_k` at every junction `k`.
    """
    n_boxes = len(boxes)
    n_juncs = len(junctions)
    if scale <= 0 or n_boxes == 0 or n_juncs != n_boxes - 1 or z_start >= z_end:
        return KrawczykChainCert(
            certified=False,
            num_boxes=n_boxes,
            num_junctions=n_juncs,
            z_start=z_start,
            z_end=z_end,
            failing_index=None,
            max_contraction_num=scale,
            scale=scale,
            reason="INVALID_CHAIN_ARGS",
        )

    if boxes[0].z_lo != z_start or boxes[-1].z_hi != z_end:
        return KrawczykChainCert(
            certified=False,
            num_boxes=n_boxes,
            num_junctions=n_juncs,
            z_start=boxes[0].z_lo,
            z_end=boxes[-1].z_hi,
            failing_index=0 if boxes[0].z_lo != z_start else n_boxes - 1,
            max_contraction_num=scale,
            scale=scale,
            reason="BOUNDARY_MISMATCH",
        )

    dim = len(boxes[0].mid)
    if dim == 0:
        return KrawczykChainCert(
            certified=False,
            num_boxes=n_boxes,
            num_junctions=n_juncs,
            z_start=z_start,
            z_end=z_end,
            failing_index=0,
            max_contraction_num=scale,
            scale=scale,
            reason="EMPTY_DIM",
        )

    if initial_point is not None:
        if len(initial_point) != dim:
            return KrawczykChainCert(
                certified=False,
                num_boxes=n_boxes,
                num_junctions=n_juncs,
                z_start=z_start,
                z_end=z_end,
                failing_index=0,
                max_contraction_num=scale,
                scale=scale,
                reason="INITIAL_DIM_MISMATCH",
            )
        b0 = boxes[0]
        for i in range(dim):
            if not (b0.mid[i] - b0.radius[i] < initial_point[i] < b0.mid[i] + b0.radius[i]):
                return KrawczykChainCert(
                    certified=False,
                    num_boxes=n_boxes,
                    num_junctions=n_juncs,
                    z_start=z_start,
                    z_end=z_end,
                    failing_index=0,
                    max_contraction_num=scale,
                    scale=scale,
                    reason="INITIAL_POINT_OUTSIDE_BOX0",
                )

    max_contraction = 0
    for idx, box in enumerate(boxes):
        if len(box.mid) != dim or box.z_lo >= box.z_hi:
            return KrawczykChainCert(
                certified=False,
                num_boxes=n_boxes,
                num_junctions=n_juncs,
                z_start=z_start,
                z_end=z_end,
                failing_index=idx,
                max_contraction_num=scale,
                scale=scale,
                reason="INVALID_BOX_DOMAIN",
            )
        res = verify_krawczyk_nd(
            box.mid, box.radius, box.y_mat, box.f_mid, box.j_box, scale
        )
        if not res.certified:
            return KrawczykChainCert(
                certified=False,
                num_boxes=n_boxes,
                num_junctions=n_juncs,
                z_start=z_start,
                z_end=z_end,
                failing_index=idx,
                max_contraction_num=res.max_row_norm,
                scale=scale,
                reason=f"BOX_{res.reason}",
            )
        if res.max_row_norm > max_contraction:
            max_contraction = res.max_row_norm

    for idx in range(n_juncs):
        b1 = boxes[idx]
        b2 = boxes[idx + 1]
        junc = junctions[idx]
        if b1.z_hi != b2.z_lo:
            return KrawczykChainCert(
                certified=False,
                num_boxes=n_boxes,
                num_junctions=n_juncs,
                z_start=z_start,
                z_end=z_end,
                failing_index=idx,
                max_contraction_num=scale,
                scale=scale,
                reason="Z_GAP_AT_JUNCTION",
            )
        overlap = compute_krawczyk_overlap(b1, b2)
        if overlap is None:
            return KrawczykChainCert(
                certified=False,
                num_boxes=n_boxes,
                num_junctions=n_juncs,
                z_start=z_start,
                z_end=z_end,
                failing_index=idx,
                max_contraction_num=scale,
                scale=scale,
                reason="DISJOINT_OVERLAP",
            )
        sc, sr = overlap
        j_y = b2.y_mat if junc.y_mat is None else junc.y_mat
        jres = verify_krawczyk_nd(sc, sr, j_y, junc.f_mid, junc.j_box, scale)
        if not jres.certified:
            return KrawczykChainCert(
                certified=False,
                num_boxes=n_boxes,
                num_junctions=n_juncs,
                z_start=z_start,
                z_end=z_end,
                failing_index=idx,
                max_contraction_num=jres.max_row_norm,
                scale=scale,
                reason=f"JUNCTION_{jres.reason}",
            )
        if jres.max_row_norm > max_contraction:
            max_contraction = jres.max_row_norm

    return KrawczykChainCert(
        certified=True,
        num_boxes=n_boxes,
        num_junctions=n_juncs,
        z_start=z_start,
        z_end=z_end,
        failing_index=None,
        max_contraction_num=max_contraction,
        scale=scale,
        reason="CERTIFIED",
    )


# ============================================================================
# 6. Directed-Rounding 2x2 DP Transfer Contraction & Closed-Walk Sync
#    (Transferred from `CapSetC4aBreakthrough.lean`, 100% zero-float)
# ============================================================================


@dataclass(frozen=True)
class ClosedWalkSyncCert:
    certified: bool
    n_b: int
    n_a: int
    walk_len: int
    c1_sum: int
    c2_sum: int
    thresh_s1: int
    thresh_s2: int
    blocking_rows: tuple[int, ...]
    reason: str


def verify_closed_walk_sync(
    n_b: int,
    n_a: int,
    thresh_s1: int,
    thresh_s2: int,
    gadget_rows: Sequence[int] | None = None,
    src_bit: int = 0,
    tgt_bit: int = 1,
    real_bits: Sequence[int] | None = None,
) -> ClosedWalkSyncCert:
    """Exact dual-linear-functional closed-walk bit-witness synchronization verifier.

    Certifies that for a port-transpose closed walk `B^{n_b} A^{n_a}`:
      1. `3 * thresh_s1 > c1_sum = 1 + (n_b - 1) + 1 + 2 * (n_a - 1)` (kills State 1)
      2. `3 * thresh_s2 < 2 * c2_sum` where `c2_sum = 1 + 2 * (n_b - 1) + 1 + (n_a - 1)` (kills State 2)
      3. A non-empty feasible synchronized walk assignment exists.
      4. Optionally verifies an 8-bit gadget's ternary bit-witness property, injective
         real projection, and exact blocking set.
    """
    if n_b < 1 or n_a < 1:
        return ClosedWalkSyncCert(
            certified=False,
            n_b=n_b,
            n_a=n_a,
            walk_len=n_b + n_a,
            c1_sum=0,
            c2_sum=0,
            thresh_s1=thresh_s1,
            thresh_s2=thresh_s2,
            blocking_rows=(),
            reason="INVALID_WALK_LENGTH",
        )

    c1_sum = 1 + (n_b - 1) + 1 + 2 * (n_a - 1)
    c2_sum = 1 + 2 * (n_b - 1) + 1 + (n_a - 1)
    if 3 * thresh_s1 <= c1_sum:
        return ClosedWalkSyncCert(
            certified=False,
            n_b=n_b,
            n_a=n_a,
            walk_len=n_b + n_a,
            c1_sum=c1_sum,
            c2_sum=c2_sum,
            thresh_s1=thresh_s1,
            thresh_s2=thresh_s2,
            blocking_rows=(),
            reason="STATE1_SYNC_FAILED",
        )
    if 3 * thresh_s2 >= 2 * c2_sum:
        return ClosedWalkSyncCert(
            certified=False,
            n_b=n_b,
            n_a=n_a,
            walk_len=n_b + n_a,
            c1_sum=c1_sum,
            c2_sum=c2_sum,
            thresh_s1=thresh_s1,
            thresh_s2=thresh_s2,
            blocking_rows=(),
            reason="STATE2_SYNC_FAILED",
        )

    feasible = False
    for i0 in (0, 1):
        for ij in (0, 1):
            for m_b in range(n_b):
                for m_a in range(n_a):
                    s1 = i0 + m_b + ij + 2 * m_a
                    s2 = i0 + 2 * m_b + ij + m_a
                    if s1 >= thresh_s1 and s2 <= thresh_s2:
                        feasible = True
                        break
                if feasible:
                    break
            if feasible:
                break
        if feasible:
            break

    if not feasible:
        return ClosedWalkSyncCert(
            certified=False,
            n_b=n_b,
            n_a=n_a,
            walk_len=n_b + n_a,
            c1_sum=c1_sum,
            c2_sum=c2_sum,
            thresh_s1=thresh_s1,
            thresh_s2=thresh_s2,
            blocking_rows=(),
            reason="EMPTY_SYNC_REGION",
        )

    blocking: tuple[int, ...] = ()
    if gadget_rows is not None:
        rows = tuple(gadget_rows)
        n_rows = len(rows)
        if n_rows == 0 or len(set(rows)) != n_rows or not all(0 <= r < 256 for r in rows):
            return ClosedWalkSyncCert(
                certified=False,
                n_b=n_b,
                n_a=n_a,
                walk_len=n_b + n_a,
                c1_sum=c1_sum,
                c2_sum=c2_sum,
                thresh_s1=thresh_s1,
                thresh_s2=thresh_s2,
                blocking_rows=(),
                reason="INVALID_GADGET_ROWS",
            )
        ok_tw, _ = verify_ternary_witness_family_u8(rows)
        if not ok_tw:
            return ClosedWalkSyncCert(
                certified=False,
                n_b=n_b,
                n_a=n_a,
                walk_len=n_b + n_a,
                c1_sum=c1_sum,
                c2_sum=c2_sum,
                thresh_s1=thresh_s1,
                thresh_s2=thresh_s2,
                blocking_rows=(),
                reason="TERNARY_WITNESS_FAILED",
            )
        rb = (
            tuple(b for b in range(8) if b != src_bit and b != tgt_bit)
            if real_bits is None
            else tuple(real_bits)
        )
        all_bits = sorted((src_bit, tgt_bit) + rb)
        if all_bits != [0, 1, 2, 3, 4, 5, 6, 7]:
            return ClosedWalkSyncCert(
                certified=False,
                n_b=n_b,
                n_a=n_a,
                walk_len=n_b + n_a,
                c1_sum=c1_sum,
                c2_sum=c2_sum,
                thresh_s1=thresh_s1,
                thresh_s2=thresh_s2,
                blocking_rows=(),
                reason="INVALID_BIT_PARTITION",
            )
        real_mask = 0
        for b in rb:
            real_mask |= 1 << b
        if len({r & real_mask for r in rows}) != n_rows:
            return ClosedWalkSyncCert(
                certified=False,
                n_b=n_b,
                n_a=n_a,
                walk_len=n_b + n_a,
                c1_sum=c1_sum,
                c2_sum=c2_sum,
                thresh_s1=thresh_s1,
                thresh_s2=thresh_s2,
                blocking_rows=(),
                reason="NON_INJECTIVE_REAL_PROJ",
            )
        live: set[int] = set()
        for i in range(n_rows):
            ra = rows[i]
            for j in range(i, n_rows):
                rb_row = rows[j]
                for k in range(j, n_rows):
                    rc = rows[k]
                    two = two_ones_mask_u8(ra, rb_row, rc)
                    if two & real_mask:
                        continue
                    s_src = ((ra >> src_bit) & 1) + ((rb_row >> src_bit) & 1) + ((rc >> src_bit) & 1)
                    s_tgt = (
                        (1 - ((ra >> tgt_bit) & 1))
                        + (1 - ((rb_row >> tgt_bit) & 1))
                        + (1 - ((rc >> tgt_bit) & 1))
                    )
                    if s_src in (1, 2) and s_src == s_tgt:
                        live.add(ra)
                        live.add(rb_row)
                        live.add(rc)
        blocking = tuple(sorted(set(rows) - live))

    return ClosedWalkSyncCert(
        certified=True,
        n_b=n_b,
        n_a=n_a,
        walk_len=n_b + n_a,
        c1_sum=c1_sum,
        c2_sum=c2_sum,
        thresh_s1=thresh_s1,
        thresh_s2=thresh_s2,
        blocking_rows=blocking,
        reason="CERTIFIED",
    )


@dataclass(frozen=True)
class DirectedDP2x2Cert:
    certified: bool
    round_mode: str
    scale: int
    num_steps: int
    matrix: tuple[tuple[int, int], tuple[int, int]]
    reason: str


def _round_fraction_scaled(val: Fraction, scale: int, round_mode: str) -> int:
    num = val.numerator * scale
    den = val.denominator
    if round_mode == "floor":
        return fdiv(num, den)
    return cdiv(num, den)


def contract_dp_directed_2x2(
    step0_by_a: tuple[
        Sequence[tuple[int, int, bool, Fraction]],
        Sequence[tuple[int, int, bool, Fraction]],
    ],
    middle_steps: Sequence[Sequence[tuple[int, int, bool, Fraction]]],
    step_last_by_b: tuple[
        Sequence[tuple[int, int, bool, Fraction]],
        Sequence[tuple[int, int, bool, Fraction]],
    ],
    scale: int = DEFAULT_SCALE,
    round_mode: str = "floor",
    sync_weights_1: Sequence[int] | None = None,
    sync_weights_2: Sequence[int] | None = None,
    thresh_s1: int | None = None,
    thresh_s2: int | None = None,
) -> DirectedDP2x2Cert:
    """Directed-rounding closed-walk transfer DP contraction into a certified 2x2 integer matrix.

    Each transition entry is `(src_port, dst_port, is_blocking, exact_weight)` with
    `src_port, dst_port in {0, 1}` and `exact_weight >= 0`.
    - `round_mode == "floor"`: every per-step scaling and final contraction rounds DOWN (`fdiv`),
      producing a sound integer lower-bound matrix `P_lo <= S * P_exact`.
    - `round_mode == "ceil"`: every per-step scaling and final contraction rounds UP (`cdiv`),
      producing a sound integer upper-bound matrix `P_hi >= S * P_exact`.
    When `sync_weights_1, sync_weights_2, thresh_s1, thresh_s2` are supplied, closed walks are
    filtered by `visited_blocking OR (s1 >= thresh_s1 and s2 <= thresh_s2)`.
    """
    zero_mat = ((0, 0), (0, 0))
    num_steps = 2 + len(middle_steps)
    if scale <= 0 or round_mode not in ("floor", "ceil"):
        return DirectedDP2x2Cert(
            certified=False,
            round_mode=round_mode,
            scale=scale,
            num_steps=num_steps,
            matrix=zero_mat,
            reason="INVALID_ARGS",
        )

    use_sync = (
        sync_weights_1 is not None
        or sync_weights_2 is not None
        or thresh_s1 is not None
        or thresh_s2 is not None
    )
    if use_sync:
        if (
            sync_weights_1 is None
            or sync_weights_2 is None
            or thresh_s1 is None
            or thresh_s2 is None
            or len(sync_weights_1) != num_steps
            or len(sync_weights_2) != num_steps
        ):
            return DirectedDP2x2Cert(
                certified=False,
                round_mode=round_mode,
                scale=scale,
                num_steps=num_steps,
                matrix=zero_mat,
                reason="INVALID_SYNC_SPEC",
            )

    def _compile_table(
        entries: Sequence[tuple[int, int, bool, Fraction]],
    ) -> list[tuple[int, int, bool, int]] | None:
        agg: dict[tuple[int, int, bool], Fraction] = {}
        for src_p, dst_p, blk, wt in entries:
            if src_p not in (0, 1) or dst_p not in (0, 1) or wt < 0:
                return None
            key = (src_p, dst_p, bool(blk))
            agg[key] = agg.get(key, Fraction(0, 1)) + wt
        out_tab: list[tuple[int, int, bool, int]] = []
        for (src_p, dst_p, blk), w_sum in agg.items():
            wi = _round_fraction_scaled(w_sum, scale, round_mode)
            if wi > 0:
                out_tab.append((src_p, dst_p, blk, wi))
        return out_tab

    tab0_a0 = _compile_table(step0_by_a[0])
    tab0_a1 = _compile_table(step0_by_a[1])
    tab_last_b0 = _compile_table(step_last_by_b[0])
    tab_last_b1 = _compile_table(step_last_by_b[1])
    if tab0_a0 is None or tab0_a1 is None or tab_last_b0 is None or tab_last_b1 is None:
        return DirectedDP2x2Cert(
            certified=False,
            round_mode=round_mode,
            scale=scale,
            num_steps=num_steps,
            matrix=zero_mat,
            reason="BAD_TRANSITION",
        )
    mid_tabs: list[list[tuple[int, int, bool, int]]] = []
    for step_entries in middle_steps:
        compiled = _compile_table(step_entries)
        if compiled is None:
            return DirectedDP2x2Cert(
                certified=False,
                round_mode=round_mode,
                scale=scale,
                num_steps=num_steps,
                matrix=zero_mat,
                reason="BAD_TRANSITION",
            )
        mid_tabs.append(compiled)

    tabs0 = (tab0_a0, tab0_a1)
    tabs_last = (tab_last_b0, tab_last_b1)
    scale_pow = scale ** (num_steps - 1)
    rows_out: list[tuple[int, int]] = []

    for a in (0, 1):
        row_vals: list[int] = []
        for b in (0, 1):
            tot = 0
            for start_p in (0, 1):
                # State key: (cur_port, is_blk, s1, s2)
                dp: dict[tuple[int, bool, int, int], int] = {(start_p, False, 0, 0): 1}
                for t in range(num_steps):
                    if t == 0:
                        tab = tabs0[a]
                    elif t < num_steps - 1:
                        tab = mid_tabs[t - 1]
                    else:
                        tab = tabs_last[b]
                    w1 = sync_weights_1[t] if (use_sync and sync_weights_1 is not None) else 0
                    w2 = sync_weights_2[t] if (use_sync and sync_weights_2 is not None) else 0
                    nxt: dict[tuple[int, bool, int, int], int] = {}
                    for (cur_p, is_blk, s1, s2), val in dp.items():
                        for src_p, dst_p, blk, wt in tab:
                            if src_p != cur_p:
                                continue
                            if not use_sync:
                                nkey = (dst_p, False, 0, 0)
                            elif is_blk or blk:
                                nkey = (dst_p, True, 0, 0)
                            else:
                                nkey = (dst_p, False, s1 + w1 * src_p, s2 + w2 * src_p)
                            nxt[nkey] = nxt.get(nkey, 0) + val * wt
                    dp = nxt
                for (cur_p, is_blk, s1, s2), val in dp.items():
                    if cur_p != start_p:
                        continue
                    if not use_sync or is_blk or (
                        thresh_s1 is not None
                        and thresh_s2 is not None
                        and s1 >= thresh_s1
                        and s2 <= thresh_s2
                    ):
                        tot += val
            contracted = (
                fdiv(tot, scale_pow) if round_mode == "floor" else cdiv(tot, scale_pow)
            )
            row_vals.append(contracted)
        rows_out.append((row_vals[0], row_vals[1]))

    return DirectedDP2x2Cert(
        certified=True,
        round_mode=round_mode,
        scale=scale,
        num_steps=num_steps,
        matrix=(rows_out[0], rows_out[1]),
        reason="CERTIFIED",
    )


# ============================================================================
# 7. Exact Port-Balanced Sperner & 3-Sunflower-Free Block Gluing
#    (Transferred from `ErdosSzemerediC49aBreakthrough.lean`, 100% zero-float)
# ============================================================================


def verify_sperner_masks(masks: Sequence[int]) -> tuple[bool, tuple[int, int] | None]:
    """Exact Sperner antichain verifier for arbitrary-width non-negative bitmasks."""
    n = len(masks)
    for i in range(n):
        a = masks[i]
        for j in range(i + 1, n):
            b = masks[j]
            ab = a & b
            if ab == a or ab == b:
                return (False, (i, j))
    return (True, None)


def verify_sunflower3_free_masks(
    masks: Sequence[int],
) -> tuple[bool, tuple[int, int, int] | None]:
    """Exact bucketed 3-sunflower-free verifier for arbitrary-width bitmasks."""
    n = len(masks)
    for i in range(n):
        a = masks[i]
        buckets: dict[int, list[tuple[int, int]]] = {}
        for j in range(i + 1, n):
            b = masks[j]
            key = a & b
            prev = buckets.get(key)
            if prev is not None:
                for k_idx, c in prev:
                    if (b & c) == key:
                        return (False, (i, k_idx, j))
                prev.append((j, b))
            else:
                buckets[key] = [(j, b)]
    return (True, None)


def build_h11_masks() -> tuple[int, ...]:
    """Build the canonical 121-set 11-bit Sperner & 3-SF family `H_11` (p0=46, p1=75)."""
    bases = (
        (0, 1, 2, 3, 4, 5, 6),
        (0, 1, 2, 3, 4, 6, 7),
        (0, 1, 2, 6, 9),
    )
    out: set[int] = set()
    for base in bases:
        for a in (1, 3, 4, 5, 9):
            for b in range(11):
                m = 0
                for s in base:
                    m |= 1 << ((a * s + b) % 11)
                out.add(m)
    return tuple(sorted(out))


@dataclass(frozen=True)
class GluedBlockCert:
    certified: bool
    total_bits: int
    main_count: int
    extra_count: int
    total_count: int
    port_counts: tuple[tuple[int, int], tuple[int, int]]
    glued_masks: tuple[int, ...]
    reason: str


def _project_drop_bit(mask: int, total_bits: int, drop_bit: int) -> int:
    res = 0
    dst = 0
    for b in range(total_bits):
        if b == drop_bit:
            continue
        if (mask >> b) & 1:
            res |= 1 << dst
        dst += 1
    return res


def glue_sperner_sf3_blocks(
    base_masks: Sequence[int],
    base_bits: int,
    base_port: int,
    aux_masks: Sequence[int],
    aux_bits: int,
    aux_port: int = 0,
    extra_masks: Sequence[int] = (),
    chain_port0: int = 0,
    chain_port1: int = 1,
    verify_glued: bool = True,
) -> GluedBlockCert:
    """Exact port-balanced block gluing `(base ⋈_{base_port, aux_port} aux) U extra`.

    Combines every pair `(s, h)` with `bit(s, base_port) != bit(h, aux_port)` after
    dropping the glued ports, optionally adds lifted-core extra masks (with bit
    `base_port == 0`), verifies Sperner + 3-SF on inputs and (when `verify_glued=True`)
    on the glued block, and returns exact port-balance counts on `(chain_port0, chain_port1)`.
    """
    zero_pc = ((0, 0), (0, 0))
    if (
        base_bits < 3
        or aux_bits < 2
        or not (0 <= base_port < base_bits)
        or not (0 <= aux_port < aux_bits)
        or not (0 <= chain_port0 < base_bits)
        or not (0 <= chain_port1 < base_bits)
        or chain_port0 == chain_port1
        or base_port == chain_port0
        or base_port == chain_port1
    ):
        return GluedBlockCert(
            certified=False,
            total_bits=0,
            main_count=0,
            extra_count=0,
            total_count=0,
            port_counts=zero_pc,
            glued_masks=(),
            reason="INVALID_PORT_CONFIG",
        )

    base_lim = 1 << base_bits
    aux_lim = 1 << aux_bits
    if (
        len(base_masks) == 0
        or len(aux_masks) == 0
        or len(set(base_masks)) != len(base_masks)
        or len(set(aux_masks)) != len(aux_masks)
        or not all(0 <= m < base_lim for m in base_masks)
        or not all(0 <= m < aux_lim for m in aux_masks)
    ):
        return GluedBlockCert(
            certified=False,
            total_bits=base_bits + aux_bits - 2,
            main_count=0,
            extra_count=0,
            total_count=0,
            port_counts=zero_pc,
            glued_masks=(),
            reason="INVALID_INPUT_MASKS",
        )

    if not verify_sperner_masks(base_masks)[0] or not verify_sunflower3_free_masks(base_masks)[0]:
        return GluedBlockCert(
            certified=False,
            total_bits=base_bits + aux_bits - 2,
            main_count=0,
            extra_count=0,
            total_count=0,
            port_counts=zero_pc,
            glued_masks=(),
            reason="BASE_NOT_SPERNER_SF3",
        )
    if not verify_sperner_masks(aux_masks)[0] or not verify_sunflower3_free_masks(aux_masks)[0]:
        return GluedBlockCert(
            certified=False,
            total_bits=base_bits + aux_bits - 2,
            main_count=0,
            extra_count=0,
            total_count=0,
            port_counts=zero_pc,
            glued_masks=(),
            reason="AUX_NOT_SPERNER_SF3",
        )

    for c in extra_masks:
        if not (0 <= c < base_lim) or ((c >> base_port) & 1) != 0:
            return GluedBlockCert(
                certified=False,
                total_bits=base_bits + aux_bits - 2,
                main_count=0,
                extra_count=0,
                total_count=0,
                port_counts=zero_pc,
                glued_masks=(),
                reason="INVALID_EXTRA_MASK",
            )

    shift_aux = base_bits - 1
    total_bits = base_bits + aux_bits - 2
    aux_proj0 = [_project_drop_bit(h, aux_bits, aux_port) for h in aux_masks if ((h >> aux_port) & 1) == 0]
    aux_proj1 = [_project_drop_bit(h, aux_bits, aux_port) for h in aux_masks if ((h >> aux_port) & 1) == 1]

    glued_main: list[int] = []
    for s in base_masks:
        up = _project_drop_bit(s, base_bits, base_port)
        partners = aux_proj0 if ((s >> base_port) & 1) == 1 else aux_proj1
        for hp in partners:
            glued_main.append(up | (hp << shift_aux))

    glued_extra = [_project_drop_bit(c, base_bits, base_port) for c in extra_masks]
    glued_all = glued_main + glued_extra

    if len(glued_all) != len(set(glued_all)):
        return GluedBlockCert(
            certified=False,
            total_bits=total_bits,
            main_count=len(glued_main),
            extra_count=len(glued_extra),
            total_count=len(glued_all),
            port_counts=zero_pc,
            glued_masks=tuple(glued_all),
            reason="DUPLICATE_GLUED_MASK",
        )

    if verify_glued:
        if not verify_sperner_masks(glued_all)[0]:
            return GluedBlockCert(
                certified=False,
                total_bits=total_bits,
                main_count=len(glued_main),
                extra_count=len(glued_extra),
                total_count=len(glued_all),
                port_counts=zero_pc,
                glued_masks=tuple(glued_all),
                reason="GLUED_NOT_SPERNER",
            )
        if not verify_sunflower3_free_masks(glued_all)[0]:
            return GluedBlockCert(
                certified=False,
                total_bits=total_bits,
                main_count=len(glued_main),
                extra_count=len(glued_extra),
                total_count=len(glued_all),
                port_counts=zero_pc,
                glued_masks=tuple(glued_all),
                reason="GLUED_NOT_SF3",
            )

    proj_p0 = chain_port0 - (1 if chain_port0 > base_port else 0)
    proj_p1 = chain_port1 - (1 if chain_port1 > base_port else 0)
    cnt = [[0, 0], [0, 0]]
    for g in glued_all:
        b0 = (g >> proj_p0) & 1
        b1 = (g >> proj_p1) & 1
        cnt[b0][b1] += 1

    return GluedBlockCert(
        certified=True,
        total_bits=total_bits,
        main_count=len(glued_main),
        extra_count=len(glued_extra),
        total_count=len(glued_all),
        port_counts=((cnt[0][0], cnt[0][1]), (cnt[1][0], cnt[1][1])),
        glued_masks=tuple(glued_all),
        reason="CERTIFIED",
    )


# ============================================================================
# 8. Exact Rational LDL^T Sum-of-Squares (SOS) Quadratic Certifier Core
#    (Inspired by `leanprover/sos` `SOS.LDL` & backed by `lean4/ZcvidSosLdlCert.lean`;
#     extended with Positivstellensatz synthesis & Lean export in `zclang/sos_cert.py`)
# ============================================================================


def _exact_to_frac(v: Fraction | int) -> Fraction:
    if isinstance(v, Fraction):
        return v
    if isinstance(v, bool) or not isinstance(v, int):
        raise TypeError(f"expected exact int or Fraction, got {type(v).__name__}")
    return Fraction(v, 1)


def _exact_frac_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division `a / b` without Python's `/` operator."""
    if b == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


@dataclass(frozen=True)
class LdlResult:
    """Exact rational LDL^T factorization: Q = L * diag(D) * L^T with D_i >= 0."""

    n: int
    L: tuple[tuple[Fraction, ...], ...]
    D: tuple[Fraction, ...]


def is_unit_lower_triangular(L: Sequence[Sequence[Fraction | int]]) -> bool:
    """Return True iff `L` is an n x n unit lower-triangular matrix."""
    n = len(L)
    for i in range(n):
        if len(L[i]) != n:
            return False
        for j in range(n):
            val = _exact_to_frac(L[i][j])
            if i == j and val != 1:
                return False
            if j > i and val != 0:
                return False
    return True


def ldl_decompose(Q: Sequence[Sequence[Fraction | int]]) -> LdlResult | None:
    """Exact rational LDL^T decomposition of a symmetric matrix `Q`.

    Returns `LdlResult(n, L, D)` with unit lower-triangular `L` and `D[i] >= 0`
    iff `Q` is symmetric positive semidefinite (PSD); returns `None` otherwise.
    Mirrors `leanprover/sos` (`SOS.LDL.decompose`) with zero floating-point math.
    """
    n = len(Q)
    if n == 0:
        return LdlResult(n=0, L=(), D=())
    mat: list[list[Fraction]] = []
    for i in range(n):
        if len(Q[i]) != n:
            return None
        mat.append([_exact_to_frac(Q[i][j]) for j in range(n)])
    for i in range(n):
        for j in range(i + 1, n):
            if mat[i][j] != mat[j][i]:
                return None

    L: list[list[Fraction]] = [
        [Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(n)]
        for i in range(n)
    ]
    D: list[Fraction] = [Fraction(0, 1)] * n

    for j in range(n):
        s_diag = Fraction(0, 1)
        for k in range(j):
            ljk = L[j][k]
            if ljk != 0 and D[k] != 0:
                s_diag += ljk * ljk * D[k]
        dj = mat[j][j] - s_diag
        if dj < 0:
            return None
        D[j] = dj
        if dj == 0:
            for i in range(j + 1, n):
                s_off = Fraction(0, 1)
                for k in range(j):
                    if L[i][k] != 0 and L[j][k] != 0 and D[k] != 0:
                        s_off += L[i][k] * L[j][k] * D[k]
                if mat[i][j] - s_off != 0:
                    return None
                L[i][j] = Fraction(0, 1)
        else:
            for i in range(j + 1, n):
                s_off = Fraction(0, 1)
                for k in range(j):
                    if L[i][k] != 0 and L[j][k] != 0 and D[k] != 0:
                        s_off += L[i][k] * L[j][k] * D[k]
                L[i][j] = _exact_frac_div(mat[i][j] - s_off, dj)

    return LdlResult(
        n=n,
        L=tuple(tuple(row) for row in L),
        D=tuple(D),
    )


def reconstruct_ldl_matrix(
    L: Sequence[Sequence[Fraction | int]],
    D: Sequence[Fraction | int],
) -> tuple[tuple[Fraction, ...], ...]:
    """Compute exact rational matrix product `L * diag(D) * L^T` in O(n^3)."""
    n = len(D)
    Df = [_exact_to_frac(d) for d in D]
    Lf = [[_exact_to_frac(L[i][j]) for j in range(n)] for i in range(n)]
    out: list[tuple[Fraction, ...]] = []
    for i in range(n):
        row: list[Fraction] = []
        for j in range(n):
            acc = Fraction(0, 1)
            lim = min(i, j) + 1
            for k in range(lim):
                if Df[k] != 0 and Lf[i][k] != 0 and Lf[j][k] != 0:
                    acc += Lf[i][k] * Df[k] * Lf[j][k]
            row.append(acc)
        out.append(tuple(row))
    return tuple(out)


def certify_sos_psd_matrix(
    Q: Sequence[Sequence[Fraction | int]],
) -> tuple[bool, LdlResult | None, str]:
    """Certify positive semidefiniteness of symmetric rational matrix `Q` via exact LDL^T."""
    ldl = ldl_decompose(Q)
    if ldl is None:
        return (False, None, "NOT_PSD_OR_NONSYMMETRIC")
    if not is_unit_lower_triangular(ldl.L) or any(d < 0 for d in ldl.D):
        return (False, None, "INVALID_LDL_FACTOR")
    reconstructed = reconstruct_ldl_matrix(ldl.L, ldl.D)
    n = ldl.n
    for i in range(n):
        for j in range(n):
            if reconstructed[i][j] != _exact_to_frac(Q[i][j]):
                return (False, None, "RECONSTRUCTION_MISMATCH")
    return (True, ldl, "CERTIFIED")
