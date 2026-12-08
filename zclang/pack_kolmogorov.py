"""ZC Ultra-Memory Engine: Automatic `.kkrieger` Kolmogorov Program-Synthesis
Data Compressor (`zc pack`).

Given an exact integer lookup table `values: Sequence[int]`, automatically
synthesizes and evaluates 6 compact pure-integer program families plus sorted
sparse exception tables, picking the strictly smallest byte footprint while
guaranteeing 100% BIT-EXACT reconstruction for EVERY index `0..N-1`:
  1. Constant + sparse exceptions
  2. Affine (`a * x + b`) + sparse exceptions
  3. Piecewise-linear segments (`K` uniform segments) + sparse exceptions
  4. Exact quadratic integer shift (`(c2 * x^2 + c1 * x + c0) >> s`) + sparse exceptions
  5. Symmetry-folded periodic quarter-wave (piecewise-linear & Horner polynomial) + sparse exceptions
  6. Bit-pattern / periodic stride (`table[x % P] + stride * (x // P)`) + sparse exceptions

ZERO-FLOAT INVARIANT:
Strictly pure Python stdlib `int` and `fractions.Fraction` arithmetic.
Zero float literals, zero `float()` conversions, zero `/` operators.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple


_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_I64_SAFE_BOUND = 1 << 61


# ---------------------------------------------------------------------------
# Exact integer & rational utilities (ZERO floats, ZERO `/` operators)
# ---------------------------------------------------------------------------


def _round_fraction_nearest(f: Fraction) -> int:
    """Exact round-half-away-from-zero for `Fraction` using integer math only."""
    num = f.numerator
    den = f.denominator
    if num >= 0:
        return (num + (den >> 1)) // den
    return -((-num + (den >> 1)) // den)


def _frac_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact Fraction division without using `/` operator."""
    if b.numerator == 0:
        raise ZeroDivisionError("division by zero in exact rational solver")
    return a * Fraction(b.denominator, b.numerator)


def _solve_linear_fraction(
    matrix: Sequence[Sequence[Fraction]],
    rhs: Sequence[Fraction],
) -> Optional[List[Fraction]]:
    """Solve `M * x = rhs` in exact `Fraction` arithmetic (Gaussian elimination with partial pivoting)."""
    dim = len(rhs)
    if dim == 0 or len(matrix) != dim:
        return None
    aug: List[List[Fraction]] = [
        [matrix[r][c] for c in range(dim)] + [rhs[r]] for r in range(dim)
    ]

    for col in range(dim):
        piv_row = -1
        best_abs = Fraction(0)
        for r in range(col, dim):
            val = abs(aug[r][col])
            if val > best_abs:
                best_abs = val
                piv_row = r
        if piv_row == -1 or best_abs == 0:
            return None
        if piv_row != col:
            aug[col], aug[piv_row] = aug[piv_row], aug[col]

        piv = aug[col][col]
        inv_piv = Fraction(piv.denominator, piv.numerator)
        for c in range(col, dim + 1):
            aug[col][c] = aug[col][c] * inv_piv

        for r in range(dim):
            if r == col:
                continue
            factor = aug[r][col]
            if factor != 0:
                for c in range(col, dim + 1):
                    aug[r][c] = aug[r][c] - factor * aug[col][c]

    return [aug[r][dim] for r in range(dim)]


def _mode_int(items: Sequence[int]) -> int:
    """Deterministic mode (most frequent integer; tie-break by smallest value)."""
    if not items:
        return 0
    counts = Counter(items)
    best_val = items[0]
    best_cnt = -1
    for val, cnt in counts.items():
        if cnt > best_cnt or (cnt == best_cnt and val < best_val):
            best_cnt = cnt
            best_val = val
    return best_val


def _sample_indices(n: int, max_samples: int = 1024) -> List[int]:
    """Deterministic evenly-spaced sample indices in `0..n-1`."""
    if n <= max_samples:
        return list(range(n))
    step = n // max_samples
    if step < 1:
        step = 1
    return list(range(0, n, step))


def _min_signed_bytes(values: Sequence[int]) -> int:
    """Smallest signed integer byte width in `{1, 2, 4, 8}` holding every value."""
    if not values:
        return 0
    lo = min(values)
    hi = max(values)
    if -128 <= lo and hi <= 127:
        return 1
    if -32768 <= lo and hi <= 32767:
        return 2
    if -(1 << 31) <= lo and hi <= (1 << 31) - 1:
        return 4
    return 8


def _min_index_bytes(n: int) -> int:
    if n <= 256:
        return 1
    if n <= 65536:
        return 2
    return 4


def _c_signed_type(nbytes: int) -> str:
    if nbytes <= 1:
        return "int8_t"
    if nbytes <= 2:
        return "int16_t"
    if nbytes <= 4:
        return "int32_t"
    return "int64_t"


def _c_unsigned_type(nbytes: int) -> str:
    if nbytes <= 1:
        return "uint8_t"
    if nbytes <= 2:
        return "uint16_t"
    if nbytes <= 4:
        return "uint32_t"
    return "uint64_t"


def _c_target_type(elem_bits: int, signed: bool) -> str:
    if elem_bits not in (8, 16, 32, 64):
        raise ValueError(f"elem_bits must be 8, 16, 32, or 64, got {elem_bits}")
    return f"{'int' if signed else 'uint'}{elem_bits}_t"


def _zc_target_type(elem_bits: int, signed: bool) -> str:
    if elem_bits not in (8, 16, 32, 64):
        raise ValueError(f"elem_bits must be 8, 16, 32, or 64, got {elem_bits}")
    return f"{'i' if signed else 'u'}{elem_bits}"


def _infer_elem_format(
    values: Sequence[int],
    elem_bits: Optional[int] = None,
    signed: Optional[bool] = None,
) -> Tuple[int, bool]:
    """Infer or validate `(elem_bits, signed)` for `values`."""
    if not values:
        return (elem_bits if elem_bits is not None else 32, bool(signed))
    lo = min(values)
    hi = max(values)
    eff_signed = (lo < 0) if signed is None else bool(signed)
    if elem_bits is not None:
        if elem_bits not in (8, 16, 32, 64):
            raise ValueError(f"elem_bits must be 8, 16, 32, or 64, got {elem_bits}")
        if eff_signed:
            min_v = -(1 << (elem_bits - 1))
            max_v = (1 << (elem_bits - 1)) - 1
        else:
            min_v = 0
            max_v = (1 << elem_bits) - 1
        if lo < min_v or hi > max_v:
            raise ValueError(
                f"values range [{lo}, {hi}] does not fit in "
                f"{'signed' if eff_signed else 'unsigned'} {elem_bits}-bit integers"
            )
        return elem_bits, eff_signed

    if eff_signed:
        for bits in (8, 16, 32, 64):
            if -(1 << (bits - 1)) <= lo and hi <= (1 << (bits - 1)) - 1:
                return bits, True
    else:
        for bits in (8, 16, 32, 64):
            if 0 <= lo and hi <= (1 << bits) - 1:
                return bits, False
    raise ValueError(f"values range [{lo}, {hi}] exceeds 64-bit integer bounds")


def _next_pow2_shift(x: int) -> Tuple[int, int]:
    """Return `(shift, 1 << shift)` where `1 << shift >= max(1, x)`."""
    s = 0
    v = 1
    while v < x:
        v <<= 1
        s += 1
    return s, v


# ---------------------------------------------------------------------------
# Packed Table Model & Exact Evaluator
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PackedTablePlan:
    """Bit-exact Kolmogorov compressed table representation."""

    family: str
    length: int
    elem_bits: int
    signed: bool
    params: Dict[str, Any]
    exc_indices: Tuple[int, ...]
    exc_residuals: Tuple[int, ...]
    raw_bytes: int
    param_bytes: int
    exception_bytes: int
    total_bytes: int
    exc_idx_bytes: int
    exc_res_bytes: int
    candidates_evaluated: Tuple[Dict[str, Any], ...]

    @property
    def compression_ratio_x100(self) -> int:
        """Exact fixed-point compression ratio scaled by 100 (e.g. 12850 means 128.50x)."""
        denom = max(1, self.total_bytes)
        return (self.raw_bytes * 100) // denom

    @property
    def compression_ratio_floor(self) -> int:
        return self.raw_bytes // max(1, self.total_bytes)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "family": self.family,
            "length": self.length,
            "elem_bits": self.elem_bits,
            "signed": self.signed,
            "raw_bytes": self.raw_bytes,
            "param_bytes": self.param_bytes,
            "exception_bytes": self.exception_bytes,
            "total_bytes": self.total_bytes,
            "exception_count": len(self.exc_indices),
            "compression_ratio_x100": self.compression_ratio_x100,
            "compression_ratio_floor": self.compression_ratio_floor,
            "candidates_evaluated": list(self.candidates_evaluated),
        }

    def format_human(self) -> str:
        rx = self.compression_ratio_x100
        whole = rx // 100
        frac = rx % 100
        return (
            f"zc pack: family=`{self.family}` N={self.length} "
            f"raw={self.raw_bytes} B -> packed={self.total_bytes} B "
            f"(params={self.param_bytes} B, exceptions={len(self.exc_indices)} [{self.exception_bytes} B], "
            f"ratio={whole}.{frac:02d}x, bit_exact=100%)"
        )


def _quarter_fold(x: int, q: int, mode: int) -> Tuple[int, int]:
    """Fold `x in [0, 4*q)` into `(u in [0, q], sign in {-1, +1})`."""
    h = q << 1
    t = h + q
    if mode == 0:  # sine_odd
        if x < q:
            return x, 1
        if x < h:
            return h - x, 1
        if x < t:
            return x - h, -1
        return (q << 2) - x, -1
    if mode == 1:  # cosine_even
        if x < q:
            return q - x, 1
        if x < h:
            return x - q, -1
        if x < t:
            return t - x, -1
        return x - t, 1
    # mode == 2: even_mirror (sign always +1)
    if x < q:
        return x, 1
    if x < h:
        return h - x, 1
    if x < t:
        return x - h, 1
    return (q << 2) - x, 1


def predict_value(family: str, params: Mapping[str, Any], idx: int) -> int:
    """Evaluate the exact integer predictor for `family` at `idx`."""
    if family == "constant":
        return int(params["c0"])
    if family == "affine":
        return int(params["a"]) * idx + int(params["b"])
    if family == "piecewise_linear":
        seg_shift = int(params["seg_shift"])
        seg_mask = (1 << seg_shift) - 1
        s = idx >> seg_shift
        local = idx & seg_mask
        slope_shift = int(params["slope_shift"])
        round_bias = int(params["round_bias"])
        base = params["bases"][s]
        slope = params["slopes"][s]
        if slope_shift == 0:
            return base + slope * local
        return base + ((slope * local + round_bias) >> slope_shift)
    if family == "quadratic_shift":
        c2 = int(params["c2"])
        c1 = int(params["c1"])
        c0 = int(params["c0"])
        shift = int(params["shift"])
        acc = c2 * idx * idx + c1 * idx + c0
        return acc if shift == 0 else (acc >> shift)
    if family == "quarter_wave_pwl":
        q = int(params["q"])
        mode = int(params["sym_mode"])
        mid = int(params["mid"])
        peak = int(params["peak"])
        u, sign = _quarter_fold(idx, q, mode)
        if u == q:
            mag = peak
        else:
            seg_shift = int(params["seg_shift"])
            seg_mask = (1 << seg_shift) - 1
            s = u >> seg_shift
            local = u & seg_mask
            slope_shift = int(params["slope_shift"])
            round_bias = int(params["round_bias"])
            base = params["bases"][s]
            slope = params["slopes"][s]
            if slope_shift == 0:
                mag = base + slope * local
            else:
                mag = base + ((slope * local + round_bias) >> slope_shift)
        return mid + sign * mag
    if family == "quarter_wave_odd_poly":
        q = int(params["q"])
        mode = int(params["sym_mode"])
        mid = int(params["mid"])
        peak = int(params["peak"])
        u, sign = _quarter_fold(idx, q, mode)
        if u == q:
            mag = peak
        else:
            u_shift = int(params["u_shift"])
            step_shift = int(params["step_shift"])
            step_bias = int(params["step_bias"])
            out_shift = int(params["out_shift"])
            out_bias = int(params["out_bias"])
            a1 = int(params["a1"])
            a3 = int(params["a3"])
            a5 = int(params["a5"])
            a7 = int(params["a7"])
            a9 = int(params["a9"])
            u2 = (u * u) >> u_shift
            acc = a7 + ((a9 * u2 + step_bias) >> step_shift)
            acc = a5 + ((acc * u2 + step_bias) >> step_shift)
            acc = a3 + ((acc * u2 + step_bias) >> step_shift)
            acc = a1 + ((acc * u2 + step_bias) >> step_shift)
            mag = (u * acc + out_bias) >> out_shift
        return mid + sign * mag
    if family == "periodic_stride":
        period = int(params["period"])
        stride = int(params["stride"])
        table = params["table"]
        return table[idx % period] + stride * (idx // period)
    raise ValueError(f"unknown packed table family `{family}`")


def reconstruct_value(plan: PackedTablePlan, idx: int) -> int:
    """Reconstruct exact value at `idx` using `plan` (predictor + binary-searched exception)."""
    val = predict_value(plan.family, plan.params, idx)
    lo = 0
    hi = len(plan.exc_indices)
    while lo < hi:
        mid = lo + ((hi - lo) >> 1)
        k = plan.exc_indices[mid]
        if k < idx:
            lo = mid + 1
        elif k > idx:
            hi = mid
        else:
            return val + plan.exc_residuals[mid]
    return val


def verify_packed_table(plan: PackedTablePlan, values: Sequence[int]) -> bool:
    """Independently verify 100% bit-exact reconstruction for EVERY index `0..N-1`."""
    if len(values) != plan.length:
        return False
    # Fast linear scan over sorted exceptions in O(N) while verifying every index
    exc_i = 0
    n_exc = len(plan.exc_indices)
    for idx, expected in enumerate(values):
        pred = predict_value(plan.family, plan.params, idx)
        if exc_i < n_exc and plan.exc_indices[exc_i] == idx:
            pred += plan.exc_residuals[exc_i]
            exc_i += 1
        if pred != expected:
            return False
    return exc_i == n_exc


# ---------------------------------------------------------------------------
# Candidate Evaluation & Family Fitters (ZERO floats, ZERO `/` operators)
# ---------------------------------------------------------------------------


@dataclass
class _Candidate:
    family: str
    params: Dict[str, Any]
    param_bytes: int
    exc_indices: Tuple[int, ...]
    exc_residuals: Tuple[int, ...]
    exc_idx_bytes: int
    exc_res_bytes: int
    exception_bytes: int
    total_bytes: int


def _evaluate_candidate(
    family: str,
    params: Dict[str, Any],
    param_bytes: int,
    values: Sequence[int],
    best_total: int,
) -> Optional[_Candidate]:
    """Scan `values`, collect exact exceptions, and abort early if total bytes >= `best_total`."""
    n = len(values)
    idx_bytes = _min_index_bytes(n)
    if param_bytes >= best_total:
        return None
    # Optimistic minimum per-exception cost is (idx_bytes + 1)
    max_exc_opt = (best_total - param_bytes - 1) // (idx_bytes + 1)
    exc_idx: List[int] = []
    exc_res: List[int] = []

    for x in range(n):
        pred = predict_value(family, params, x)
        diff = values[x] - pred
        if diff != 0:
            exc_idx.append(x)
            exc_res.append(diff)
            if len(exc_idx) > max_exc_opt:
                return None

    res_bytes = _min_signed_bytes(exc_res) if exc_res else 0
    exc_bytes = len(exc_idx) * (idx_bytes + res_bytes) if exc_idx else 0
    total = param_bytes + exc_bytes
    if total >= best_total:
        return None

    return _Candidate(
        family=family,
        params=params,
        param_bytes=param_bytes,
        exc_indices=tuple(exc_idx),
        exc_residuals=tuple(exc_res),
        exc_idx_bytes=idx_bytes if exc_idx else 0,
        exc_res_bytes=res_bytes,
        exception_bytes=exc_bytes,
        total_bytes=total,
    )


def _fit_constant(values: Sequence[int], elem_bytes: int) -> Tuple[Dict[str, Any], int]:
    samples = [values[i] for i in _sample_indices(len(values), 2048)]
    c0 = _mode_int(samples)
    return {"c0": c0}, max(4, elem_bytes)


def _fit_affine(values: Sequence[int]) -> List[Tuple[Dict[str, Any], int]]:
    n = len(values)
    if n < 2:
        return [({"a": 0, "b": values[0] if n == 1 else 0}, 16)]
    idxs = _sample_indices(n - 1, 1024)
    diffs = [values[i + 1] - values[i] for i in idxs]
    a_mode = _mode_int(diffs)
    b_samples = [values[i] - a_mode * i for i in idxs]
    b_mode = _mode_int(b_samples)
    out: List[Tuple[Dict[str, Any], int]] = [({"a": a_mode, "b": b_mode}, 16)]

    # Endpoint slope fallback if mode differs
    a_end = (values[n - 1] - values[0]) // (n - 1)
    if a_end != a_mode:
        b_end = _mode_int([values[i] - a_end * i for i in idxs])
        out.append(({"a": a_end, "b": b_end}, 16))
    return out


def _fit_pwl_segment(
    seg_vals: Sequence[int],
    slope_shift: int,
) -> Tuple[int, int]:
    """Fit exact integer `(base, slope)` on a single segment."""
    m = len(seg_vals)
    if m == 0:
        return 0, 0
    if m == 1:
        return seg_vals[0], 0

    if slope_shift == 0:
        # Mode of adjacent differences is robust to sparse exceptions!
        step = max(1, (m - 1) // 64)
        diffs = [seg_vals[i + 1] - seg_vals[i] for i in range(0, m - 1, step)]
        slope = _mode_int(diffs)
        base_cands = [seg_vals[i] - slope * i for i in range(0, m, step)]
        base = _mode_int(base_cands)
        return base, slope

    # Fixed-point fractional slope with rounding bias `1 << (slope_shift - 1)`
    round_bias = 1 << (slope_shift - 1)
    dv = seg_vals[m - 1] - seg_vals[0]
    slope = _round_fraction_nearest(Fraction(dv << slope_shift, m - 1))
    # Estimate optimal integer base via median/mode of residual
    step = max(1, m // 32)
    res = [
        seg_vals[i] - ((slope * i + round_bias) >> slope_shift)
        for i in range(0, m, step)
    ]
    base = _mode_int(res)
    return base, slope


def _fit_piecewise_linear(values: Sequence[int]) -> List[Tuple[Dict[str, Any], int]]:
    n = len(values)
    out: List[Tuple[Dict[str, Any], int]] = []
    for k_req in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        if k_req > n:
            continue
        raw_seg_len = (n + k_req - 1) // k_req
        seg_shift, seg_len = _next_pow2_shift(raw_seg_len)
        num_segs = (n + seg_len - 1) // seg_len
        if num_segs > 256:
            continue
        for slope_shift in (0, 16):
            if slope_shift > 0 and seg_len <= 1:
                continue
            bases: List[int] = []
            slopes: List[int] = []
            for s in range(num_segs):
                start = s * seg_len
                end = min(n, start + seg_len)
                b, sl = _fit_pwl_segment(values[start:end], slope_shift)
                bases.append(b)
                slopes.append(sl)
            base_bytes = max(2, _min_signed_bytes(bases))
            slope_bytes = max(2, _min_signed_bytes(slopes))
            pbytes = num_segs * (base_bytes + slope_bytes) + 16
            round_bias = (1 << (slope_shift - 1)) if slope_shift > 0 else 0
            out.append(
                (
                    {
                        "num_segs": num_segs,
                        "seg_shift": seg_shift,
                        "slope_shift": slope_shift,
                        "round_bias": round_bias,
                        "bases": tuple(bases),
                        "slopes": tuple(slopes),
                        "base_bytes": base_bytes,
                        "slope_bytes": slope_bytes,
                    },
                    pbytes,
                )
            )
    return out


def _quad_fits_i64(c2: int, c1: int, c0: int, max_x: int) -> bool:
    bound = abs(c2) * max_x * max_x + abs(c1) * max_x + abs(c0)
    return bound < _I64_SAFE_BOUND


def _fit_quadratic_shift(values: Sequence[int]) -> List[Tuple[Dict[str, Any], int]]:
    n = len(values)
    if n < 3:
        return []
    out: List[Tuple[Dict[str, Any], int]] = []
    seen_keys: set[Tuple[int, int, int, int]] = set()
    max_x = n - 1

    # Exact finite-difference fit for shift == 0 (immune to sparse exceptions!)
    idxs = _sample_indices(n - 2, 512)
    d2s = [values[i + 2] - 2 * values[i + 1] + values[i] for i in idxs]
    d2_mode = _mode_int(d2s)
    if d2_mode % 2 == 0:
        c2_fd = d2_mode // 2
        c1_cands = [values[i + 1] - values[i] - c2_fd * (2 * i + 1) for i in idxs]
        c1_fd = _mode_int(c1_cands)
        c0_cands = [values[i] - c2_fd * i * i - c1_fd * i for i in idxs]
        c0_fd = _mode_int(c0_cands)
        if _quad_fits_i64(c2_fd, c1_fd, c0_fd, max_x):
            key = (c2_fd, c1_fd, c0_fd, 0)
            seen_keys.add(key)
            out.append(({"c2": c2_fd, "c1": c1_fd, "c0": c0_fd, "shift": 0}, 28))

    # Exact rational 3-point Vandermonde interpolation for shifts in (0, 4, 8, 12, 16, 20, 24)
    triples = [
        (0, n // 2, n - 1),
        (n // 4, n // 2, (3 * n) // 4),
    ]
    for x0, x1, x2 in triples:
        if not (0 <= x0 < x1 < x2 < n):
            continue
        mat = [
            [Fraction(x0 * x0), Fraction(x0), Fraction(1)],
            [Fraction(x1 * x1), Fraction(x1), Fraction(1)],
            [Fraction(x2 * x2), Fraction(x2), Fraction(1)],
        ]
        rhs = [Fraction(values[x0]), Fraction(values[x1]), Fraction(values[x2])]
        sol = _solve_linear_fraction(mat, rhs)
        if sol is None:
            continue
        fc2, fc1, fc0 = sol
        for shift in (0, 4, 8, 12, 16, 20, 24):
            scale = 1 << shift
            c2 = _round_fraction_nearest(fc2 * scale)
            c1 = _round_fraction_nearest(fc1 * scale)
            c0_base = _round_fraction_nearest(fc0 * scale)
            for bias in (0, (1 << (shift - 1)) if shift > 0 else 0):
                c0 = c0_base + bias
                if not _quad_fits_i64(c2, c1, c0, max_x):
                    continue
                key = (c2, c1, c0, shift)
                if key not in seen_keys:
                    seen_keys.add(key)
                    out.append(({"c2": c2, "c1": c1, "c0": c0, "shift": shift}, 28))
    return out


def _fit_quarter_wave(values: Sequence[int]) -> List[Tuple[str, Dict[str, Any], int]]:
    """Fit symmetry-folded quarter-wave PWL AND quarter-wave odd Horner polynomial."""
    n = len(values)
    if n < 8 or (n % 4) != 0:
        return []
    q = n // 4
    h = n // 2
    t3 = h + q
    out: List[Tuple[str, Dict[str, Any], int]] = []

    # Quick symmetry probe on 32 evenly-spaced offsets to pick matching symmetry modes
    probe_us = [max(1, (i * (q - 1)) // 31) for i in range(32)] if q > 1 else [0]
    mode_candidates: List[Tuple[int, int, int, List[int]]] = []

    # Mode 0: sine_odd (`mid = (v[0] + v[2Q]) // 2`)
    mid0 = (values[0] + values[h]) // 2
    err0 = 0
    for u in probe_us:
        p0 = values[u] - mid0
        p1 = values[h - u] - mid0
        p2 = mid0 - values[h + u]
        p3 = mid0 - values[n - u]
        if abs(p0 - p1) > 4 or abs(p0 - p2) > 4 or abs(p0 - p3) > 4:
            err0 += 1
    if err0 <= 4:
        q_vals0 = [values[u] - mid0 for u in range(q)]
        peak0 = values[q] - mid0
        mode_candidates.append((0, mid0, peak0, q_vals0))

    # Mode 1: cosine_even (`mid = (v[Q] + v[3Q]) // 2`)
    mid1 = (values[q] + values[t3]) // 2
    err1 = 0
    for u in probe_us:
        p0 = values[q - u] - mid1
        p1 = mid1 - values[q + u]
        p2 = mid1 - values[t3 - u]
        p3 = values[t3 + u] - mid1
        if abs(p0 - p1) > 4 or abs(p0 - p2) > 4 or abs(p0 - p3) > 4:
            err1 += 1
    if err1 <= 4:
        q_vals1 = [values[q - u] - mid1 for u in range(q)]
        peak1 = values[0] - mid1
        mode_candidates.append((1, mid1, peak1, q_vals1))

    # Mode 2: even_mirror (`mid = values[0]`)
    mid2 = values[0]
    err2 = 0
    for u in probe_us:
        p0 = values[u] - mid2
        p1 = values[h - u] - mid2
        p2 = values[h + u] - mid2
        p3 = values[n - u] - mid2
        if abs(p0 - p1) > 4 or abs(p0 - p2) > 4 or abs(p0 - p3) > 4:
            err2 += 1
    if err2 <= 4:
        q_vals2 = [values[u] - mid2 for u in range(q)]
        peak2 = values[q] - mid2
        mode_candidates.append((2, mid2, peak2, q_vals2))

    for sym_mode, mid, peak, q_vals in mode_candidates:
        # 5A. Quarter-wave piecewise-linear (`K` segments over `0..Q-1`)
        for k_req in (1, 2, 4, 8, 16, 32, 64, 128):
            if k_req > q:
                continue
            raw_seg_len = (q + k_req - 1) // k_req
            seg_shift, seg_len = _next_pow2_shift(raw_seg_len)
            num_segs = (q + seg_len - 1) // seg_len
            if num_segs > 128:
                continue
            for slope_shift in (0, 16):
                if slope_shift > 0 and seg_len <= 1:
                    continue
                bases: List[int] = []
                slopes: List[int] = []
                for s in range(num_segs):
                    start = s * seg_len
                    end = min(q, start + seg_len)
                    b, sl = _fit_pwl_segment(q_vals[start:end], slope_shift)
                    bases.append(b)
                    slopes.append(sl)
                base_bytes = max(2, _min_signed_bytes(bases))
                slope_bytes = max(2, _min_signed_bytes(slopes))
                pbytes = num_segs * (base_bytes + slope_bytes) + 24
                round_bias = (1 << (slope_shift - 1)) if slope_shift > 0 else 0
                out.append(
                    (
                        "quarter_wave_pwl",
                        {
                            "q": q,
                            "sym_mode": sym_mode,
                            "mid": mid,
                            "peak": peak,
                            "num_segs": num_segs,
                            "seg_shift": seg_shift,
                            "slope_shift": slope_shift,
                            "round_bias": round_bias,
                            "bases": tuple(bases),
                            "slopes": tuple(slopes),
                            "base_bytes": base_bytes,
                            "slope_bytes": slope_bytes,
                        },
                        pbytes,
                    )
                )

        # 5B. Quarter-wave exact-integer-moment LSQ Horner odd polynomial
        # `f(u) ≈ u * (a1 + u2*(a3 + u2*(a5 + u2*(a7 + u2*a9))))` (ZERO floats!)
        if q >= 8 and abs(q_vals[0]) <= 2:
            deg_terms = 5
            s_mom = [0] * (4 * deg_terms)
            y_mom = [0] * (2 * deg_terms)
            for u in range(1, q + 1):
                yv = peak if u == q else q_vals[u]
                u2_int = u * u
                pw = u
                for k_i in range(deg_terms):
                    y_mom[2 * k_i + 1] += yv * pw
                    pw *= u2_int
                pw2 = u2_int
                for m_i in range(1, 2 * deg_terms):
                    s_mom[2 * m_i] += pw2
                    pw2 *= u2_int

            q_pows = [1] * (4 * deg_terms)
            for p_i in range(1, 4 * deg_terms):
                q_pows[p_i] = q_pows[p_i - 1] * q

            ata = [
                [Fraction(s_mom[2 * (r + c + 1)], q_pows[2 * (r + c + 1)]) for c in range(deg_terms)]
                for r in range(deg_terms)
            ]
            aty = [Fraction(y_mom[2 * r + 1], q_pows[2 * r + 1]) for r in range(deg_terms)]
            sol_p = _solve_linear_fraction(ata, aty)
            if sol_p is not None:
                q2_bits = (q * q).bit_length()
                u_shift = max(0, q2_bits - 29)
                step_shift = max(16, min(28, q2_bits - u_shift - 1))
                step_bias = 1 << (step_shift - 1)
                alpha = Fraction(1 << (u_shift + step_shift), q * q)
                for out_shift in (28, 24, 20):
                    base_scale = Fraction(1 << out_shift, q)
                    coeffs: List[int] = []
                    al_pow = Fraction(1)
                    for c_val in sol_p:
                        coeffs.append(_round_fraction_nearest(c_val * base_scale * al_pow))
                        al_pow = al_pow * alpha
                    a1, a3, a5, a7, a9 = coeffs

                    # Verify strict `int64_t` overflow safety across worst-case `u = q`
                    u2_max = (q * q) >> u_shift
                    m9 = abs(a9) * u2_max + step_bias
                    m7_acc = abs(a7) + (m9 >> step_shift) + 1
                    m7 = m7_acc * u2_max + step_bias
                    m5_acc = abs(a5) + (m7 >> step_shift) + 1
                    m5 = m5_acc * u2_max + step_bias
                    m3_acc = abs(a3) + (m5 >> step_shift) + 1
                    m3 = m3_acc * u2_max + step_bias
                    m1_acc = abs(a1) + (m3 >> step_shift) + 1
                    m_out = q * m1_acc + (1 << out_shift)
                    if max(m9, m7, m5, m3, m_out) < _I64_SAFE_BOUND:
                        out.append(
                            (
                                "quarter_wave_odd_poly",
                                {
                                    "q": q,
                                    "sym_mode": sym_mode,
                                    "mid": mid,
                                    "peak": peak,
                                    "u_shift": u_shift,
                                    "step_shift": step_shift,
                                    "step_bias": step_bias,
                                    "out_shift": out_shift,
                                    "out_bias": 1 << (out_shift - 1),
                                    "a1": a1,
                                    "a3": a3,
                                    "a5": a5,
                                    "a7": a7,
                                    "a9": a9,
                                },
                                72,
                            )
                        )
    return out


def _fit_periodic_stride(values: Sequence[int]) -> List[Tuple[Dict[str, Any], int]]:
    n = len(values)
    out: List[Tuple[Dict[str, Any], int]] = []
    periods = (2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128, 192, 256)
    for p in periods:
        if p >= n:
            continue
        # Sample stride `values[x + p] - values[x]`
        max_x = n - p
        step = max(1, max_x // 256)
        stride_cands = [values[x + p] - values[x] for x in range(0, max_x, step)]
        stride = _mode_int(stride_cands)

        # Quick mismatch screen on sample before building full table
        table: List[int] = []
        for r in range(p):
            reps = range(r, n, p)
            if len(reps) > 64:
                rep_step = max(1, len(reps) // 64)
                s_vals = [values[r + k * p] - stride * k for k in range(0, len(reps), rep_step)]
            else:
                s_vals = [values[r + k * p] - stride * k for k in range(len(reps))]
            table.append(_mode_int(s_vals))

        # Quick check on 128 sample points to reject obviously non-periodic P fast
        check_idxs = _sample_indices(n, 128)
        mismatches = 0
        for cx in check_idxs:
            if table[cx % p] + stride * (cx // p) != values[cx]:
                mismatches += 1
        if mismatches > 32:
            continue

        tbl_bytes = max(1, _min_signed_bytes(table))
        pbytes = p * tbl_bytes + 16
        out.append(
            (
                {
                    "period": p,
                    "stride": stride,
                    "table": tuple(table),
                    "table_elem_bytes": tbl_bytes,
                },
                pbytes,
            )
        )
    return out


def pack_table(
    values: Sequence[int],
    *,
    elem_bits: Optional[int] = None,
    signed: Optional[bool] = None,
) -> PackedTablePlan:
    """Synthesize the smallest 100% bit-exact integer program + sorted exception table for `values`."""
    vals = [int(v) for v in values]
    n = len(vals)
    eff_bits, eff_signed = _infer_elem_format(vals, elem_bits=elem_bits, signed=signed)
    elem_bytes = eff_bits // 8
    raw_bytes = n * elem_bytes

    if n == 0:
        return PackedTablePlan(
            family="constant",
            length=0,
            elem_bits=eff_bits,
            signed=eff_signed,
            params={"c0": 0},
            exc_indices=(),
            exc_residuals=(),
            raw_bytes=0,
            param_bytes=0,
            exception_bytes=0,
            total_bytes=0,
            exc_idx_bytes=0,
            exc_res_bytes=0,
            candidates_evaluated=(),
        )

    best: Optional[_Candidate] = None
    best_total = raw_bytes + 1024 * 1024
    family_best: Dict[str, int] = {}

    def _try(family: str, params: Dict[str, Any], pbytes: int) -> None:
        nonlocal best, best_total
        cand = _evaluate_candidate(family, params, pbytes, vals, best_total)
        if cand is not None:
            prev_fb = family_best.get(family)
            if prev_fb is None or cand.total_bytes < prev_fb:
                family_best[family] = cand.total_bytes
            if best is None or cand.total_bytes < best.total_bytes:
                best = cand
                best_total = cand.total_bytes

    # 1. Constant + sparse
    c_params, c_bytes = _fit_constant(vals, elem_bytes)
    _try("constant", c_params, c_bytes)

    # 2. Affine `a * x + b` + sparse
    for af_params, af_bytes in _fit_affine(vals):
        _try("affine", af_params, af_bytes)

    # 3. Quadratic integer shift `(c2 * x^2 + c1 * x + c0) >> s` + sparse
    for q_params, q_bytes in _fit_quadratic_shift(vals):
        _try("quadratic_shift", q_params, q_bytes)

    # 4. Quarter-wave symmetry (PWL + Horner odd polynomial) + sparse
    for qw_family, qw_params, qw_bytes in _fit_quarter_wave(vals):
        _try(qw_family, qw_params, qw_bytes)

    # 5. Piecewise-linear segments + sparse
    for pwl_params, pwl_bytes in _fit_piecewise_linear(vals):
        _try("piecewise_linear", pwl_params, pwl_bytes)

    # 6. Periodic stride `table[x % P] + stride * (x // P)` + sparse
    for ps_params, ps_bytes in _fit_periodic_stride(vals):
        _try("periodic_stride", ps_params, ps_bytes)

    assert best is not None, "constant candidate must always succeed"

    evaluated_summary = tuple(
        {"family": fam, "best_bytes": sz} for fam, sz in sorted(family_best.items())
    )
    plan = PackedTablePlan(
        family=best.family,
        length=n,
        elem_bits=eff_bits,
        signed=eff_signed,
        params=best.params,
        exc_indices=best.exc_indices,
        exc_residuals=best.exc_residuals,
        raw_bytes=raw_bytes,
        param_bytes=best.param_bytes,
        exception_bytes=best.exception_bytes,
        total_bytes=best.total_bytes,
        exc_idx_bytes=best.exc_idx_bytes,
        exc_res_bytes=best.exc_res_bytes,
        candidates_evaluated=evaluated_summary,
    )

    if not verify_packed_table(plan, vals):
        raise RuntimeError("internal error: packed table failed 100% bit-exact verification")
    return plan


# ---------------------------------------------------------------------------
# Standalone Strict ISO C11 Emitter (`emit_packed_table_c11`)
# ---------------------------------------------------------------------------


def _format_c_array_body(values: Sequence[int], suffix: str = "", per_line: int = 12) -> List[str]:
    lines: List[str] = []
    for i in range(0, len(values), per_line):
        chunk = ", ".join(f"{v}{suffix}" for v in values[i : i + per_line])
        lines.append(f"    {chunk},")
    return lines


def emit_packed_table_c11(plan: PackedTablePlan, name: str = "lut") -> str:
    """Emit standalone zero-`malloc`, zero-`float`, strict ISO C11 `-O3 -Wpedantic` + UBSan header."""
    if not _IDENT_RE.match(name):
        raise ValueError(f"invalid C identifier `{name}`")
    upper = name.upper()
    guard = f"ZC_PACKED_{upper}_H"
    ret_type = _c_target_type(plan.elem_bits, plan.signed)
    p = plan.params

    lines: List[str] = [
        f"/* Auto-generated by ZC `.kkrieger` Kolmogorov Compressor (`zc pack`).",
        f" * Family: {plan.family} | Length: {plan.length} | Raw: {plan.raw_bytes} B -> Packed: {plan.total_bytes} B",
        f" * Bit-exact verified across all {plan.length} entries; zero malloc, zero float.",
        f" */",
        f"#ifndef {guard}",
        f"#define {guard}",
        "",
        "#include <stdint.h>",
        "#include <stddef.h>",
        "",
        "#ifndef ZC_PACK_HELPERS_DEFINED",
        "#define ZC_PACK_HELPERS_DEFINED",
        "static inline int64_t zc_pack_rshift_floor(int64_t v, uint32_t sh) {",
        "    if (sh == 0U) {",
        "        return v;",
        "    }",
        "    if (v >= 0) {",
        "        return (int64_t)((uint64_t)v >> sh);",
        "    }",
        "    uint64_t mag = (uint64_t)(-(v + 1)) + 1ULL;",
        "    uint64_t q = (mag + ((1ULL << sh) - 1ULL)) >> sh;",
        "    return -(int64_t)q;",
        "}",
        "#endif /* ZC_PACK_HELPERS_DEFINED */",
        "",
        f"#define {upper}_LEN {plan.length}U",
        f"#define {upper}_RAW_BYTES {plan.raw_bytes}U",
        f"#define {upper}_PACKED_BYTES {plan.total_bytes}U",
        f"#define {upper}_EXCEPTION_COUNT {len(plan.exc_indices)}U",
        "",
    ]

    # Emit family static constant tables (if any)
    if plan.family in ("piecewise_linear", "quarter_wave_pwl"):
        b_type = _c_signed_type(int(p["base_bytes"]))
        s_type = _c_signed_type(int(p["slope_bytes"]))
        b_suf = "LL" if b_type == "int64_t" else ""
        s_suf = "LL" if s_type == "int64_t" else ""
        lines.append(f"static const {b_type} {name}_bases[{len(p['bases'])}] = {{")
        lines.extend(_format_c_array_body(p["bases"], suffix=b_suf))
        lines.append("};")
        lines.append(f"static const {s_type} {name}_slopes[{len(p['slopes'])}] = {{")
        lines.extend(_format_c_array_body(p["slopes"], suffix=s_suf))
        lines.append("};")
        lines.append("")
    elif plan.family == "periodic_stride":
        t_type = _c_signed_type(int(p["table_elem_bytes"]))
        t_suf = "LL" if t_type == "int64_t" else ""
        lines.append(f"static const {t_type} {name}_period_tbl[{len(p['table'])}] = {{")
        lines.extend(_format_c_array_body(p["table"], suffix=t_suf))
        lines.append("};")
        lines.append("")

    # Emit sorted sparse exception table if non-empty
    if plan.exc_indices:
        idx_t = _c_unsigned_type(plan.exc_idx_bytes)
        res_t = _c_signed_type(plan.exc_res_bytes)
        res_suf = "LL" if res_t == "int64_t" else ""
        lines.append(f"static const {idx_t} {name}_exc_idx[{len(plan.exc_indices)}] = {{")
        lines.extend(_format_c_array_body(plan.exc_indices, suffix="U"))
        lines.append("};")
        lines.append(f"static const {res_t} {name}_exc_res[{len(plan.exc_residuals)}] = {{")
        lines.extend(_format_c_array_body(plan.exc_residuals, suffix=res_suf))
        lines.append("};")
        lines.append("")

    # Emit `static inline <ret_type> <name>_get(uint32_t idx)`
    lines.append(f"static inline {ret_type} {name}_get(uint32_t idx) {{")
    lines.append("    int64_t val = 0;")

    if plan.family == "constant":
        lines.append("    (void)idx;")
        lines.append(f"    val = {int(p['c0'])}LL;")
    elif plan.family == "affine":
        lines.append(f"    val = {int(p['a'])}LL * (int64_t)idx + {int(p['b'])}LL;")
    elif plan.family == "piecewise_linear":
        seg_shift = int(p["seg_shift"])
        seg_mask = (1 << seg_shift) - 1
        slope_shift = int(p["slope_shift"])
        round_bias = int(p["round_bias"])
        lines.append(f"    uint32_t seg = idx >> {seg_shift}U;")
        lines.append(f"    int64_t local = (int64_t)(idx & {seg_mask}U);")
        if slope_shift == 0:
            lines.append(
                f"    val = (int64_t){name}_bases[seg] + (int64_t){name}_slopes[seg] * local;"
            )
        else:
            lines.append(
                f"    val = (int64_t){name}_bases[seg] + zc_pack_rshift_floor("
                f"(int64_t){name}_slopes[seg] * local + {round_bias}LL, {slope_shift}U);"
            )
    elif plan.family == "quadratic_shift":
        c2 = int(p["c2"])
        c1 = int(p["c1"])
        c0 = int(p["c0"])
        shift = int(p["shift"])
        lines.append("    int64_t x = (int64_t)idx;")
        lines.append(f"    int64_t acc = ({c2}LL * x * x) + ({c1}LL * x) + {c0}LL;")
        if shift == 0:
            lines.append("    val = acc;")
        else:
            lines.append(f"    val = zc_pack_rshift_floor(acc, {shift}U);")
    elif plan.family in ("quarter_wave_pwl", "quarter_wave_odd_poly"):
        q = int(p["q"])
        h = q << 1
        t3 = h + q
        n4 = q << 2
        mode = int(p["sym_mode"])
        mid = int(p["mid"])
        peak = int(p["peak"])
        lines.append("    uint32_t u = 0U;")
        lines.append("    int64_t sign = 1LL;")
        if mode == 0:
            lines.extend(
                [
                    f"    if (idx < {q}U) {{ u = idx; sign = 1LL; }}",
                    f"    else if (idx < {h}U) {{ u = {h}U - idx; sign = 1LL; }}",
                    f"    else if (idx < {t3}U) {{ u = idx - {h}U; sign = -1LL; }}",
                    f"    else {{ u = {n4}U - idx; sign = -1LL; }}",
                ]
            )
        elif mode == 1:
            lines.extend(
                [
                    f"    if (idx < {q}U) {{ u = {q}U - idx; sign = 1LL; }}",
                    f"    else if (idx < {h}U) {{ u = idx - {q}U; sign = -1LL; }}",
                    f"    else if (idx < {t3}U) {{ u = {t3}U - idx; sign = -1LL; }}",
                    f"    else {{ u = idx - {t3}U; sign = 1LL; }}",
                ]
            )
        else:
            lines.extend(
                [
                    f"    if (idx < {q}U) {{ u = idx; }}",
                    f"    else if (idx < {h}U) {{ u = {h}U - idx; }}",
                    f"    else if (idx < {t3}U) {{ u = idx - {h}U; }}",
                    f"    else {{ u = {n4}U - idx; }}",
                ]
            )
        lines.append("    int64_t mag = 0LL;")
        lines.append(f"    if (u == {q}U) {{")
        lines.append(f"        mag = {peak}LL;")
        lines.append("    } else {")
        if plan.family == "quarter_wave_pwl":
            seg_shift = int(p["seg_shift"])
            seg_mask = (1 << seg_shift) - 1
            slope_shift = int(p["slope_shift"])
            round_bias = int(p["round_bias"])
            lines.append(f"        uint32_t seg = u >> {seg_shift}U;")
            lines.append(f"        int64_t local = (int64_t)(u & {seg_mask}U);")
            if slope_shift == 0:
                lines.append(
                    f"        mag = (int64_t){name}_bases[seg] + (int64_t){name}_slopes[seg] * local;"
                )
            else:
                lines.append(
                    f"        mag = (int64_t){name}_bases[seg] + zc_pack_rshift_floor("
                    f"(int64_t){name}_slopes[seg] * local + {round_bias}LL, {slope_shift}U);"
                )
        else:
            u_shift = int(p["u_shift"])
            step_shift = int(p["step_shift"])
            step_bias = int(p["step_bias"])
            out_shift = int(p["out_shift"])
            out_bias = int(p["out_bias"])
            lines.append("        int64_t ui = (int64_t)u;")
            lines.append(f"        int64_t u2 = zc_pack_rshift_floor(ui * ui, {u_shift}U);")
            lines.append(
                f"        int64_t acc = {int(p['a7'])}LL + zc_pack_rshift_floor({int(p['a9'])}LL * u2 + {step_bias}LL, {step_shift}U);"
            )
            lines.append(
                f"        acc = {int(p['a5'])}LL + zc_pack_rshift_floor(acc * u2 + {step_bias}LL, {step_shift}U);"
            )
            lines.append(
                f"        acc = {int(p['a3'])}LL + zc_pack_rshift_floor(acc * u2 + {step_bias}LL, {step_shift}U);"
            )
            lines.append(
                f"        acc = {int(p['a1'])}LL + zc_pack_rshift_floor(acc * u2 + {step_bias}LL, {step_shift}U);"
            )
            lines.append(
                f"        mag = zc_pack_rshift_floor(ui * acc + {out_bias}LL, {out_shift}U);"
            )
        lines.append("    }")
        lines.append(f"    val = {mid}LL + sign * mag;")
    elif plan.family == "periodic_stride":
        period = int(p["period"])
        stride = int(p["stride"])
        if period > 0 and (period & (period - 1)) == 0:
            sh = period.bit_length() - 1
            mask = period - 1
            lines.append(f"    uint32_t rem = idx & {mask}U;")
            lines.append(f"    int64_t blk = (int64_t)(idx >> {sh}U);")
        else:
            lines.append(f"    uint32_t rem = idx % {period}U;")
            lines.append(f"    int64_t blk = (int64_t)(idx / {period}U);")
        lines.append(f"    val = (int64_t){name}_period_tbl[rem] + ({stride}LL * blk);")

    if plan.exc_indices:
        lines.extend(
            [
                "    size_t lo = 0U;",
                f"    size_t hi = {len(plan.exc_indices)}U;",
                "    while (lo < hi) {",
                "        size_t mid = lo + ((hi - lo) >> 1U);",
                f"        uint32_t k = (uint32_t){name}_exc_idx[mid];",
                "        if (k < idx) {",
                "            lo = mid + 1U;",
                "        } else if (k > idx) {",
                "            hi = mid;",
                "        } else {",
                f"            val += (int64_t){name}_exc_res[mid];",
                "            break;",
                "        }",
                "    }",
            ]
        )

    lines.append(f"    return ({ret_type})val;")
    lines.append("}")
    lines.append("")
    lines.append(f"#endif /* {guard} */")
    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Canonical ZC Emitter (`emit_packed_table_zc`)
# ---------------------------------------------------------------------------


def emit_packed_table_zc(plan: PackedTablePlan, name: str = "lut") -> str:
    """Emit canonical ZC code (`--strict-syntax` & `zc fmt --check` clean) for `plan`."""
    if not _IDENT_RE.match(name):
        raise ValueError(f"invalid ZC identifier `{name}`")
    upper = name.upper()
    p = plan.params
    ret_zc = _zc_target_type(plan.elem_bits, plan.signed)

    lines: List[str] = [
        f"// Auto-generated by ZC `.kkrieger` Kolmogorov Compressor (`zc pack`).",
        f"// Family: {plan.family} | Length: {plan.length} | Raw: {plan.raw_bytes} B -> Packed: {plan.total_bytes} B",
        "",
        f"pub const {upper}_LEN: i64 := {plan.length}",
        f"pub const {upper}_RAW_BYTES: i64 := {plan.raw_bytes}",
        f"pub const {upper}_PACKED_BYTES: i64 := {plan.total_bytes}",
        f"pub const {upper}_EXCEPTION_COUNT: i64 := {len(plan.exc_indices)}",
        "",
        f"fn {name}_rshift_floor(v: i64, sh: i64) -> i64 {{",
        "    if sh == 0 {",
        "        return v",
        "    }",
        "    if v >= 0 {",
        "        return v >> sh",
        "    }",
        "    mag := -v",
        "    return -((mag + ((1 << sh) - 1)) >> sh)",
        "}",
        "",
        f"pub fn {name}_get(idx: i64) -> {ret_zc} {{",
        "    val: i64 := 0",
    ]

    if plan.family == "constant":
        lines.append(f"    val = {int(p['c0'])}")
    elif plan.family == "affine":
        lines.append(f"    val = {int(p['a'])} * idx + {int(p['b'])}")
    elif plan.family == "piecewise_linear":
        seg_shift = int(p["seg_shift"])
        seg_mask = (1 << seg_shift) - 1
        slope_shift = int(p["slope_shift"])
        round_bias = int(p["round_bias"])
        bases_lit = ", ".join(str(v) for v in p["bases"])
        slopes_lit = ", ".join(str(v) for v in p["slopes"])
        lines.append(f"    bases: i64[{len(p['bases'])}] := [{bases_lit}]")
        lines.append(f"    slopes: i64[{len(p['slopes'])}] := [{slopes_lit}]")
        lines.append(f"    seg := idx >> {seg_shift}")
        lines.append(f"    local := idx & {seg_mask}")
        if slope_shift == 0:
            lines.append("    val = bases[seg] + slopes[seg] * local")
        else:
            lines.append(
                f"    val = bases[seg] + {name}_rshift_floor(slopes[seg] * local + {round_bias}, {slope_shift})"
            )
    elif plan.family == "quadratic_shift":
        c2 = int(p["c2"])
        c1 = int(p["c1"])
        c0 = int(p["c0"])
        shift = int(p["shift"])
        lines.append(f"    acc := ({c2} * idx * idx) + ({c1} * idx) + {c0}")
        if shift == 0:
            lines.append("    val = acc")
        else:
            lines.append(f"    val = {name}_rshift_floor(acc, {shift})")
    elif plan.family in ("quarter_wave_pwl", "quarter_wave_odd_poly"):
        q = int(p["q"])
        h = q << 1
        t3 = h + q
        n4 = q << 2
        mode = int(p["sym_mode"])
        mid = int(p["mid"])
        peak = int(p["peak"])
        lines.append("    u: i64 := 0")
        lines.append("    sign: i64 := 1")
        if mode == 0:
            lines.extend(
                [
                    f"    if idx < {q} {{",
                    "        u = idx",
                    "        sign = 1",
                    f"    }} else if idx < {h} {{",
                    f"        u = {h} - idx",
                    "        sign = 1",
                    f"    }} else if idx < {t3} {{",
                    f"        u = idx - {h}",
                    "        sign = -1",
                    "    } else {",
                    f"        u = {n4} - idx",
                    "        sign = -1",
                    "    }",
                ]
            )
        elif mode == 1:
            lines.extend(
                [
                    f"    if idx < {q} {{",
                    f"        u = {q} - idx",
                    "        sign = 1",
                    f"    }} else if idx < {h} {{",
                    f"        u = idx - {q}",
                    "        sign = -1",
                    f"    }} else if idx < {t3} {{",
                    f"        u = {t3} - idx",
                    "        sign = -1",
                    "    } else {",
                    f"        u = idx - {t3}",
                    "        sign = 1",
                    "    }",
                ]
            )
        else:
            lines.extend(
                [
                    f"    if idx < {q} {{",
                    "        u = idx",
                    f"    }} else if idx < {h} {{",
                    f"        u = {h} - idx",
                    f"    }} else if idx < {t3} {{",
                    f"        u = idx - {h}",
                    "    } else {",
                    f"        u = {n4} - idx",
                    "    }",
                ]
            )
        lines.append("    mag: i64 := 0")
        lines.append(f"    if u == {q} {{")
        lines.append(f"        mag = {peak}")
        lines.append("    } else {")
        if plan.family == "quarter_wave_pwl":
            seg_shift = int(p["seg_shift"])
            seg_mask = (1 << seg_shift) - 1
            slope_shift = int(p["slope_shift"])
            round_bias = int(p["round_bias"])
            bases_lit = ", ".join(str(v) for v in p["bases"])
            slopes_lit = ", ".join(str(v) for v in p["slopes"])
            lines.append(f"        bases: i64[{len(p['bases'])}] := [{bases_lit}]")
            lines.append(f"        slopes: i64[{len(p['slopes'])}] := [{slopes_lit}]")
            lines.append(f"        seg := u >> {seg_shift}")
            lines.append(f"        local := u & {seg_mask}")
            if slope_shift == 0:
                lines.append("        mag = bases[seg] + slopes[seg] * local")
            else:
                lines.append(
                    f"        mag = bases[seg] + {name}_rshift_floor(slopes[seg] * local + {round_bias}, {slope_shift})"
                )
        else:
            u_shift = int(p["u_shift"])
            step_shift = int(p["step_shift"])
            step_bias = int(p["step_bias"])
            out_shift = int(p["out_shift"])
            out_bias = int(p["out_bias"])
            lines.append(f"        u2 := {name}_rshift_floor(u * u, {u_shift})")
            lines.append(
                f"        acc := {int(p['a7'])} + {name}_rshift_floor({int(p['a9'])} * u2 + {step_bias}, {step_shift})"
            )
            lines.append(
                f"        acc = {int(p['a5'])} + {name}_rshift_floor(acc * u2 + {step_bias}, {step_shift})"
            )
            lines.append(
                f"        acc = {int(p['a3'])} + {name}_rshift_floor(acc * u2 + {step_bias}, {step_shift})"
            )
            lines.append(
                f"        acc = {int(p['a1'])} + {name}_rshift_floor(acc * u2 + {step_bias}, {step_shift})"
            )
            lines.append(
                f"        mag = {name}_rshift_floor(u * acc + {out_bias}, {out_shift})"
            )
        lines.append("    }")
        lines.append(f"    val = {mid} + sign * mag")
    elif plan.family == "periodic_stride":
        period = int(p["period"])
        stride = int(p["stride"])
        tbl_lit = ", ".join(str(v) for v in p["table"])
        lines.append(f"    tbl: i64[{len(p['table'])}] := [{tbl_lit}]")
        lines.append(f"    rem := idx % {period}")
        lines.append(f"    blk := idx / {period}")
        lines.append(f"    val = tbl[rem] + ({stride} * blk)")

    if plan.exc_indices:
        exc_i_lit = ", ".join(str(v) for v in plan.exc_indices)
        exc_r_lit = ", ".join(str(v) for v in plan.exc_residuals)
        max_bs_iters = len(plan.exc_indices).bit_length() + 1
        lines.extend(
            [
                f"    exc_idx: i64[{len(plan.exc_indices)}] := [{exc_i_lit}]",
                f"    exc_res: i64[{len(plan.exc_residuals)}] := [{exc_r_lit}]",
                "    lo: i64 := 0",
                f"    hi: i64 := {len(plan.exc_indices)}",
                f"    for _step in 0..{max_bs_iters} {{",
                "        if lo >= hi {",
                "            stop",
                "        }",
                "        mid := lo + ((hi - lo) >> 1)",
                "        k := exc_idx[mid]",
                "        if k < idx {",
                "            lo = mid + 1",
                "        } else if k > idx {",
                "            hi = mid",
                "        } else {",
                "            val = val + exc_res[mid]",
                "            stop",
                "        }",
                "    }",
            ]
        )

    if ret_zc == "i64":
        lines.append("    return val")
    else:
        lines.append(f"    return {ret_zc}(val)")
    lines.append("}")
    lines.append("")
    return "\n".join(lines)


__all__ = [
    "PackedTablePlan",
    "predict_value",
    "reconstruct_value",
    "verify_packed_table",
    "pack_table",
    "emit_packed_table_c11",
    "emit_packed_table_zc",
]
