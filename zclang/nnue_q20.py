"""Exact Python Q20 Mirror of `csrc/zc_nnue_q20.h` (pure stdlib, ZERO floats).

Provides a pure, deterministic, zero-side-effect 1.58-bit ternary Delta-NNUE Q20
decision heuristic for:
  - ordering e-graph rewrite rules (`arxiv_engines.saturate_ir_expr`)
  - conformal Alpha-Beta pruning + Fallback Valve
  - strict MDL Gate (`saved_units > cost_units`)
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List, Sequence, Tuple

Q20_SCALE = 1 << 20
MAX_FEATURES = 64
HIDDEN = 16


def pack_4trits(t0: int, t1: int, t2: int, t3: int) -> int:
    def enc(t: int) -> int:
        return 1 if t > 0 else (2 if t < 0 else 0)
    return enc(t0) | (enc(t1) << 2) | (enc(t2) << 4) | (enc(t3) << 6)


def unpack_trit(byte: int, slot: int) -> int:
    code = (byte >> (slot * 2)) & 0x3
    if code == 1:
        return 1
    if code == 2:
        return -1
    return 0


def clamp_q20(x: int) -> int:
    if x < 0:
        return 0
    if x > Q20_SCALE:
        return Q20_SCALE
    return x


@dataclass
class NnueQ20Model:
    n_features: int
    n_hidden: int
    w1_packed: bytearray
    b1_q20: List[int]
    w2_packed: bytearray
    b2_q20: int
    unit_q20: int = 1 << 16

    def get_w1(self, feat: int, h: int) -> int:
        idx = feat * HIDDEN + h
        return unpack_trit(self.w1_packed[idx >> 2], idx & 3)

    def get_w2(self, h: int) -> int:
        return unpack_trit(self.w2_packed[h >> 2], h & 3)


@dataclass
class NnueQ20State:
    active_mask: int = 0
    acc_q20: List[int] = field(default_factory=lambda: [0] * HIDDEN)


def refresh(m: NnueQ20Model, st: NnueQ20State, active_mask: int) -> None:
    st.active_mask = active_mask
    st.acc_q20 = list(m.b1_q20[:HIDDEN])
    for f in range(min(m.n_features, MAX_FEATURES)):
        if ((active_mask >> f) & 1) == 0:
            continue
        for h in range(min(m.n_hidden, HIDDEN)):
            w = m.get_w1(f, h)
            if w > 0:
                st.acc_q20[h] += m.unit_q20
            elif w < 0:
                st.acc_q20[h] -= m.unit_q20


def toggle(m: NnueQ20Model, st: NnueQ20State, feat: int) -> None:
    if feat < 0 or feat >= m.n_features or feat >= MAX_FEATURES:
        return
    bit = 1 << feat
    if st.active_mask & bit:
        st.active_mask &= ~bit
        sign = -1
    else:
        st.active_mask |= bit
        sign = 1
    for h in range(min(m.n_hidden, HIDDEN)):
        w = m.get_w1(feat, h)
        if w > 0:
            st.acc_q20[h] += sign * m.unit_q20
        elif w < 0:
            st.acc_q20[h] -= sign * m.unit_q20


def eval_q20(m: NnueQ20Model, st: NnueQ20State) -> int:
    out = m.b2_q20
    for h in range(min(m.n_hidden, HIDDEN)):
        a = clamp_q20(st.acc_q20[h])
        w = m.get_w2(h)
        if w > 0:
            out += a
        elif w < 0:
            out -= a
    return out


def conformal_prune(scores_q20: Sequence[int], delta_q20: int) -> List[int]:
    if not scores_q20:
        return []
    best = max(scores_q20)
    return [1 if s + delta_q20 >= best - delta_q20 else 0 for s in scores_q20]


def fallback_revive(keep: List[int]) -> int:
    revived = 0
    for i, v in enumerate(keep):
        if v == 0:
            keep[i] = 1
            revived += 1
    return revived


def mdl_gate_admit(saved_units: int, cost_units: int) -> bool:
    return saved_units > cost_units


def build_default_rule_ranker() -> NnueQ20Model:
    """Pure ternary 1.58-bit rule-ordering model matching `csrc/test_nnue_q20.c`."""
    w1 = bytearray((MAX_FEATURES * HIDDEN) // 4)
    b1 = [int(h * 4096) - 16384 for h in range(HIDDEN)]
    for f in range(16):
        for h in range(0, 16, 4):
            t0 = ((f + h + 0) % 3) - 1
            t1 = ((f + h + 1) % 3) - 1
            t2 = ((f + h + 2) % 3) - 1
            t3 = ((f + h + 3) % 3) - 1
            w1[(f * HIDDEN + h) >> 2] = pack_4trits(t0, t1, t2, t3)
    w2 = bytearray([
        pack_4trits(1, -1, 1, 0),
        pack_4trits(0, 1, -1, 1),
        pack_4trits(-1, 1, 0, 1),
        pack_4trits(1, 0, -1, -1),
    ])
    return NnueQ20Model(n_features=16, n_hidden=16, w1_packed=w1, b1_q20=b1, w2_packed=w2, b2_q20=12345)


def score_mask_q20(m: NnueQ20Model, active_mask: int) -> int:
    st = NnueQ20State()
    refresh(m, st, active_mask)
    return eval_q20(m, st)


_OP_BUCKETS = {
    "add": 0,
    "mul": 1,
    "bxor": 2,
    "swizzle": 3,
    "sat_u8": 4,
    "shl": 5,
    "sub": 6,
}


def op_bucket(op_name: str) -> int:
    return _OP_BUCKETS.get(op_name, 7)


def train_ternary_eqsat_ranker(
    observations: Sequence[Tuple[int, str, bool, int]],
) -> NnueQ20Model:
    """Train a real 1.58-bit ternary `{-1, 0, +1}` Delta-NNUE Q20 rule ranker offline.

    Each observation is `(rule_id, op_name, matched, cost_saved)`.
    Uses exact integer vote accumulation (zero floats, zero GPU, deterministic).
    Hidden unit `h` (0..7) corresponds to operator bucket `h`:
      - rule `f` (0..7) gets `+1` on unit `h` if it tends to match & reduce cost on op `h`,
        `-1` if observed with zero matches on op `h`, `0` otherwise.
      - operator feature `8 + h` gets `+1` bias-like activation on unit `h`.
    Output layer sums all 16 clamped hidden units with weight `+1` on bucket matches.
    """
    pos_votes = [[0] * 8 for _ in range(8)]
    neg_votes = [[0] * 8 for _ in range(8)]
    gain_sum = [[0] * 8 for _ in range(8)]

    for rid, op_name, matched, saved in observations:
        r = rid & 7
        b = op_bucket(op_name)
        if matched and saved > 0:
            pos_votes[r][b] += 1
            gain_sum[r][b] += saved
        else:
            neg_votes[r][b] += 1

    w1 = bytearray((MAX_FEATURES * HIDDEN) // 4)
    b1 = [0] * HIDDEN

    # Hidden units 0..7 detect (rule, op) positive synergy; units 8..15 detect high-gain rules
    for r in range(8):
        trits = [0] * HIDDEN
        for b in range(8):
            if pos_votes[r][b] > 0:
                trits[b] = 1
                trits[8 + b] = 1 if gain_sum[r][b] >= 2 * pos_votes[r][b] else 0
            elif neg_votes[r][b] > 0:
                trits[b] = -1
        for h in range(0, HIDDEN, 4):
            w1[(r * HIDDEN + h) >> 2] = pack_4trits(trits[h], trits[h + 1], trits[h + 2], trits[h + 3])

    for b in range(8):
        trits = [0] * HIDDEN
        trits[b] = 1
        trits[8 + b] = 1
        feat = 8 + b
        for h in range(0, HIDDEN, 4):
            w1[(feat * HIDDEN + h) >> 2] = pack_4trits(trits[h], trits[h + 1], trits[h + 2], trits[h + 3])

    w2 = bytearray([pack_4trits(1, 1, 1, 1)] * 4)
    return NnueQ20Model(
        n_features=16,
        n_hidden=16,
        w1_packed=w1,
        b1_q20=b1,
        w2_packed=w2,
        b2_q20=0,
        unit_q20=1 << 16,
    )


def export_c11_model_literal(m: NnueQ20Model, symbol_name: str = "zc_trained_eqsat_nnue") -> str:
    """Export a packed 1.58-bit ternary model as a strict ISO C11 `static const` struct."""
    w1_hex = ", ".join(f"0x{b:02X}u" for b in m.w1_packed)
    b1_vals = ", ".join(str(v) for v in m.b1_q20)
    w2_hex = ", ".join(f"0x{b:02X}u" for b in m.w2_packed)
    return (
        f"static const ZcNnueQ20Model {symbol_name} = {{\n"
        f"    .n_features = {m.n_features}u,\n"
        f"    .n_hidden   = {m.n_hidden}u,\n"
        f"    .w1_packed  = {{ {w1_hex} }},\n"
        f"    .b1_q20     = {{ {b1_vals} }},\n"
        f"    .w2_packed  = {{ {w2_hex} }},\n"
        f"    .b2_q20     = {m.b2_q20},\n"
        f"    .unit_q20   = {m.unit_q20},\n"
        f"}};\n"
    )


def make_eqsat_heuristic(m: NnueQ20Model) -> object:
    """Return a pure Q20 `(rule, term) -> int` scorer for `saturate_ir_expr`."""
    def score(rule: object, term: Tuple[object, ...]) -> int:
        rid = getattr(rule, "rule_id", 0) & 7
        b = op_bucket(str(term[0]))
        mask = (1 << rid) | (1 << (8 + b))
        return score_mask_q20(m, mask)
    return score

