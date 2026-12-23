#!/usr/bin/env python3
"""Self-Discovering Algebraic Rewriting Engine (Pure Python stdlib, exact F_p).

Unifies:
  1. Representation-level law discovery (ZERO hardcoded rules!):
     Given ANY set of opaque matrix/operator generators G = {name: M_i} over F_p,
     automatically discovers ALL exact algebraic laws:
       - Involution       : g_i^2 = I
       - Scaled involution: g_i^2 = c * I
       - Idempotence      : g_i^2 = g_i
       - Inverse          : g_i * g_j = I
       - Fusion           : g_i * g_j = g_k
       - Commutation      : g_i * g_j = g_j * g_i
       - Anti-commutation : g_i * g_j = - g_j * g_i  (Clifford / Pauli!)
       - Absorbing zero   : g_i * g_j = 0
  2. Fixed-point loop simplification using ONLY the auto-discovered rules
     (with strict AST-length termination potential + global sign tracking).
  3. Exact O(log N) periodic-loop collapse (w^{50,000,000} in microseconds!).
  4. Exact semantic verification: original word evaluation == simplified word evaluation.

Usage:
    python3 zclang/auto_law_discovery.py
"""

from __future__ import annotations

import time
from typing import Any

MOD_P = 998_244_353
Mat = list[list[int]]


def mat_id(r: int) -> Mat:
    return [[1 if i == j else 0 for j in range(r)] for i in range(r)]


def mat_zero(r: int) -> Mat:
    return [[0] * r for _ in range(r)]


def mat_scale(s: int, a: Mat, mod: int = MOD_P) -> Mat:
    s %= mod
    return [[(s * x) % mod for x in row] for row in a]


def mat_neg(a: Mat, mod: int = MOD_P) -> Mat:
    return [[(mod - x) % mod for x in row] for row in a]


def mat_mul(a: Mat, b: Mat, mod: int = MOD_P) -> Mat:
    r = len(a)
    out = [[0] * r for _ in range(r)]
    for i in range(r):
        for k in range(r):
            aik = a[i][k]
            if aik == 0:
                continue
            for j in range(r):
                out[i][j] = (out[i][j] + aik * b[k][j]) % mod
    return out


def mat_pow(a: Mat, exp: int, mod: int = MOD_P) -> Mat:
    r = len(a)
    res = mat_id(r)
    base = [row[:] for row in a]
    while exp > 0:
        if exp & 1:
            res = mat_mul(res, base, mod)
        base = mat_mul(base, base, mod)
        exp >>= 1
    return res


def is_scalar_multiple_of_id(m: Mat, mod: int = MOD_P) -> int | None:
    r = len(m)
    c = m[0][0] % mod
    for i in range(r):
        for j in range(r):
            want = c if i == j else 0
            if m[i][j] % mod != want:
                return None
    return c


def eval_word(gens: dict[str, Mat], word: list[str], scalar: int = 1, mod: int = MOD_P) -> Mat:
    r = len(next(iter(gens.values())))
    acc = mat_scale(scalar, mat_id(r), mod)
    for name in word:
        acc = mat_mul(acc, gens[name], mod)
    return acc


def discover_laws(gens: dict[str, Mat], mod: int = MOD_P) -> dict[str, Any]:
    """Auto-discover ALL exact pair laws from the representation matrices alone."""
    names = list(gens.keys())
    r = len(gens[names[0]])
    eye = mat_id(r)
    zero = mat_zero(r)

    involutions: set[str] = set()
    scaled_involutions: dict[str, int] = {}
    idempotences: set[str] = set()
    inverses: dict[tuple[str, str], int] = {}  # (a, b) -> scalar c such that a*b = c*I
    fusions: dict[tuple[str, str], tuple[int, str]] = {}  # (a, b) -> (sign, c)
    commute: set[tuple[str, str]] = set()
    anticommute: set[tuple[str, str]] = set()
    conjugation: dict[tuple[str, str], tuple[int, str, str]] = {}  # (a, b) -> (sign, c, a) such that a*b = sgn * c*a
    absorbing_zero: set[tuple[str, str]] = set()
    printed_laws: list[str] = []

    for a in names:
        aa = mat_mul(gens[a], gens[a], mod)
        sc = is_scalar_multiple_of_id(aa, mod)
        if sc == 1:
            involutions.add(a)
            printed_laws.append(f"  [INVOLUTION]     {a} * {a} = I")
        elif sc == 0:
            absorbing_zero.add((a, a))
            printed_laws.append(f"  [NILPOTENT]      {a} * {a} = 0")
        elif sc is not None:
            scaled_involutions[a] = sc
            printed_laws.append(f"  [SCALED-INVOL]   {a} * {a} = {sc}*I")
        elif aa == gens[a]:
            idempotences.add(a)
            printed_laws.append(f"  [IDEMPOTENT]     {a} * {a} = {a}")

    for i, a in enumerate(names):
        for j, b in enumerate(names):
            ab = mat_mul(gens[a], gens[b], mod)
            if ab == zero and (a, b) not in absorbing_zero:
                absorbing_zero.add((a, b))
                printed_laws.append(f"  [ABSORBING-0]    {a} * {b} = 0")
                continue
            sc = is_scalar_multiple_of_id(ab, mod)
            if a != b and sc is not None:
                inverses[(a, b)] = sc
                lbl = "I" if sc == 1 else f"{sc}*I"
                printed_laws.append(f"  [INVERSE]        {a} * {b} = {lbl}")
                continue
            if a != b:
                for c in names:
                    if ab == gens[c]:
                        fusions[(a, b)] = (1, c)
                        printed_laws.append(f"  [FUSION]         {a} * {b} = {c}")
                        break
                    if ab == mat_neg(gens[c], mod):
                        fusions[(a, b)] = (-1, c)
                        printed_laws.append(f"  [SIGNED-FUSION]  {a} * {b} = -{c}")
                        break
            if i < j:
                ba = mat_mul(gens[b], gens[a], mod)
                if ab == ba:
                    commute.add((a, b))
                    commute.add((b, a))
                    printed_laws.append(f"  [COMMUTE]        {a} * {b} = {b} * {a}")
                elif ab == mat_neg(ba, mod):
                    anticommute.add((a, b))
                    anticommute.add((b, a))
                    printed_laws.append(f"  [ANTI-COMMUTE]   {a} * {b} = -{b} * {a}")

    # Conjugation / intertwining discovery: a * b = ± c * a  (e.g. H*X = Z*H, H*Z = X*H!)
    for a in names:
        for b in names:
            if a == b:
                continue
            ab = mat_mul(gens[a], gens[b], mod)
            for c in names:
                if c == b:
                    continue
                ca = mat_mul(gens[c], gens[a], mod)
                if ab == ca:
                    conjugation[(a, b)] = (1, c, a)
                    printed_laws.append(f"  [CONJUGATION]    {a} * {b} = {c} * {a}")
                    break
                if ab == mat_neg(ca, mod):
                    conjugation[(a, b)] = (-1, c, a)
                    printed_laws.append(f"  [CONJUGATION]    {a} * {b} = -{c} * {a}")
                    break

    return {
        "involutions": involutions,
        "scaled_involutions": scaled_involutions,
        "idempotences": idempotences,
        "inverses": inverses,
        "fusions": fusions,
        "commute": commute,
        "anticommute": anticommute,
        "conjugation": conjugation,
        "absorbing_zero": absorbing_zero,
        "printed": printed_laws,
    }


def simplify_word_fixpoint(
    word: list[str], laws: dict[str, Any], mod: int = MOD_P
) -> tuple[int, list[str], list[str]]:
    """Collapse a word over G using ONLY the auto-discovered laws until fixed point."""
    cur = list(word)
    scalar = 1
    log: list[str] = []

    def try_local_step(w: list[str], sc: int) -> tuple[bool, list[str], int, str]:
        # 1. Adjacent reductions (strictly decrease word length!)
        for i in range(len(w) - 1):
            a, b = w[i], w[i + 1]
            if (a, b) in laws["absorbing_zero"]:
                return True, [], 0, f"{a}*{b} -> 0"
            if a == b and a in laws["involutions"]:
                return True, w[:i] + w[i + 2 :], sc, f"{a}*{a} -> I"
            if a == b and a in laws["scaled_involutions"]:
                c = laws["scaled_involutions"][a]
                return True, w[:i] + w[i + 2 :], (sc * c) % mod, f"{a}*{a} -> {c}*I"
            if a == b and a in laws["idempotences"]:
                return True, w[:i] + [a] + w[i + 2 :], sc, f"{a}*{a} -> {a}"
            if (a, b) in laws["inverses"]:
                c = laws["inverses"][(a, b)]
                return True, w[:i] + w[i + 2 :], (sc * c) % mod, f"{a}*{b} -> {c}*I"
            if (a, b) in laws["fusions"]:
                sgn, target = laws["fusions"][(a, b)]
                nsc = (sc * (mod + sgn)) % mod
                return True, w[:i] + [target] + w[i + 2 :], nsc, f"{a}*{b} -> {'-' if sgn < 0 else ''}{target}"
        # 2. Lookahead bubble via commutation / anti-commutation (only when it unlocks a cancellation!)
        for i in range(len(w)):
            a = w[i]
            for j in range(i + 1, len(w)):
                b = w[j]
                can_cancel = (
                    (a == b and (a in laws["involutions"] or a in laws["scaled_involutions"] or a in laws["idempotences"]))
                    or (a, b) in laws["inverses"]
                    or (a, b) in laws["fusions"]
                )
                if not can_cancel:
                    continue
                # Check if `a` can cross every intermediate symbol w[i+1..j-1]
                sign_flip = 1
                ok = True
                for mid in w[i + 1 : j]:
                    if (a, mid) in laws["commute"]:
                        continue
                    if (a, mid) in laws["anticommute"]:
                        sign_flip = -sign_flip
                        continue
                    ok = False
                    break
                if ok and j > i + 1:
                    moved = w[:i] + w[i + 1 : j] + [a] + w[j:]
                    nsc = (sc * (mod + sign_flip)) % mod
                    tag = "ANTI-COMMUTE" if sign_flip < 0 else "COMMUTE"
                    return True, moved, nsc, f"[{tag}] slide {a} across {w[i+1:j]} to meet {b}"
        # 3. Conjugation push (a * b -> ± c * a) ONLY when pushing `a` right meets another `a`
        #    (e.g. H * X * H -> Z * H * H -> 2 * Z)!
        for i in range(len(w) - 2):
            a, b, nxt = w[i], w[i + 1], w[i + 2]
            if (a, b) in laws["conjugation"] and (
                nxt == a or (a, nxt) in laws["inverses"] or (a, nxt) in laws["fusions"]
            ):
                sgn, c_sym, a_sym = laws["conjugation"][(a, b)]
                nsc = (sc * (mod + sgn)) % mod
                moved = w[:i] + [c_sym, a_sym] + w[i + 2 :]
                return True, moved, nsc, f"[CONJ] {a}*{b} -> {'-' if sgn < 0 else ''}{c_sym}*{a_sym}"
        return False, w, sc, ""

    for _ in range(128):
        changed, nxt, nsc, msg = try_local_step(cur, scalar)
        if not changed:
            break
        cur, scalar = nxt, nsc
        log.append(msg)
        if scalar == 0:
            break

    return scalar, cur, log


def fmt_signed(scalar: int, word: list[str], mod: int = MOD_P) -> str:
    if scalar == 0:
        return "0"
    if scalar == 1:
        prefix = ""
    elif scalar == mod - 1:
        prefix = "-"
    else:
        prefix = f"{scalar}*"
    body = " * ".join(word) if word else "I"
    return f"{prefix}{body}"


def run_algebra_demo(title: str, gens: dict[str, Mat], word: list[str], loop_n: int = 50_000_000) -> None:
    print(f"\n=== {title} ===")
    laws = discover_laws(gens)
    print(f"Auto-discovered {len(laws['printed'])} exact laws (0 rules hardcoded!):")
    for line in laws["printed"][:12]:
        print(line)
    if len(laws["printed"]) > 12:
        print(f"  ... (+{len(laws['printed']) - 12} more)")

    scalar, simp_word, log = simplify_word_fixpoint(word, laws)
    orig_mat = eval_word(gens, word)
    simp_mat = eval_word(gens, simp_word, scalar)
    assert orig_mat == simp_mat, f"SEMANTIC MISMATCH in {title}!"

    print(f"Input word  ({len(word):2d} ops): {' * '.join(word)}")
    print(f"Rewrite steps ({len(log)}):")
    for step in log:
        print(f"  -> {step}")
    print(f"Normal form ({len(simp_word):2d} ops): {fmt_signed(scalar, simp_word)}  [EXACT MATCH VERIFIED]")

    # Periodic loop collapse: w^{50,000,000}
    t0 = time.perf_counter_ns()
    pow_orig = mat_pow(orig_mat, loop_n)
    pow_simp = mat_pow(simp_mat, loop_n)
    t1 = time.perf_counter_ns()
    assert pow_orig == pow_simp
    print(f"Periodic loop w^{loop_n:,} collapsed in {(t1 - t0) // 1000} us  [EXACT]")


def main() -> None:
    # 1. Pauli / Clifford signed algebra (X, Z, H) over F_p
    clifford = {
        "X": [[0, 1], [1, 0]],
        "Z": [[1, 0], [0, MOD_P - 1]],
        "H": [[1, 1], [1, MOD_P - 1]],  # unnormalized Hadamard: H^2 = 2*I
    }
    # Deep non-commuting word: X * Z * H * X * H * Z * X * Z * Z
    w_clifford = ["X", "Z", "H", "X", "H", "Z", "X", "Z", "Z"]
    run_algebra_demo("Algebra 1: Signed Clifford / Pauli (X, Z, H)", clifford, w_clifford)

    # 2. Dihedral symmetry group D_4 (non-abelian!)
    d4 = {
        "R": [[0, MOD_P - 1], [1, 0]],      # 90° rotation
        "R2": [[MOD_P - 1, 0], [0, MOD_P - 1]],
        "R3": [[0, 1], [MOD_P - 1, 0]],
        "F": [[1, 0], [0, MOD_P - 1]],      # reflection
    }
    w_d4 = ["F", "R", "R", "F", "R3", "R", "F", "R2", "R2", "F"]
    run_algebra_demo("Algebra 2: Non-Abelian Dihedral Group D_4", d4, w_d4)

    # 3. Gauge + Tilt + Zero-Projector algebra
    gtp = {
        "G": [[1, 0, 0], [0, MOD_P - 1, 0], [0, 0, 1]],
        "T3": [[1, 0, 0], [0, 3, 0], [0, 0, 3]],
        "T5": [[1, 0, 0], [0, 5, 0], [0, 0, 5]],
        "P": [[1, 0, 0], [0, 1, 0], [0, 0, 0]],  # idempotent projector
    }
    w_gtp = ["G", "T3", "P", "T5", "G", "P", "P", "T3"]
    run_algebra_demo("Algebra 3: Gauge + Tilt + Idempotent Projector", gtp, w_gtp)

    print("\nALL 3 SELF-DISCOVERING ALGEBRAIC REWRITING DEMOS PASSED.")


if __name__ == "__main__":
    main()
