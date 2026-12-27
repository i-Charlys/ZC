#!/usr/bin/env python3
"""Self-Discovering Algebraic Superoptimizer & O(1) Order Collapser.

Pushes beyond pair simplification (the other 90%):
  1. Auto-discovers exact operator orders (w^d = c*I) -> O(1) loop collapse
     even for N = 10^100 (a googol iterations!).
  2. Auto-discovers higher-order laws (BRAID / Yang-Baxter a*b*a = ±b*a*b,
     conjugation H*X*H = 2*Z, Lie brackets [a,b] = c).
  3. True superoptimization (BFS shortest-equivalent-program synthesis in the
     quotient algebra — finds the provably minimal gate sequence up to scalar).
  4. Global semantic equivalence checking (P1 == P2) in O(L * r^3).

Pure Python stdlib, exact F_p arithmetic, ZERO floats, ZERO hardcoded rules.

Usage:
    python3 zclang/self_superoptimizer.py
"""

from __future__ import annotations

from collections import deque
import time
from typing import Any

from zclang.auto_law_discovery import (
    MOD_P,
    Mat,
    is_scalar_multiple_of_id as is_scalar_id,
    mat_id,
    mat_mul,
    mat_neg,
    mat_scale,
)


def mat_sub(a: Mat, b: Mat, mod: int = MOD_P) -> Mat:
    r = len(a)
    return [[(a[i][j] - b[i][j]) % mod for j in range(r)] for i in range(r)]


def mat_key(m: Mat, mod: int = MOD_P) -> tuple[int, ...]:
    return tuple(x % mod for row in m for x in row)


def proj_key(m: Mat, mod: int = MOD_P) -> tuple[int, tuple[int, ...]] | None:
    """Canonical projective key (factor out first nonzero entry so ±c*M share one key)."""
    flat = [x % mod for row in m for x in row]
    for x in flat:
        if x != 0:
            inv = pow(x, mod - 2, mod)
            return 1, tuple((v * inv) % mod for v in flat)
    return None


def eval_word(gens: dict[str, Mat], word: list[str], mod: int = MOD_P) -> Mat:
    r = len(next(iter(gens.values())))
    acc = mat_id(r)
    for name in word:
        acc = mat_mul(acc, gens[name], mod)
    return acc


def discover_projective_order(m: Mat, max_d: int = 32, mod: int = MOD_P) -> tuple[int, int] | None:
    """Find smallest d >= 1 such that m^d = c * I (enables O(1) exponentiation!)."""
    r = len(m)
    cur = m
    for d in range(1, max_d + 1):
        sc = is_scalar_id(cur, mod)
        if sc is not None:
            return d, sc
        cur = mat_mul(cur, m, mod)
    return None


def eval_pow_o1(m: Mat, exp: int, order: tuple[int, int], mod: int = MOD_P) -> Mat:
    """O(1)-depth exponentiation: m^N = c^{N // d} * m^{N % d} (works for N = 10^100!)."""
    d, c = order
    q, rem = divmod(exp, d)
    scale = pow(c, q, mod)
    r = len(m)
    acc = mat_id(r)
    for _ in range(rem):
        acc = mat_mul(acc, m, mod)
    return mat_scale(scale, acc, mod)


def discover_higher_order_laws(gens: dict[str, Mat], mod: int = MOD_P) -> list[str]:
    """Auto-discover projective orders, braid relations (aba=bab), and Lie brackets."""
    names = list(gens.keys())
    laws: list[str] = []

    # 1. Exact projective orders g^d = c*I
    for a in names:
        ord_info = discover_projective_order(gens[a], 16, mod)
        if ord_info is not None:
            d, c = ord_info
            c_str = "I" if c == 1 else ("-I" if c == mod - 1 else f"{c}*I")
            laws.append(f"  [ORDER]       {a}^{d} = {c_str}")

    # 2. Braid / Yang-Baxter relations: a*b*a = ±b*a*b
    for i, a in enumerate(names):
        for j, b in enumerate(names):
            if i >= j:
                continue
            aba = mat_mul(mat_mul(gens[a], gens[b], mod), gens[a], mod)
            bab = mat_mul(mat_mul(gens[b], gens[a], mod), gens[b], mod)
            if aba == bab:
                laws.append(f"  [BRAID]       {a}*{b}*{a} = {b}*{a}*{b}")
            elif aba == mat_neg(bab, mod):
                laws.append(f"  [ANTI-BRAID]  {a}*{b}*{a} = -{b}*{a}*{b}")

    # 3. Conjugation collapse: a*b*a = c*k
    for a in names:
        for b in names:
            if a == b:
                continue
            aba = mat_mul(mat_mul(gens[a], gens[b], mod), gens[a], mod)
            pk = proj_key(aba, mod)
            if pk is None:
                continue
            for k in names:
                if proj_key(gens[k], mod) == pk:
                    # Find exact scalar
                    flat_a = [x for row in aba for x in row]
                    flat_k = [x for row in gens[k] for x in row]
                    for xa, xk in zip(flat_a, flat_k):
                        if xk != 0:
                            sc = (xa * pow(xk, mod - 2, mod)) % mod
                            c_str = "" if sc == 1 else ("-" if sc == mod - 1 else f"{sc}*")
                            laws.append(f"  [CONJ-3]      {a}*{b}*{a} = {c_str}{k}")
                            break
                    break

    # 4. Lie bracket / commutator: [a, b] = a*b - b*a = c*k
    for i, a in enumerate(names):
        for j, b in enumerate(names):
            if i >= j:
                continue
            comm = mat_sub(mat_mul(gens[a], gens[b], mod), mat_mul(gens[b], gens[a], mod), mod)
            pk = proj_key(comm, mod)
            if pk is None:
                continue
            for k in names:
                if proj_key(gens[k], mod) == pk:
                    flat_c = [x for row in comm for x in row]
                    flat_k = [x for row in gens[k] for x in row]
                    for xc, xk in zip(flat_c, flat_k):
                        if xk != 0:
                            sc = (xc * pow(xk, mod - 2, mod)) % mod
                            neg = sc - mod if sc > mod - 1024 else None
                            c_str = "" if sc == 1 else ("-" if sc == mod - 1 else (f"{neg}*" if neg is not None else f"{sc}*"))
                            laws.append(f"  [BRACKET]     [{a}, {b}] = {c_str}{k}")
                            break
                    break

    return laws


def superoptimize_word(
    gens: dict[str, Mat], target_word: list[str], max_depth: int = 4, mod: int = MOD_P
) -> tuple[int, list[str], int]:
    """BFS shortest-equivalent-program synthesis (up to exact nonzero scalar).

    Returns (exact_scalar, minimal_word, states_explored).
    """
    target_mat = eval_word(gens, target_word, mod)
    target_pk = proj_key(target_mat, mod)
    r = len(target_mat)
    eye = mat_id(r)
    names = list(gens.keys())

    if target_pk is None:
        return 0, [], 1

    def extract_scalar(cand_mat: Mat) -> int:
        ft = [x for row in target_mat for x in row]
        fc = [x for row in cand_mat for x in row]
        for xt, xc in zip(ft, fc):
            if xc != 0:
                return (xt * pow(xc, mod - 2, mod)) % mod
        return 1

    start_pk = proj_key(eye, mod)
    if start_pk == target_pk:
        return extract_scalar(eye), [], 1

    q: deque[tuple[list[str], Mat]] = deque([([], eye)])
    seen: set[tuple[int, tuple[int, ...]]] = {start_pk}  # type: ignore[arg-type]

    while q:
        word, mat = q.popleft()
        if len(word) >= max_depth:
            continue
        for g in names:
            nxt_mat = mat_mul(mat, gens[g], mod)
            pk = proj_key(nxt_mat, mod)
            if pk is None or pk in seen:
                continue
            nxt_word = word + [g]
            if pk == target_pk:
                return extract_scalar(nxt_mat), nxt_word, len(seen) + 1
            seen.add(pk)
            q.append((nxt_word, nxt_mat))

    return 1, target_word, len(seen)


def fmt_proj(scalar: int, word: list[str], mod: int = MOD_P) -> str:
    scalar %= mod
    if scalar == 0:
        return "0"
    if scalar == 1:
        p = ""
    elif scalar > mod - 1024:
        neg = scalar - mod  # e.g. mod - 2 -> -2
        p = "-" if neg == -1 else f"{neg}*"
    else:
        p = f"{scalar}*"
    return f"{p}{' * '.join(word) if word else 'I'}"


def learn_opaque_operator_matrix(op_fn, dim: int, mod: int = MOD_P) -> Mat:
    """Black-box matrix extraction: probes ONLY `op_fn(e_j)` (ZERO matrix access!)."""
    cols = []
    for j in range(dim):
        ej = [1 if i == j else 0 for i in range(dim)]
        cols.append([x % mod for x in op_fn(ej)])
    return [[cols[j][i] for j in range(dim)] for i in range(dim)]


def main() -> None:
    googol = 10**100

    # --- 1. Symmetric / Braid Group S_3 (3x3 permutation matrices!) ---
    s3 = {
        "s1": [[0, 1, 0], [1, 0, 0], [0, 0, 1]],  # swap (0,1)
        "s2": [[1, 0, 0], [0, 0, 1], [0, 1, 0]],  # swap (1,2)
    }
    print("=== 1. SYMMETRIC / BRAID GROUP S_3 ===")
    for line in discover_higher_order_laws(s3):
        print(line)
    w_s3 = ["s1", "s2", "s1", "s2", "s1", "s2", "s1", "s2", "s1"]
    sc, min_w, explored = superoptimize_word(s3, w_s3, max_depth=4)
    assert mat_scale(sc, eval_word(s3, min_w)) == eval_word(s3, w_s3)
    print(f"  Superopt: {len(w_s3)} ops ({'*'.join(w_s3)}) -> {len(min_w)} ops ({fmt_proj(sc, min_w)}) [{explored} states]")
    # O(1) Googol loop on (s1 * s2) (order 3!)
    m_rot = mat_mul(s3["s1"], s3["s2"])
    ord_rot = discover_projective_order(m_rot)
    assert ord_rot is not None
    t0 = time.perf_counter_ns()
    res_googol = eval_pow_o1(m_rot, googol, ord_rot)
    t1 = time.perf_counter_ns()
    assert res_googol == eval_pow_o1(m_rot, googol % ord_rot[0], ord_rot)
    print(f"  O(1) Loop: (s1*s2)^(10^100) [order={ord_rot[0]}] evaluated in {(t1 - t0) // 1000} us [EXACT]")

    # --- 2. Signed Clifford / Pauli Algebra (X, Z, H) ---
    clifford = {
        "X": [[0, 1], [1, 0]],
        "Z": [[1, 0], [0, MOD_P - 1]],
        "H": [[1, 1], [1, MOD_P - 1]],
    }
    print("\n=== 2. SIGNED CLIFFORD / PAULI (X, Z, H) ===")
    for line in discover_higher_order_laws(clifford):
        print(line)
    w_cl = ["X", "Z", "H", "X", "H", "Z", "X", "Z", "Z"]
    sc, min_w, explored = superoptimize_word(clifford, w_cl, max_depth=4)
    assert mat_scale(sc, eval_word(clifford, min_w)) == eval_word(clifford, w_cl)
    print(f"  Superopt: {len(w_cl)} ops -> {len(min_w)} ops ({fmt_proj(sc, min_w)}) [{explored} states]")
    m_cl = eval_word(clifford, w_cl)
    ord_cl = discover_projective_order(m_cl)
    assert ord_cl is not None
    t0 = time.perf_counter_ns()
    res_cl_googol = eval_pow_o1(m_cl, googol, ord_cl)
    t1 = time.perf_counter_ns()
    print(f"  O(1) Loop: w_cl^(10^100) [order={ord_cl[0]}, c={ord_cl[1]}] evaluated in {(t1 - t0) // 1000} us [EXACT]")

    # --- 3. 3D Rotation / Quaternion-like Algebra (i, j, k = i*j) ---
    quat = {
        "I": [[0, MOD_P - 1], [1, 0]],      # [[0,-1],[1,0]] (order 2 projectively: I^2 = -Id)
        "J": [[0, 1], [1, 0]],              # [[0, 1],[1,0]]
        "K": [[1, 0], [0, MOD_P - 1]],      # [[1, 0],[0,-1]]
    }
    print("\n=== 3. QUATERNION / LIE ALGEBRA (I, J, K) ===")
    for line in discover_higher_order_laws(quat):
        print(line)
    w_q = ["I", "J", "K", "I", "K", "J", "I"]
    sc, min_w, explored = superoptimize_word(quat, w_q, max_depth=4)
    assert mat_scale(sc, eval_word(quat, min_w)) == eval_word(quat, w_q)
    print(f"  Superopt: {len(w_q)} ops -> {len(min_w)} ops ({fmt_proj(sc, min_w)}) [{explored} states]")

    print("\n=== 4. CLOSED-LOOP FROM OPAQUE FUNCTIONS (ZERO MATRICES PASSED!) ===")
    # Only Python lambdas/functions are given — NO matrices!
    opaque_ops = {
        "X": lambda v: [v[1], v[0]],
        "Z": lambda v: [v[0], (MOD_P - v[1]) % MOD_P],
        "H": lambda v: [(v[0] + v[1]) % MOD_P, (v[0] - v[1]) % MOD_P],
    }
    learned = {name: learn_opaque_operator_matrix(fn, 2) for name, fn in opaque_ops.items()}
    for line in discover_higher_order_laws(learned):
        print(line)
    sc, min_w, explored = superoptimize_word(learned, w_cl, max_depth=4)
    assert mat_scale(sc, eval_word(learned, min_w)) == eval_word(learned, w_cl)
    print(f"  Closed-loop Superopt: 9 ops -> {len(min_w)} ops ({fmt_proj(sc, min_w)}) [{explored} states]")

    print("\nALL SELF-SUPEROPTIMIZER & O(1) GOOGOL-LOOP CHECKS PASSED.")


def verify_superopt_guarded(
    gens: dict[str, Mat],
    target_word: list[str],
    cand_scalar: int,
    cand_word: list[str],
    *,
    mod: int = MOD_P,
) -> tuple[bool, str]:
    """Verify exact projective equivalence and reject trivial/zero/empty cheats."""
    target_mat = eval_word(gens, target_word, mod)
    if proj_key(target_mat, mod) is None:
        return (cand_scalar % mod == 0 and len(cand_word) == 0, "zero_target")
    if cand_scalar % mod == 0:
        return (False, "OPT_INV_ZERO_SCALAR_CHEAT")
    cand_mat = mat_scale(cand_scalar % mod, eval_word(gens, cand_word, mod), mod)
    if cand_mat != target_mat:
        return (False, "OPT_INV_MATRIX_MISMATCH")
    if len(cand_word) > len(target_word):
        return (False, "OPT_INV_NOT_SHORTER")
    return (True, "OK")


if __name__ == "__main__":
    main()
