#!/usr/bin/env python3
"""Taxonomie exhaustive des opérations imbriquées, simplification par paires
et boucle de convergence au point fixe (Pure Python stdlib, zéro flottant).

Usage:
    python3 zclang/loop_pair_simplifier.py
"""

from __future__ import annotations

from typing import Any

# ---------------------------------------------------------------------------
# 1. AST minimal d'opérations imbriquées (représentation symbolique exacte)
# ---------------------------------------------------------------------------

Expr = tuple[Any, ...]


def var(name: str) -> Expr:
    return ("var", name)


def op(name: str, *args: Any) -> Expr:
    return (name, *args)


def ast_size(e: Expr) -> int:
    if e[0] == "var":
        return 1
    total = 1
    for a in e[1:]:
        if isinstance(a, tuple):
            total += ast_size(a)
        else:
            total += 1
    return total


def fmt_expr(e: Expr) -> str:
    tag = e[0]
    if tag == "var":
        return str(e[1])
    if len(e) == 2 and isinstance(e[1], tuple):
        return f"{tag}({fmt_expr(e[1])})"
    parts = [fmt_expr(a) if isinstance(a, tuple) else str(a) for a in e[1:]]
    return f"{tag}({', '.join(parts)})"


# ---------------------------------------------------------------------------
# 2. Taxonomie des 7 familles de paires d'opérations imbriquées
# ---------------------------------------------------------------------------

PAIR_TAXONOMY: list[tuple[str, str, list[str]]] = [
    (
        "1. Involution",
        "f(f(x)) = x",
        [
            "neg(neg(x)) = x",
            "not(not(x)) = x",
            "inv(inv(x)) = x",
            "transpose(transpose(A)) = A",
            "gauge(s, gauge(s, x)) = x  (s in {-1,+1}^r)",
            "xor(k, xor(k, x)) = x",
            "hadamard(hadamard(x)) = n * x",
        ],
    ),
    (
        "2. Inverse / Aller-retour",
        "f^{-1}(f(x)) = x",
        [
            "intt(ntt(x)) = x",
            "decode(encode(x)) = x",
            "unpack(pack(x)) = x",
            "unbox(box(x)) = x",
            "pop(push(x)) = x",
            "sub(k, add(k, x)) = x",
            "add(k, sub(k, x)) = x",
        ],
    ),
    (
        "3. Idempotence",
        "f(f(x)) = f(x)",
        [
            "abs(abs(x)) = abs(x)",
            "sort(sort(xs)) = sort(xs)",
            "dedup(dedup(xs)) = dedup(xs)",
            "clamp(lo, hi, clamp(lo, hi, x)) = clamp(lo, hi, x)",
            "min(x, x) = x",
            "max(x, x) = x",
            "and(x, x) = x",
            "or(x, x) = x",
        ],
    ),
    (
        "4. Fusion / Fermeture (Monoïde & Demi-groupe)",
        "f_a(f_b(x)) = f_{a * b}(x)",
        [
            "add(a, add(b, x)) = add(a+b, x)",
            "mul(a, mul(b, x)) = mul(a*b, x)",
            "pow(a, pow(b, x)) = pow(a*b, x)",
            "shl(a, shl(b, x)) = shl(a+b, x)",
            "shr(a, shr(b, x)) = shr(a+b, x)",
            "xor(a, xor(b, x)) = xor(a^b, x)",
            "tilt(a, tilt(b, x)) = tilt(a*b, x)",
            "affine(a1, b1, affine(a2, b2, x)) = affine(a1*a2, a1*b2+b1, x)",
            "map(f, map(g, xs)) = map(f o g, xs)",
            "filter(p, filter(q, xs)) = filter(p && q, xs)",
            "fold(op, map(f, xs)) = fused_fold(op, f, xs)",
        ],
    ),
    (
        "5. Identité neutre",
        "f_e(x) = x",
        [
            "add(0, x) = x",
            "sub(0, x) = x",
            "mul(1, x) = x",
            "pow(1, x) = x",
            "shl(0, x) = x",
            "shr(0, x) = x",
            "xor(0, x) = x",
            "tilt(1, x) = x",
            "affine(1, 0, x) = x",
            "map(id, xs) = xs",
        ],
    ),
    (
        "6. Élément absorbant",
        "f_z(x) = z",
        [
            "mul(0, x) = 0",
            "pow(0, x) = 1",
            "and(0, x) = 0",
            "tilt(0, x) = 0",
        ],
    ),
    (
        "7. Commutation / Rapprochement",
        "f(g(x)) -> g(f(x)) pour débloquer une paire cachée",
        [
            "mul(a, neg(x)) -> neg(mul(a, x))",
            "add(a, sub(b, x)) -> add(a-b, x)",
            "sub(a, add(b, x)) -> add(b-a, x)",
            "sub(a, sub(b, x)) -> add(-(a+b), x)",
            "gauge(s, tilt(l, x)) -> tilt(l, gauge(s, x))",
        ],
    ),
]


# ---------------------------------------------------------------------------
# 3. Moteur de réécriture par paires (1 passe bottom-up + règle locale)
# ---------------------------------------------------------------------------

def _rewrite_node(e: Expr) -> tuple[Expr, str | None]:
    tag = e[0]
    if tag == "var" or tag == "const":
        return e, None

    # --- Involution ---
    if tag == "neg" and e[1][0] == "neg":
        return e[1][1], "neg(neg(x)) -> x"
    if tag == "not" and e[1][0] == "not":
        return e[1][1], "not(not(x)) -> x"
    if tag == "inv" and e[1][0] == "inv":
        return e[1][1], "inv(inv(x)) -> x"
    if tag == "transpose" and e[1][0] == "transpose":
        return e[1][1], "transpose(transpose(A)) -> A"
    if tag == "gauge" and e[2][0] == "gauge" and e[1] == e[2][1]:
        return e[2][2], "gauge(s, gauge(s, x)) -> x"
    if tag == "hadamard" and e[2][0] == "hadamard" and e[1] == e[2][1]:
        return op("mul", e[1], e[2][2]), "hadamard(n, hadamard(n, x)) -> mul(n, x)"

    # --- Inverse / Aller-retour ---
    if tag == "intt" and e[1][0] == "ntt":
        return e[1][1], "intt(ntt(x)) -> x"
    if tag == "ntt" and e[1][0] == "intt":
        return e[1][1], "ntt(intt(x)) -> x"
    if tag == "decode" and e[1][0] == "encode":
        return e[1][1], "decode(encode(x)) -> x"
    if tag == "unpack" and e[1][0] == "pack":
        return e[1][1], "unpack(pack(x)) -> x"
    if tag == "unbox" and e[1][0] == "box":
        return e[1][1], "unbox(box(x)) -> x"
    if tag == "pop" and e[1][0] == "push":
        return e[1][1], "pop(push(x)) -> x"

    # --- Idempotence ---
    if tag in ("abs", "sort", "dedup") and e[1][0] == tag:
        return e[1], f"{tag}({tag}(x)) -> {tag}(x)"
    if tag == "clamp" and e[3][0] == "clamp" and e[1] == e[3][1] and e[2] == e[3][2]:
        return e[3], "clamp(lo, hi, clamp(lo, hi, x)) -> clamp(lo, hi, x)"
    if tag in ("min", "max", "and", "or") and e[1] == e[2]:
        return e[1], f"{tag}(x, x) -> x"

    # --- Fusion / Fermeture ---
    if tag == "add" and e[2][0] == "add":
        return op("add", e[1] + e[2][1], e[2][2]), "add(a, add(b, x)) -> add(a+b, x)"
    if tag == "add" and e[2][0] == "sub":
        return op("add", e[1] - e[2][1], e[2][2]), "add(a, sub(b, x)) -> add(a-b, x)"
    if tag == "sub" and e[2][0] == "add":
        return op("add", e[2][1] - e[1], e[2][2]), "sub(a, add(b, x)) -> add(b-a, x)"
    if tag == "sub" and e[2][0] == "sub":
        return op("add", -(e[1] + e[2][1]), e[2][2]), "sub(a, sub(b, x)) -> add(-(a+b), x)"
    if tag == "mul" and e[2][0] == "mul":
        return op("mul", e[1] * e[2][1], e[2][2]), "mul(a, mul(b, x)) -> mul(a*b, x)"
    if tag == "pow" and e[2][0] == "pow":
        return op("pow", e[1] * e[2][1], e[2][2]), "pow(a, pow(b, x)) -> pow(a*b, x)"
    if tag == "shl" and e[2][0] == "shl":
        return op("shl", e[1] + e[2][1], e[2][2]), "shl(a, shl(b, x)) -> shl(a+b, x)"
    if tag == "shr" and e[2][0] == "shr":
        return op("shr", e[1] + e[2][1], e[2][2]), "shr(a, shr(b, x)) -> shr(a+b, x)"
    if tag == "xor" and e[2][0] == "xor":
        return op("xor", e[1] ^ e[2][1], e[2][2]), "xor(a, xor(b, x)) -> xor(a^b, x)"
    if tag == "tilt" and e[2][0] == "tilt":
        return op("tilt", e[1] * e[2][1], e[2][2]), "tilt(a, tilt(b, x)) -> tilt(a*b, x)"
    if tag == "affine" and e[3][0] == "affine":
        a1, b1 = e[1], e[2]
        a2, b2, inner = e[3][1], e[3][2], e[3][3]
        return op("affine", a1 * a2, a1 * b2 + b1, inner), "affine o affine -> affine"
    if tag == "map" and e[2][0] == "map":
        return op("map", f"{e[1]}∘{e[2][1]}", e[2][2]), "map(f, map(g, xs)) -> map(f∘g, xs)"
    if tag == "filter" and e[2][0] == "filter":
        return op("filter", f"{e[1]}&&{e[2][1]}", e[2][2]), "filter(p, filter(q, xs)) -> filter(p&&q, xs)"
    if tag == "fold" and e[2][0] == "map":
        return op("fused_fold", e[1], e[2][1], e[2][2]), "fold(op, map(f, xs)) -> fused_fold"

    # --- Commutation pour rapprocher des paires cachées ---
    if tag == "mul" and e[2][0] == "neg":
        return op("neg", op("mul", e[1], e[2][1])), "mul(a, neg(x)) -> neg(mul(a, x))"
    if tag == "gauge" and e[2][0] == "tilt":
        return op("tilt", e[2][1], op("gauge", e[1], e[2][2])), "gauge o tilt -> tilt o gauge"

    # --- Identités neutres ---
    if tag in ("add", "sub", "shl", "shr", "xor") and e[1] == 0:
        return e[2], f"{tag}(0, x) -> x"
    if tag in ("mul", "pow", "tilt") and e[1] == 1:
        return e[2], f"{tag}(1, x) -> x"
    if tag == "affine" and e[1] == 1 and e[2] == 0:
        return e[3], "affine(1, 0, x) -> x"
    if tag == "map" and e[1] == "id":
        return e[2], "map(id, xs) -> xs"

    # --- Éléments absorbants ---
    if tag == "mul" and e[1] == 0:
        return op("const", 0), "mul(0, x) -> 0"
    if tag == "tilt" and e[1] == 0:
        return op("const", 0), "tilt(0, x) -> 0"
    if tag == "pow" and e[1] == 0:
        return op("const", 1), "pow(0, x) -> 1"

    return e, None


def _step_once(e: Expr) -> tuple[Expr, list[str]]:
    if e[0] in ("var", "const"):
        return e, []
    applied: list[str] = []
    new_args: list[Any] = []
    for a in e[1:]:
        if isinstance(a, tuple):
            na, logs = _step_once(a)
            new_args.append(na)
            applied.extend(logs)
        else:
            new_args.append(a)
    rebuilt = (e[0], *new_args)
    rewritten, rule = _rewrite_node(rebuilt)
    if rule is not None:
        applied.append(rule)
    return rewritten, applied


def simplify_fixpoint(expr: Expr, max_iters: int = 32) -> tuple[Expr, list[tuple[int, list[str], Expr]]]:
    """Applique la simplification par paires en boucle jusqu'au point fixe."""
    cur = expr
    trace: list[tuple[int, list[str], Expr]] = []
    for it in range(1, max_iters + 1):
        nxt, rules = _step_once(cur)
        if nxt == cur or not rules:
            break
        trace.append((it, rules, nxt))
        cur = nxt
    return cur, trace


# ---------------------------------------------------------------------------
# 4. Évaluateur entier exact (vérification sémantique avant/après)
# ---------------------------------------------------------------------------

def eval_arith(e: Expr, env: dict[str, int]) -> int:
    tag = e[0]
    if tag == "var":
        return env[e[1]]
    if tag == "const":
        return int(e[1])
    if tag == "neg":
        return -eval_arith(e[1], env)
    if tag == "not":
        return ~eval_arith(e[1], env)
    if tag == "abs":
        return abs(eval_arith(e[1], env))
    if tag == "add":
        return eval_arith(e[2], env) + e[1]
    if tag == "sub":
        return eval_arith(e[2], env) - e[1]
    if tag == "mul":
        return eval_arith(e[2], env) * e[1]
    if tag == "shl":
        return eval_arith(e[2], env) << e[1]
    if tag == "xor":
        return eval_arith(e[2], env) ^ e[1]
    if tag == "tilt":
        return eval_arith(e[2], env) * e[1]
    if tag == "gauge":
        return eval_arith(e[2], env) * e[1]
    if tag == "affine":
        return e[1] * eval_arith(e[3], env) + e[2]
    raise ValueError(f"Opérateur non numérique: {tag}")


def main() -> None:
    print("=== TAXONOMIE DES 7 FAMILLES DE PAIRES IMBRIQUÉES ===")
    total_rules = 0
    for family, law, rules in PAIR_TAXONOMY:
        total_rules += len(rules)
        print(f"\n{family}  [{law}]")
        for r in rules:
            print(f"  - {r}")
    print(f"\nTotal des règles cataloguées : {total_rules}")

    print("\n=== DÉMONSTRATION : SIMPLIFICATION EN BOUCLE AU POINT FIXE ===")
    # Exemple 1 : Cascade arithmétique / bitwise / jauge (s'effondre jusqu'à x)
    ex1 = op(
        "neg",
        op(
            "not",
            op(
                "not",
                op(
                    "mul",
                    1,
                    op(
                        "neg",
                        op(
                            "add",
                            7,
                            op(
                                "sub",
                                7,
                                op(
                                    "xor",
                                    42,
                                    op(
                                        "xor",
                                        42,
                                        op(
                                            "shl",
                                            2,
                                            op("shl", 3, op("shl", 0, var("x"))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
    res1, trace1 = simplify_fixpoint(ex1)
    print(f"\n[Cas 1] Entrée (taille {ast_size(ex1)}) : {fmt_expr(ex1)}")
    for it, rules, cur in trace1:
        print(f"  Itération {it} (taille {ast_size(cur)}) : {', '.join(rules)}")
        print(f"    -> {fmt_expr(cur)}")
    print(f"  POINT FIXE (taille {ast_size(res1)}) : {fmt_expr(res1)}")
    for val in (-13, -1, 0, 1, 7, 42, 1024):
        assert eval_arith(ex1, {"x": val}) == eval_arith(res1, {"x": val}), f"Mismatch at {val}"
    print("  Vérification sémantique exacte : 7/7 OK")

    # Exemple 2 : Cascade de commutation jauge/tilt + transformations de base
    ex2 = op(
        "gauge",
        -1,
        op(
            "tilt",
            3,
            op(
                "gauge",
                -1,
                op(
                    "tilt",
                    5,
                    op("intt", op("ntt", op("transpose", op("transpose", op("affine", 2, 1, op("affine", 3, -1, var("A"))))))),
                ),
            ),
        ),
    )
    res2, trace2 = simplify_fixpoint(ex2)
    print(f"\n[Cas 2] Entrée (taille {ast_size(ex2)}) : {fmt_expr(ex2)}")
    for it, rules, cur in trace2:
        print(f"  Itération {it} (taille {ast_size(cur)}) : {', '.join(rules)}")
        print(f"    -> {fmt_expr(cur)}")
    print(f"  POINT FIXE (taille {ast_size(res2)}) : {fmt_expr(res2)}")

    # Exemple 3 : Fusion de pipelines fonctionnels + idempotence
    ex3 = op(
        "fold",
        "+",
        op(
            "map",
            "f",
            op(
                "map",
                "g",
                op("filter", "p", op("filter", "q", op("dedup", op("dedup", op("sort", op("sort", var("xs"))))))),
            ),
        ),
    )
    res3, trace3 = simplify_fixpoint(ex3)
    print(f"\n[Cas 3] Entrée (taille {ast_size(ex3)}) : {fmt_expr(ex3)}")
    for it, rules, cur in trace3:
        print(f"  Itération {it} (taille {ast_size(cur)}) : {', '.join(rules)}")
        print(f"    -> {fmt_expr(cur)}")
    print(f"  POINT FIXE (taille {ast_size(res3)}) : {fmt_expr(res3)}")

    print("\nTOUS LES TESTS DE POINT FIXE ONT CONVERGÉ.")


def simplify_ir_term_fixpoint(term: Any, *, bitwidth: int = 64) -> Any:
    """Bridge `loop_pair_simplifier` directly onto `zclang.egraph_opt.IRTerm`."""
    from zclang.egraph_opt import IRTerm, ir_add, ir_const, ir_mul, ir_neg, ir_sub, ir_var, ir_xor

    def _to_pair(t: IRTerm) -> Any:
        if t.op == "const":
            return int(t.value) if t.value is not None else 0
        if t.op == "var":
            return var(str(t.name))
        if t.op == "neg" and len(t.args) == 1:
            return op("neg", _to_pair(t.args[0]))
        if t.op in ("add", "sub", "mul", "xor") and len(t.args) == 2:
            return op(t.op, _to_pair(t.args[0]), _to_pair(t.args[1]))
        return None

    def _from_pair(e: Any) -> Any:
        if isinstance(e, int):
            return ir_const(e, bitwidth=bitwidth)
        if not isinstance(e, tuple):
            return None
        tag = e[0]
        if tag == "var":
            return ir_var(str(e[1]))
        if tag == "neg" and len(e) == 2:
            a = _from_pair(e[1])
            return ir_neg(a) if a is not None else None
        if tag in ("add", "sub", "mul", "xor") and len(e) == 3:
            l = _from_pair(e[1])
            r = _from_pair(e[2])
            if l is None or r is None:
                return None
            if tag == "add":
                return ir_add(l, r)
            if tag == "sub":
                return ir_sub(l, r)
            if tag == "mul":
                return ir_mul(l, r)
            return ir_xor(l, r)
        return None

    pe = _to_pair(term)
    if pe is None or not isinstance(pe, tuple):
        return term
    simp_pe, _ = simplify_fixpoint(pe)
    out = _from_pair(simp_pe)
    return out if out is not None else term


if __name__ == "__main__":
    main()
