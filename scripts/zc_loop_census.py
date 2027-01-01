#!/usr/bin/env python3
"""Sort the loops of C sources by what a ZC port would need to accept them.

Syntactic estimate (tree-sitter), not a proof. Needs `tree_sitter` and
`tree_sitter_c`.

  counted   `for` over a range whose counter and bound the body leaves alone
            -> accepted today as `for i in a..b`
  variant   a variable of the condition only moves one way (++, --, >>=, ...)
            -> a `decreases` clause can be written
  forever   `for (;;)`, `while (1)` -> service loop or exit by `break`
  data      the exit depends on memory or a call (lists, probing, polling)
            -> needs an invariant, a step budget or cycle detection
"""

from __future__ import annotations

import argparse
import collections
import re
import sys
from pathlib import Path

import tree_sitter_c
from tree_sitter import Language, Node, Parser

PARSER = Parser(Language(tree_sitter_c.language()))
LOOPS = ("for_statement", "while_statement", "do_statement")
WAITS = re.compile(rb"\b(recv\w*|accept\w*|select|poll|epoll_wait|sleep|usleep|nanosleep|pthread_cond_wait|"
                   rb"io_uring_wait_cqe|WaitForSingleObject|Sleep|read)\s*\(")


def walk(node: Node):
    stack = [node]
    while stack:
        n = stack.pop()
        yield n
        stack.extend(n.children)


def text(n: Node | None) -> str:
    return n.text.decode(errors="replace") if n is not None else ""


def names(n: Node | None) -> set[str]:
    return {text(c) for c in walk(n)} if n is None else {text(c) for c in walk(n) if c.type == "identifier"}


def writes(n: Node | None) -> dict[str, set[str]]:
    """name -> the ways it is written under `n` ('up', 'down', 'other')."""
    out: dict[str, set[str]] = collections.defaultdict(set)
    if n is None:
        return out
    for c in walk(n):
        if c.type == "update_expression":
            target = c.child_by_field_name("argument")
            if target is not None and target.type == "identifier":
                out[text(target)].add("up" if "++" in text(c) else "down")
        elif c.type == "assignment_expression":
            left, right = c.child_by_field_name("left"), c.child_by_field_name("right")
            op = text(c.child_by_field_name("operator"))
            if left is None or left.type != "identifier":
                continue
            name, rhs = text(left), text(right).replace(" ", "")
            if op in ("+=", "<<="):
                out[name].add("up")
            elif op in ("-=", ">>=", "/=", "%="):
                out[name].add("down")
            elif op == "&=" and rhs in (f"{name}-1", f"({name}-1)"):
                out[name].add("down")
            elif op == "=" and re.fullmatch(rf"{re.escape(name)}\+\w+", rhs):
                out[name].add("up")
            elif op == "=" and re.fullmatch(rf"{re.escape(name)}(-|>>|/)\w+", rhs):
                out[name].add("down")
            elif op == "=" and re.fullmatch(r"\w*mid\w*(\+1|-1)?", rhs):
                out[name].add("halve")
            else:
                out[name].add("other")
    return out


def classify(loop: Node) -> str:
    cond = loop.child_by_field_name("condition")
    body = loop.child_by_field_name("body")
    update = loop.child_by_field_name("update")
    plain = text(cond).strip("() ")
    if loop.type == "do_statement" and plain in ("0", "false"):
        return "not a loop"
    if cond is None or plain in ("1", "true", ";;"):
        return "forever"
    body_w, update_w = writes(body), writes(update)
    cond_w = writes(cond)
    if loop.type == "for_statement" and update is not None and cond.type == "binary_expression":
        left, right = cond.child_by_field_name("left"), cond.child_by_field_name("right")
        op = text(cond.child_by_field_name("operator"))
        if left is not None and left.type == "identifier" and op in ("<", "<=", ">", ">=", "!="):
            iv = text(left)
            steady = not body_w.get(iv) and not (names(right) & set(body_w))
            calls = any(c.type == "call_expression" for c in walk(right))
            if steady and not calls and update_w.get(iv) and update_w[iv] <= {"up", "down"}:
                return "counted"
    every: dict[str, set[str]] = collections.defaultdict(set)
    for w in (body_w, update_w, cond_w):
        for name, kinds in w.items():
            every[name] |= kinds
    for name in names(cond):
        kinds = every.get(name)
        if kinds and (kinds <= {"up"} or kinds <= {"down"} or kinds <= {"halve", "up", "down"} and "halve" in kinds):
            return "variant"
    return "data"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("roots", nargs="+", type=Path)
    ap.add_argument("--examples", type=int, default=0, help="print N examples per class")
    args = ap.parse_args()
    total: collections.Counter = collections.Counter()
    detail: collections.Counter = collections.Counter()
    examples: dict[str, list[str]] = collections.defaultdict(list)
    for root in args.roots:
        per: collections.Counter = collections.Counter()
        for path in sorted(root.rglob("*.[ch]")):
            tree = PARSER.parse(path.read_bytes())
            for node in walk(tree.root_node):
                if node.type not in LOOPS:
                    continue
                kind = classify(node)
                if kind == "not a loop":
                    continue
                per[kind] += 1
                body = node.child_by_field_name("body")
                if kind == "forever":
                    detail["forever: waits on I/O"] += bool(WAITS.search(node.text))
                if kind == "data":
                    calls = body is not None and any(c.type == "call_expression" for c in walk(node))
                    detail["data: no call in the loop"] += not calls
                if len(examples[kind]) < args.examples:
                    examples[kind].append(f"{path}:{node.start_point[0] + 1}: {text(node).splitlines()[0][:100]}")
        print(f"{root.name:10} " + "  ".join(f"{k}={per[k]}" for k in ("counted", "variant", "forever", "data")))
        total += per
    n = sum(total.values())
    print("total", n, "  ".join(f"{k}={total[k]} ({100 * total[k] // max(n, 1)}%)" for k in ("counted", "variant", "forever", "data")))
    print(dict(detail))
    for kind, lines in examples.items():
        print(f"--- {kind}", *lines, sep="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
