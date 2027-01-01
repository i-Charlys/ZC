#!/usr/bin/env python3
"""Every contracted ZC function with a fully proved ``ensures`` found in the repository.

Sources: ``.zc`` files, ```zc blocks in the docs, and program strings in tests/*.py.
"""
from __future__ import annotations

import ast
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from zclang import driver  # noqa: E402


def programs():
    for p in sorted(ROOT.rglob("*.zc")):
        if "experiments" not in p.parts:
            yield str(p.relative_to(ROOT)), p.read_text(encoding="utf-8")
    for p in sorted([*ROOT.glob("docs/*.md"), ROOT / "README.md", *ROOT.glob("skills/**/*.md")]):
        for i, block in enumerate(re.findall(r"```zc\n(.*?)```", p.read_text(encoding="utf-8"), re.S)):
            yield f"{p.relative_to(ROOT)}#{i}", block
    for p in sorted((ROOT / "tests").glob("*.py")):
        tree = ast.parse(p.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, str) and "fn " in node.value:
                yield f"tests/{p.name}:{node.lineno}", node.value


def check(source):
    """``(status by function, None)`` or ``(None, error codes)``."""
    try:
        rep = driver.compile_source(source, filename="m.zc", check_only=True, dump_analysis=True, emit_lib=True)[2]
    except Exception as exc:
        return None, [d.code for d in getattr(exc, "diagnostics", [])] or [type(exc).__name__]
    status = {}
    for ob in rep["contracts"]["obligations"]:
        status.setdefault(ob["fn"], []).append((ob["kind"], ob["status"]))
    return status, None


def corpus():
    """Yields ``(origin, source, fn_name)``; also returns counts through ``stats``."""
    seen, out = set(), []
    stats = {"programs_with_ensures": 0, "not_compiling": 0, "ensures_functions": 0, "unproved_ensures": 0}
    for origin, source in programs():
        if "ensures" not in source:
            continue
        stats["programs_with_ensures"] += 1
        status, _ = check(source)
        if status is None:
            stats["not_compiling"] += 1
            continue
        prog = driver.parse_source(source, filename="m.zc")
        for item in prog.items:
            if type(item).__name__ != "FnDef" or not item.ensures:
                continue
            text = source[item.span.start_offset: item.span.end_offset]
            key = re.sub(r"\s+", "", text)
            if key in seen:
                continue
            seen.add(key)
            stats["ensures_functions"] += 1
            obs = status.get(item.name, [])
            if obs and all(s == "PROVED_FARKAS" for _, s in obs):
                out.append((origin, source, item.name))
            else:
                stats["unproved_ensures"] += 1
    return out, stats


if __name__ == "__main__":
    driver._load_compiler_imports()
    found, stats = corpus()
    print(stats, len(found))
    for origin, source, name in found:
        prog = driver.parse_source(source, filename="m.zc")
        f = next(x for x in prog.items if type(x).__name__ == "FnDef" and x.name == name)
        head = source[f.span.start_offset: f.body.span.start_offset]
        print(f"{origin:45} {' '.join(head.split())[:150]}  | body {f.body.span.end_offset - f.body.span.start_offset}")
