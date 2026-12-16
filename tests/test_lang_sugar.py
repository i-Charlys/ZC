#!/usr/bin/env python3
"""Regression tests for parser-level language sugar (zclang/desugar.py):
defer, type aliases, qualified imports, for-in over arrays, open slices,
switch or-patterns. Each program must pass --strict-syntax, `zc fmt --check`
and return the expected exit code."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC = str(ROOT / "bin" / "zc")

CASES = {
    "defer_lifo_and_return_order": ("""fn f(log: i64[]) -> i64 {
    log[0] = 1
    defer {
        log[0] = log[0] * 10 + 2
    }
    defer {
        log[0] = log[0] * 10 + 3
    }
    return log[0]
}

fn main() -> i64 {
    log: i64[1] := [0]
    r := f(log)
    return r * 1000 + log[0]
}
""", 1132, None),
    "defer_in_loop_next": ("""fn main() -> i64 {
    acc: i64 := 0
    for i in 0..4 {
        defer {
            acc = acc + 1
        }
        if i == 2 {
            next
        }
        acc = acc + 10
    }
    return acc
}
""", 34, None),
    "type_alias": ("""type Meters = i64

fn twice(m: Meters) -> Meters {
    return m * 2
}

fn main() -> i64 {
    d: Meters := 21
    return twice(d)
}
""", 42, None),
    "for_in_and_open_slices": ("""fn main() -> i64 {
    arr: i64[5] := [1, 2, 3, 4, 5]
    s: i64 := 0
    for x in arr {
        s = s + x
    }
    for y in arr[3..] {
        s = s + y
    }
    for z in arr[..2] {
        s = s - z
    }
    return s
}
""", 21, None),
    "switch_or_pattern": ("""fn kind(n: i64) -> i64 {
    return switch n {
        1 | 2 | 3 => 10,
        4 | 5 => 20,
        _ => 30,
    }
}

fn main() -> i64 {
    return kind(2) + kind(5) + kind(9)
}
""", 60, None),
}


def run(name: str, src: str, want_rc: int, td: pathlib.Path) -> None:
    p = td / f"{name}.zc"
    p.write_text(src, encoding="utf-8")
    f = subprocess.run([sys.executable, ZC, "fmt", "--check", str(p)], capture_output=True, text=True)
    assert f.returncode == 0, f"{name}: not fmt-canonical\n{f.stdout}{f.stderr}"
    exe = td / name
    c = subprocess.run([sys.executable, ZC, "--strict-syntax", str(p), "-o", str(exe)], capture_output=True, text=True)
    assert c.returncode == 0, f"{name}: compile failed\n{c.stderr}"
    r = subprocess.run([str(exe)], capture_output=True, text=True)
    exp = want_rc if sys.platform == "win32" else (want_rc % 256)
    assert r.returncode == exp, f"{name}: rc={r.returncode} want {exp}\n{r.stderr}"


def main() -> int:
    with tempfile.TemporaryDirectory() as t:
        td = pathlib.Path(t)
        for name, (src, rc, alt) in CASES.items():
            run(name, src, alt if alt is not None else rc, td)
            print(f"PASS {name}")
        # qualified import with alias
        (td / "mathx.zc").write_text("pub fn sq(x: i64) -> i64 {\n    return x * x\n}\n", encoding="utf-8")
        run("qualified_import", 'import "mathx.zc" as m\n\nfn main() -> i64 {\n    return m.sq(7)\n}\n', 49, td)
        print("PASS qualified_import")
    print("ALL LANG SUGAR TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
