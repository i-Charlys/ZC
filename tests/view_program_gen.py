"""Random programs that keep views over changing tables and compare each one,
after `sync`, with the same question asked by a loop over the rows.

`program(seed)` returns ZC source whose `main` returns 0 when every comparison held.
"""

from __future__ import annotations

import random

COLS = "k: i64, v: i64, n: i32, p: P, path: [i64; 4]"

def gi(r, p, d):
    """an i64 expression that stays small: p is the row prefix"""
    leaf = [f"{p}k", f"{p}v", f"({p}n as i64)", f"{p}p.x", f"({p}p.y as i64)",
            f"{p}path[{r.randrange(4)}]", f"{p}path[{p}k % 4]", str(r.randrange(0, 20)), "LIMIT"]
    if d <= 0 or r.random() < 0.4:
        return r.choice(leaf)
    c = r.randrange(6)
    if c == 0: return f"({gi(r,p,d-1)} + {gi(r,p,d-1)})"
    if c == 1: return f"({gi(r,p,d-1)} - {gi(r,p,d-1)})"
    if c == 2: return f"(({gi(r,p,d-1)}) % {r.randrange(2,9)})"
    if c == 3: return f"({gb(r,p,d-1)} ? {gi(r,p,d-1)} : {gi(r,p,d-1)})"
    if c == 4: return f"(-{gi(r,p,d-1)})"
    return f"(({gi(r,p,d-1)}) / {r.randrange(1,5)})"

def gb(r, p, d):
    c = r.randrange(6) if d > 0 else 0
    op = r.choice(["<", "<=", ">", ">=", "==", "!="])
    if c <= 1: return f"({gi(r,p,d-1)} {op} {gi(r,p,d-1)})"
    if c == 2: return f"({gb(r,p,d-1)} && {gb(r,p,d-1)})"
    if c == 3: return f"({gb(r,p,d-1)} || {gb(r,p,d-1)})"
    if c == 4: return f"(!{gb(r,p,d-1)})"
    return f"({gi(r,p,d-1)} {r.choice(['<','<='])} {gi(r,p,d-1)} {r.choice(['<','<='])} {gi(r,p,d-1)})"

def program(seed):
    r = random.Random(seed)
    E = {}
    def both(name, f):
        st = r.getstate(); v = f(""); r.setstate(st); w = f("r.")
        E[name] = (v, w)
    both("sw", lambda p: gb(r, p, 2)); both("sv", lambda p: gi(r, p, 2))
    both("gk", lambda p: f"(({gi(r,p,1)}) % 5)"); both("gw", lambda p: gb(r, p, 2)); both("gv", lambda p: gi(r, p, 2))
    both("mw", lambda p: gb(r, p, 2)); both("mv", lambda p: gi(r, p, 2))
    both("xv", lambda p: gi(r, p, 2))
    st = r.getstate(); ja = gb(r, "a.", 1); r.setstate(st); jar = gb(r, "r.", 1)
    st = r.getstate(); jb = gb(r, "b.", 1); r.setstate(st); jbr = gb(r, "s.", 1)
    def row():
        return (f"{r.randrange(8)}, {r.randrange(-20,20)}, {r.randrange(-9,9)}i32, "
                f"P {{ x: {r.randrange(-9,9)}, y: {r.randrange(-9,9)}i32 }}, "
                f"[{r.randrange(9)}, {r.randrange(9)}, {r.randrange(9)}, {r.randrange(9)}]")
    out = [f"""struct P {{ x: i64, y: i32 }}
const LIMIT: i64 := 7

table T [cap 64] {{
    state A {{ {COLS} }}
    state B {{ {COLS} }}
}}
table U [cap 64] {{ {COLS} }}

incremental view S := from T.A where {E['sw'][0]} sum({E['sv'][0]})
incremental view G := from T.A where {E['gw'][0]} group_by {E['gk'][0]} sum({E['gv'][0]})
incremental view C := from T.A group_by k count()
incremental view Mn := from T.A where {E['mw'][0]} min({E['mv'][0]})
incremental view Mx := from T.B max({E['xv'][0]})
incremental view J := join a in T.A, b in U on a.k == b.k where {ja} and {jb}

fn check_s() -> bool {{
    acc: i64 := 0
    rows: i64 := 0
    for r in T.A {{
        if {E['sw'][1]} {{ acc += {E['sv'][1]}; rows += 1 }}
    }}
    S.get(0) == acc && S.count() == rows
}}
fn check_g() -> bool {{
    ok: bool := true
    groups: i64 := 0
    for key in -4..5 {{
        acc: i64 := 0
        rows: i64 := 0
        for r in T.A {{
            if {E['gw'][1]} {{
                if {E['gk'][1]} == key {{ acc += {E['gv'][1]}; rows += 1 }}
            }}
        }}
        if G.get(key) != acc {{ ok = false }}
        if rows > 0 {{ groups += 1 }}
    }}
    ok && G.count() == groups
}}
fn check_c() -> bool {{
    ok: bool := true
    for key in 0..12 {{
        rows: i64 := 0
        for r in T.A {{
            if r.k == key {{ rows += 1 }}
        }}
        if C.get(key) != rows {{ ok = false }}
    }}
    ok
}}
fn check_mn() -> bool {{
    best: i64 := 1000000000
    for r in T.A {{
        if {E['mw'][1]} {{
            x: i64 := {E['mv'][1]}
            if x < best {{ best = x }}
        }}
    }}
    if best == 1000000000 {{ best = 0 }}
    Mn.min() == best
}}
fn check_mx() -> bool {{
    best: i64 := -1000000000
    for r in T.B {{
        x: i64 := {E['xv'][1]}
        if x > best {{ best = x }}
    }}
    if best == -1000000000 {{ best = 0 }}
    Mx.max() == best
}}
fn check_j() -> bool {{
    total: i64 := 0
    ok: bool := true
    for key in 0..12 {{
        n: i64 := 0
        for r in T.A {{
            if r.k == key && {jar} {{
                for s in U {{
                    if s.k == key && {jbr} {{ n += 1 }}
                }}
            }}
        }}
        if J.get(key) != n {{ ok = false }}
        total += n
    }}
    ok && J.count() == total
}}
fn check() -> i32 {{
    S.sync()
    G.sync()
    C.sync()
    Mn.sync()
    Mx.sync()
    J.sync()
    if !check_s() => return 1
    if !check_g() => return 2
    if !check_c() => return 3
    if !check_mn() => return 4
    if !check_mx() => return 5
    if !check_j() => return 6
    0
}}
"""]
    # mutations
    body = []
    live = {"A": 0, "B": 0, "U": 0}
    for _ in range(10):
        body.append(f"    T.spawn_A({row()})")
    for _ in range(4):
        body.append(f"    T.spawn_B({row()})")
    for _ in range(8):
        body.append(f"    U.spawn({row()})")
    snaps = 0
    patches = 0
    base = {}
    spawned = 22
    for step in range(28):
        st = r.choice("AAAB"); tab = f"T.{st}"
        if r.random() < 0.2: tab, st = "U", "U"
        pick = f"(r.k + {r.randrange(8)}) % {r.choice([2,3,4])} == 0"
        if r.random() < 0.3: pick = "true"
        c = r.randrange(19)
        val = f"({gi(r, 'r.', 1)}) % 10"
        writes = {
            0: f"r.v = {val}", 1: f"r.v += {r.randrange(-3,4)}", 2: f"r.n = (({val}) as i32)",
            3: f"r.p.x = {val}", 4: f"r.p.y = (({val}) as i32)", 5: f"r.path[{r.randrange(4)}] = (({val}) + 10) % 10",
            6: f"r.path[r.k % 4] = {r.randrange(9)}", 7: f"r.k = (r.k + {r.randrange(1,4)}) % 8",
            8: f"r.p = P {{ x: {val}, y: {r.randrange(5)}i32 }}", 9: f"r.path = [{r.randrange(9)}, 2, {r.randrange(9)}, 4]",
        }
        if c in writes:
            body.append(f"    for r in {tab} {{ if {pick} {{ {writes[c]} }} }}")
        elif c == 10 and spawned < 40:
            spawned += 1
            body.append(f"    T.spawn_{r.choice('AB')}({row()})" if r.random() < .7 else f"    U.spawn({row()})")
        elif c == 11 and st != "U":
            other = "B" if st == "A" else "A"
            body.append(f"    for r in {tab} {{ if {pick} {{ T.move_state(r.handle(), {st} -> {other}) }} }}")
        elif c == 12:
            t = "U" if st == "U" else "T"
            body.append(f"    for r in {tab} {{ if {pick} && r.v % 3 == 0 {{ {t}.delete(r.handle()) }} }}")
        elif c == 13 and snaps < 6:
            snaps += 1
            body.append(f"    s{snaps} := T.snapshot()")
        elif c == 14 and snaps:
            body.append(f"    T.restore(s{r.randrange(1, snaps+1)})")
        elif c == 16 and snaps and patches < 6:
            patches += 1
            base[patches] = r.randrange(1, snaps+1)
            body.append(f"    d{patches} := T.diff(s{base[patches]})")
        elif c == 17 and patches:
            n = r.randrange(1, patches+1)
            # a patch only means something on the rows it was taken from
            body.append(f"    T.restore(s{base[n]})\n    T.apply_patch(d{n})")
        elif c == 18:
            body.append(f"    for r in {tab} {{ if {pick} {{ x := r.path[1] + r.p.x; r.v = (x + r.path[r.k % 4]) % 10 }} }}")
        elif c == 15:
            body.append(f"    for r in {tab} {{ r.v = (r.v + r.k) % 10 }}")
        if r.random() < 0.35:
            body.append(f"    c{step} := check()\n    if c{step} != 0 => return c{step} + {step * 10}")
    body.append("    c99 := check()\n    if c99 != 0 => return c99")
    out.append("fn main() -> i32 {\n" + "\n".join(body) + "\n    return 0\n}\n")
    return "\n".join(out)
