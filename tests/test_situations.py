#!/usr/bin/env python3
"""Per-situation table loops (`zclang/situations.py`): same results as `--no-situations`, or no rewrite."""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import compile_source  # noqa: E402


def _build_and_run(src: str, td: Path, tag: str, **kw) -> str:
    out = td / tag
    rc, c_code, _, _ = compile_source(src, filename="s.zc", out_bin=str(out), emit_c_path=str(out) + ".c", **kw)
    assert rc == 0, f"{tag}: compile failed"
    p = subprocess.run([str(out)], capture_output=True, text=True)
    assert p.returncode == 0, f"{tag}: rc={p.returncode}\n{p.stdout}\n{p.stderr}"
    return p.stdout


def _same_as_per_row(src: str, cached_loops: int) -> str:
    with tempfile.TemporaryDirectory(prefix="zc_sit_") as d:
        td = Path(d)
        plain = _build_and_run(src, td, "plain", no_situations=True, opt="O3")
        cached = _build_and_run(src, td, "cached", opt="O3", extra_cflags=["-Wpedantic"])
        ubsan = "none" if sys.platform == "win32" else "ubsan"  # MinGW ships no libubsan
        checked = _build_and_run(src, td, "ubsan", opt="O1", sanitize=ubsan)
        c_code = (td / "cached.c").read_text()
        assert c_code.count("&& ZC_SIT_TRY(") == cached_loops, c_code.count("&& ZC_SIT_TRY(")
        assert "&& ZC_SIT_TRY(" not in (td / "plain.c").read_text()
        assert plain and plain == cached == checked, f"plain={plain!r} cached={cached!r} ubsan={checked!r}"
        return plain


# Conditional and compound writes, several column types, a recursive callee, a
# maintained view, and rows that change between two calls.
MIXED = """
import "std/io"

table Units [cap 5000] {
    state Alive { team: i64, hp: i32, tag: u8, boost: bool, out: i32, hits: i64, seen: u16 }
}

incremental view TeamOut := from Units.Alive where out > 0 group_by team sum(out)

fn depth(n: i32, salt: i32) -> i32 {
    if n <= 0 { return salt % 97 }
    (depth(n - 1, salt) * 7 + n) % 10007
}

phase Think
    reads(Units.Alive.hp, Units.Alive.tag, Units.Alive.boost, Units.Alive.hits)
    writes(Units.Alive.out, Units.Alive.hits, Units.Alive.seen)
{
    for e in Units.Alive {
        acc: i32 := depth(20, e.hp)
        for i in 0..12 {
            if i as i32 == e.hp % 5 { continue }
            if acc > 9000 { break }
            acc = (acc * 3 + i32(e.tag)) % 10007
        }
        if e.boost {
            e.out = acc
        }
        if acc % 3 == 0 {
            e.hits += 1
        }
        e.seen = (acc % 65000) as u16
    }
}

fn main() -> i64 {
    for i in 0..4000 {
        k := (i * 7919) % 300
        _h := Units.spawn_Alive(1 + (i % 4), (k % 50) as i32, (k / 50) as u8, (k % 7) < 3, -(i as i32), 0, 0u16)
    }
    TeamOut.sync()
    for t in 0..30 {
        run_phases(Think)
        TeamOut.sync()
        if t % 7 == 0 {
            for e in Units.Alive {
                e.hp = (e.hp + 1) % 60
            }
        }
    }
    s: i64 := 0
    i: i64 := 0
    for e in Units.Alive {
        i += 1
        s = (s *% 31) +% i64(e.out) +% e.hits *% 1000 +% i64(e.seen) +% i
    }
    print_i64("rows", s)
    for team in 1..5 {
        print_i64("team", TeamOut.get(team))
    }
    0
}
"""

# Floats are compared bit for bit: -0.0 and 0.0 are two situations.
FLOATS = """
import "std/io"

table P [cap 1024] {
    state On { x: f64, k: f32, out: f64, neg: i32 }
}

fn main() -> i64 {
    for i in 0..1000 {
        x := if i % 4 == 0 { 0.0 } else if i % 4 == 1 { -0.0 } else if i % 4 == 2 { 1.5 } else { -2.25 }
        _h := P.spawn_On(x, (i % 3) as f32, 0.0, 0)
    }
    for t in 0..4 {
        for e in P.On {
            acc: f64 := e.x
            for i in 0..16 {
                acc = acc * 0.5 + f64(e.k)
            }
            e.out = acc
            e.neg = if 1.0 / e.x < 0.0 { 1 } else { 0 }
        }
    }
    s: f64 := 0.0
    n: i64 := 0
    for e in P.On {
        s = s + e.out
        n += i64(e.neg)
    }
    print_i64("neg", n)
    print_i64("sum", (s * 1000.0) as i64)
    0
}
"""

# A different value on every row, and more situations than the cache holds: it
# gives up and computes per row.
ALL_DIFFERENT = """
import "std/io"

table N [cap 200000] {
    state On { a: u32, b: u32 }
}

fn main() -> i64 {
    for i in 0..150000 {
        _h := N.spawn_On(i as u32, 0u32)
    }
    for t in 0..6 {
        for e in N.On {
            acc: u32 := e.a
            for i in 0..20 {
                acc = (acc ^ (acc << 5)) +% (i as u32)
            }
            e.b = acc +% e.b
        }
    }
    s: u64 := 0u64
    for e in N.On {
        s = s +% u64(e.b)
    }
    print_i64("sum", (s % 1000000007u64) as i64)
    0
}
"""

# Each of these loops depends on something outside its own row.
REFUSED = """
import "std/io"

table U [cap 64] {
    state On { a: i32, b: i32 }
}

fn heavy(x: i32) -> i32 {
    acc: i32 := x
    for i in 0..40 {
        acc = (acc + i as i32) % 1000
    }
    acc
}

fn noisy(x: i32) -> i32 {
    print_i64("x", i64(x))
    heavy(x)
}

fn main() -> i64 {
    for i in 0..8 {
        _h := U.spawn_On(i as i32, 0)
    }
    k: i32 := 3
    total: i32 := 0
    for e in U.On {
        e.b = heavy(e.a) + k
    }
    for e in U.On {
        e.b = heavy(e.a)
        total += e.b
    }
    for e in U.On {
        e.b = noisy(e.a)
    }
    for e in U.On {
        if e.a > 2 { break }
        e.b = heavy(e.a)
    }
    for e in U.On {
        if e.a > 100 {
            k: i32 := 1
            e.b = k
        }
        e.b = heavy(e.a) + k
    }
    for e in U.On {
        e.b = e.a + 1
    }
    print_i64("total", i64(total))
    0
}
"""


# Phases that leave the rows untouched, interrupted at random by everything
# that looks at or changes the table: the totals must match the per-row build.
UNTOUCHED = """
import "std/io"

table Units [cap 4096] {
    state Alive { hp: i32, cd: u8, kind: u8, pos: i64, shield: f32 }
    state Dead { hp: i32, pos: i64 }
}

phase Tick
    reads(Units.Alive.hp, Units.Alive.cd)
    writes(Units.Alive.hp, Units.Alive.cd)
{
    for e in Units.Alive {
        if e.cd > 0u8 {
            e.cd = e.cd - 1u8
        } else {
            e.cd = 3u8
            if e.hp > 0 {
                e.hp = e.hp - 1
            }
        }
    }
}

phase Regen
    reads(Units.Alive.hp, Units.Alive.kind)
    writes(Units.Alive.hp, Units.Alive.shield)
{
    for e in Units.Alive {
        if e.kind == 1u8 && e.hp < 30 {
            e.hp += 2
        }
        acc: i32 := 0
        for i in 0..24 {
            acc = (acc + e.hp * 7 + i as i32) % 1009
        }
        e.shield = f32(acc % 10)
    }
}

fn total() -> i64 {
    s: i64 := 0
    i: i64 := 0
    for e in Units.Alive {
        i += 1
        s = (s *% 1000003) +% i64(e.hp) *% 31 +% i64(e.cd) *% 7 +% i64(e.kind) +% e.pos +% i64(e.shield as i32) +% i
    }
    for e in Units.Dead {
        s = (s *% 31) +% i64(e.hp) +% e.pos
    }
    s
}

fn main() -> i64 {
    first := Units.spawn_Alive(25, 1u8, 1u8, 1000, 0.0f32)
    second := Units.spawn_Alive(39, 2u8, 2u8, 1001, 0.0f32)
    for i in 0..2000 {
        k := (i * 7919) % 120
        _h := Units.spawn_Alive((k % 40) as i32, (k % 4) as u8, (k % 3) as u8, i as i64, 0.0f32)
    }
    r: u64 := 12345u64
    for t in 0..600 {
        run_phases(Tick)
        if t % 3 != 0 {
            run_phases(Regen)
        }
        r = r *% 6364136223846793005u64 +% 1442695040888963407u64
        what := (r >> 40u64) % 40u64
        v := ((r >> 20u64) % 50u64) as i32
        if what == 0u64 {
            target := ((r >> 8u64) % 2000u64) as i64
            n: i64 := 0
            for e in Units.Alive {
                if n >= target && n < target + 5 {
                    e.hp = v
                }
                n += 1
            }
        } else if what == 1u64 {
            print_i64("read", total())
        } else if what == 2u64 {
            if Units.Alive.is_valid(first) {
                row := Units.Alive.get(first)
                row.hp = v
                print_i64("one", i64(row.hp) + i64(row.cd))
            }
        } else if what == 3u64 {
            _n := Units.spawn_Alive(v, 0u8, 1u8, 9000 + t as i64, 0.0f32)
        } else if what == 4u64 {
            if Units.Alive.is_valid(second) {
                Units.move_state(second, Alive -> Dead)
            }
        } else if what == 5u64 {
            before := Units.snapshot()
            run_phases(Tick)
            run_phases(Tick)
            Units.restore(before)
        } else if what == 6u64 {
            before := Units.snapshot()
            run_phases(Tick)
            patch := Units.diff(before)
            Units.restore(before)
            Units.apply_patch(patch)
        } else if what == 7u64 {
            other := Units.fork()
            run_phases(Tick)
            run_phases(Tick)
            kept: i64 := 0
            for e in other.Alive {
                kept = (kept *% 31) +% i64(e.hp) *% 5 +% i64(e.cd)
            }
            print_i64("fork", kept)
        }
        if t % 97 == 96 {
            print_i64("t", total())
        }
    }
    print_i64("end", total())
    0
}
"""


def test_rows_left_untouched_through_interruptions() -> None:
    _same_as_per_row(UNTOUCHED, 1)
    with tempfile.TemporaryDirectory(prefix="zc_sit_") as d:
        _build_and_run(UNTOUCHED, Path(d), "lazy")
        c_code = (Path(d) / "lazy.c").read_text()
        assert c_code.count("zc_table_lazy_enter(&") == 2  # Tick and Regen


# A phase loop that could both leave its rows untouched and read `e.kind` straight
# from the column: it must do the first only, or it would read the rows of the
# table at the positions of the situations. Another loop then reads what it wrote.
UNTOUCHED_AND_COLUMNS = """
import "std/io"

table T [cap 4096] { state A { kind: u32, ready: u32 } }

phase Tick reads(T.A.kind, T.A.ready) writes(T.A.ready) {
    for e in T.A {
        e.ready = (e.ready +% e.kind) % 11u32
    }
}

fn total(w: &[u32; 16]) -> u64 {
    acc: u64 := 0
    for e in T.A { acc = acc *% 31 +% w[e.ready] as u64 +% e.kind as u64 }
    acc
}

fn main() -> i64 {
    // Many equal rows first, so that situation `n` is not row `n`.
    for _i in 0..300 { _ := T.spawn_A(0u32, 0u32) }
    for i in 0..3700 { _ := T.spawn_A(u32(i * 13 % 8), u32(i % 3)) }
    w: [u32; 16] := [1u32; 16]
    for i in 0..16 { w[i] = u32(i) }
    for tick in 0..50 {
        run_phases(Tick)
        if tick % 7 == 0 { print_i64(c"total", i64(total(w) % 1000000)) }
    }
    0
}
"""


def test_untouched_rows_are_not_read_as_columns() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_sit_") as d:
        td = Path(d)
        plain = _build_and_run(UNTOUCHED_AND_COLUMNS, td, "plain", no_situations=True, opt="O3")
        lazy = _build_and_run(UNTOUCHED_AND_COLUMNS, td, "lazy", opt="O3")
        c_code = (td / "lazy.c").read_text()
        assert "zc_table_lazy_enter(&" in c_code
        assert plain and plain == lazy, f"plain={plain!r} lazy={lazy!r}"


def test_mixed_columns_views_and_changing_rows() -> None:
    _same_as_per_row(MIXED, 1)


def test_floats_keep_their_bits() -> None:
    out = _same_as_per_row(FLOATS, 1)
    assert "500" in out.splitlines()[0], out


def test_all_different_rows() -> None:
    _same_as_per_row(ALL_DIFFERENT, 1)


def test_loops_that_depend_on_more_than_their_row_are_left_alone() -> None:
    _same_as_per_row(REFUSED, 0)


# What the program holds in its own memory (rows left untouched, cached results)
# is copied as it is by `fork` and thrown away with everything else by `exec`.
# Whatever leaves the process (printing, C calls, shared memory, reload) has to
# go through a read, and a read gets the value of the row.
PROC_H = """
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
static inline int64_t p_fork(void) {
    fflush(NULL);
    pid_t p = fork();
    if (p < 0) _Exit(97);
    return (int64_t)p;
}
static inline void p_wait(int64_t p) {
    int st = 0;
    if (waitpid((pid_t)p, &st, 0) < 0 || !WIFEXITED(st) || WEXITSTATUS(st) != 0) _Exit(96);
}
static inline void p_exit(void) {
    fflush(NULL);
    _Exit(0);
}
static int64_t *p_shm;
static inline void p_shm_open(int64_t n) {
    p_shm = (int64_t *)mmap(NULL, (size_t)n * 8u, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if ((void *)p_shm == MAP_FAILED) _Exit(95);
}
static inline void p_shm_put(int64_t i, int64_t v) { p_shm[i] = v; }
static inline int64_t p_shm_get(int64_t i) { return p_shm[i]; }
static inline _Bool p_second(void) { return getenv("ZC_TEST_SECOND") != NULL; }
static inline void p_exec_again(void) {
    fflush(NULL);
    setenv("ZC_TEST_SECOND", "1", 1);
    char *argv[] = { (char *)"again", NULL };
    execv("/proc/self/exe", argv);
    _Exit(94);
}
"""

PROCESS = """
import "std/io"
cimport "proc.h"

table Units [cap 4096] { state Alive { kind: u32, speed: u32, out: u32, acc: u64 } }

phase Think reads(Units.Alive.kind, Units.Alive.speed) writes(Units.Alive.out) {
    for e in Units.Alive {
        h: u32 := 0u32
        for i in 0..40 {
            h = (h *% 31u32 +% e.kind +% e.speed *% 7u32 +% i as u32) % 100003u32
        }
        e.out = h
    }
}

phase Add reads(Units.Alive.out, Units.Alive.acc) writes(Units.Alive.acc) {
    for e in Units.Alive { e.acc = e.acc +% e.out as u64 }
}

fn ticks(n: i64) {
    for _t in 0..n {
        run_phases(Think)
        run_phases(Add)
    }
}

fn total() -> u64 {
    s: u64 := 0
    for e in Units.Alive {
        s = s *% 1000003u64 +% e.acc *% 31u64 +% e.out as u64 *% 7u64 +% e.kind as u64
    }
    s
}

fn poke(at: i64, kind: u32) {
    n: i64 := 0
    for e in Units.Alive {
        if n == at { e.kind = kind }
        n += 1
    }
}

fn publish() {
    n: i64 := 0
    for e in Units.Alive {
        p_shm_put(n, e.acc as i64)
        n += 1
    }
}

fn main() -> i64 {
    for i in 0..3000 { _ := Units.spawn_Alive(u32(i % 5), u32(i % 3), 0u32, 0u64) }
    if p_second() {
        ticks(3)
        print_i64("after exec", total() as i64)
        return 0
    }
    p_shm_open(4096)
    ticks(10)

    // The child starts from what the parent holds, then they go their own way.
    child := p_fork()
    if child == 0 {
        print_i64("child starts", total() as i64)
        ticks(2)
        poke(7, 9u32)
        ticks(5)
        print_i64("child", total() as i64)
        p_exit()
    }
    p_wait(child)
    ticks(2)
    poke(8, 11u32)
    ticks(5)

    // Another process reads what this one has just put in shared memory.
    publish()
    reader := p_fork()
    if reader == 0 {
        s: u64 := 0
        for i in 0..3000 { s = s *% 31u64 +% p_shm_get(i) as u64 }
        print_i64("shared", s as i64)
        p_exit()
    }
    p_wait(reader)
    print_i64("parent", total() as i64)

    ticks(4)
    p_exec_again()
    0
}
"""


def reloaded(rule: int, next_path: str) -> str:
    """The same program twice, with another rule: ticks already run keep the old one."""
    return f"""
import "std/io"
cimport "zc_reload.h"

table Units [cap 4096] {{ state Alive {{ kind: u32, out: u32, acc: u64 }} }}

phase Think reads(Units.Alive.kind) writes(Units.Alive.out) {{
    for e in Units.Alive {{
        h: u32 := 0u32
        for i in 0..40 {{
            h = (h *% {rule}u32 +% e.kind +% i as u32) % 100003u32
        }}
        e.out = h
    }}
}}

phase Add reads(Units.Alive.out, Units.Alive.acc) writes(Units.Alive.acc) {{
    for e in Units.Alive {{ e.acc = e.acc +% e.out as u64 }}
}}

fn total() -> u64 {{
    s: u64 := 0
    for e in Units.Alive {{ s = s *% 1000003u64 +% e.acc *% 31u64 +% e.out as u64 }}
    s
}}

fn main() -> i32 {{
    taken_over := zc_reloaded()  // asked once: it loads the state
    if !taken_over {{
        for i in 0..3000 {{ _ := Units.spawn_Alive(u32(i % 5), 0u32, 0u64) }}
    }}
    for _t in 0..10 {{
        run_phases(Think)
        run_phases(Add)
    }}
    print_i64("total", total() as i64)
    if !taken_over {{
        why := zc_reload("{next_path}")
        print_i64("refused", i64(why))
    }}
    0
}}
"""


def test_fork_exec_and_shared_memory_see_the_rows() -> None:
    if sys.platform != "linux":
        print("skipped: /proc/self/exe")
        return
    with tempfile.TemporaryDirectory(prefix="zc_sit_") as d:
        td = Path(d)
        (td / "proc.h").write_text(PROC_H)
        outs = {}
        for tag, kw in (("plain", {"no_situations": True}), ("lazy", {})):
            out = td / tag
            rc, c_code, _, _ = compile_source(
                PROCESS, filename=str(td / "p.zc"), out_bin=str(out), opt="O3", **kw)
            assert rc == 0, f"{tag}: compile failed"
            # Think and Add leave their rows untouched, so the forks really happen
            # while values are held aside.
            assert c_code.count("zc_table_lazy_enter(&") == (2 if tag == "lazy" else 0)
            p = subprocess.run([str(out)], capture_output=True, text=True, timeout=60)
            assert p.returncode == 0, f"{tag}: rc={p.returncode}\n{p.stdout}\n{p.stderr}"
            outs[tag] = p.stdout
        assert outs["plain"].count("\n") == 5, outs["plain"]
        assert outs["plain"] == outs["lazy"], f"plain={outs['plain']!r} lazy={outs['lazy']!r}"


def test_reload_hands_over_the_rows() -> None:
    if sys.platform != "linux":
        print("skipped: memfd")
        return
    with tempfile.TemporaryDirectory(prefix="zc_sit_") as d:
        td = Path(d)
        outs = []
        # Old code with situations, new code with and without them.
        for first, second in ((True, True), (True, False), (False, True), (False, False)):
            for name, rule, on in (("v1", 31, first), ("v2", 37, second)):
                rc, c_code, _, _ = compile_source(
                    reloaded(rule, "./v2"), filename=str(td / f"{name}.zc"), out_bin=str(td / name),
                    opt="O3", no_situations=not on)
                assert rc == 0, f"{name}: compile failed"
                assert c_code.count("zc_table_lazy_enter(&") == (2 if on else 0)
            p = subprocess.run(["./v1"], cwd=td, capture_output=True, text=True, timeout=60)
            assert p.returncode == 0, f"rc={p.returncode}\n{p.stdout}\n{p.stderr}"
            outs.append(p.stdout)
        assert outs[-1].count("\n") == 2 and "refused" not in outs[-1], outs[-1]
        assert len(set(outs)) == 1, outs

def main() -> int:
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    for t in tests:
        t()
        print(f"ok {t.__name__}")
    print(f"{len(tests)} passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
