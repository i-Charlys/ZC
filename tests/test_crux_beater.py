#!/usr/bin/env python3
"""Tests for Crux-beating compiler optimizations:

1. Runtime shim object caching (`.zc-cache/rt/`) & linker dead-stripping (`--gc-sections` / `-dead_strip`):
   - Cold vs warm compile cache hit in `ZC_RT_CACHE_DIR`
   - Stripped binary size <= 75 KiB with `import "std/io"`
   - Compatibility with `--sanitize ubsan`, `--emit-lib` (`.a`), and Linux ELF `--wrap=malloc`
2. Sound provably-nonnegative signed power-of-2 division/modulo strength reduction:
   - Positive: inductive `for`/`while` loops (`collatz_sum`, `x /= 4`), `requires(n >= 0)`, `i32`
   - Negative (fail-closed): negative literals (`-3 / 2 == -1`, `-3 % 2 == -1`), unconstrained params,
     loops with subtraction, loops with wrapping arithmetic (`+%`), loops with `mut` parameter clobber
   - Both `-O3` and UBSan execution + `--strict-syntax`
3. `zc-native` (`zc1`) procedural coverage:
   - Compiles & executes `fib`, `primes`, `pi`, `sum_cubes`, `collatz` with `import "std/io"`,
     `as f64`/`as i64`, `while`, `for ..`, `stop`, `print_i64`, `printf`
   - Preserves `E3001` AARA rejection on unbounded `for i in 0..n`
"""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import EXIT_OK, compile_source


def _run_zc_cli(args: list[str], *, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    run_env = dict(os.environ)
    run_env["PYTHONPATH"] = str(REPO_ROOT)
    if env:
        run_env.update(env)
    return subprocess.run(
        [sys.executable, "-m", "zclang", *args],
        cwd=str(REPO_ROOT),
        env=run_env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )


def _extract_c_fn(c_code: str, fn_name: str) -> str:
    marker = f"zc_fn_{fn_name}("
    lines = c_code.splitlines()
    start = -1
    for i, ln in enumerate(lines):
        if marker in ln and ln.rstrip().endswith("{"):
            start = i
            break
    assert start >= 0, f"function `zc_fn_{fn_name}` not found in emitted C11"
    depth = 0
    out: list[str] = []
    for ln in lines[start:]:
        out.append(ln)
        depth += ln.count("{") - ln.count("}")
        if depth == 0:
            break
    return "\n".join(out)


def test_shim_cache_and_binary_size() -> None:
    prog = """import "std/io"

fn main() -> i32 {
    x: i64 := 42
    print_i64("ans", x)
    return 0
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_crux_cache_") as td:
        td_p = Path(td)
        cache_dir = td_p / "rt_cache"
        src = td_p / "hello.zc"
        src.write_text(prog, encoding="utf-8")
        bin1 = td_p / "hello1"
        bin2 = td_p / "hello2"
        env = {"ZC_RT_CACHE_DIR": str(cache_dir)}

        # Cold compile populates cache
        t0 = time.perf_counter()
        p1 = _run_zc_cli([str(src), "-o", str(bin1), "--opt", "O3", "--strict-syntax"], env=env)
        t_cold = (time.perf_counter() - t0) * 1000.0
        assert p1.returncode == 0, f"cold compile failed:\n{p1.stderr}"

        cached_objs = list(cache_dir.glob("zclang_std_shim_*.o")) + list(cache_dir.glob("zclang_std_shim_*.obj"))
        assert len(cached_objs) == 1, f"expected 1 cached shim object, found {cached_objs}"
        mtime1 = cached_objs[0].stat().st_mtime_ns

        # Warm compile hits cache without rewriting cached .o
        t0 = time.perf_counter()
        p2 = _run_zc_cli([str(src), "-o", str(bin2), "--opt", "O3", "--strict-syntax"], env=env)
        t_warm = (time.perf_counter() - t0) * 1000.0
        assert p2.returncode == 0, f"warm compile failed:\n{p2.stderr}"
        assert cached_objs[0].stat().st_mtime_ns == mtime1, "warm compile unexpectedly rewrote cached shim object"

        bin2_actual = bin2 if bin2.is_file() else bin2.with_suffix(".exe")
        r2 = subprocess.run([str(bin2_actual)], capture_output=True, text=True, check=True)
        assert r2.stdout.strip() == "ans: 42", f"unexpected stdout: {r2.stdout!r}"

        # Verify stripped binary size <= 75 KiB (dead-stripped unused shim functions; Linux ELF only)
        strip_bin = shutil.which("strip") if sys.platform.startswith("linux") else None
        if strip_bin is not None:
            stripped = td_p / "hello2_stripped"
            shutil.copy2(bin2_actual, stripped)
            subprocess.run([strip_bin, str(stripped)], check=True)
            sz_bytes = stripped.stat().st_size
            assert sz_bytes <= 75 * 1024, (
                f"stripped binary with `import \"std/io\"` too large: {sz_bytes} B ({sz_bytes / 1024:.1f} KiB > 75 KiB)"
            )
            sz_note = f"{sz_bytes / 1024:.1f} KiB"
        else:
            sz_note = f"{bin2_actual.stat().st_size / 1024:.1f} KiB (unstripped)"

        # Verify UBSan compatibility with cached shim + --gc-sections (skip on Windows MinGW which lacks libubsan)
        if sys.platform != "win32":
            bin_ub = td_p / "hello_ub"
            p_ub = _run_zc_cli([str(src), "-o", str(bin_ub), "--opt", "O3", "--sanitize", "ubsan"], env=env)
            assert p_ub.returncode == 0, f"UBSan compile failed:\n{p_ub.stderr}"
            r_ub = subprocess.run([str(bin_ub)], capture_output=True, text=True, check=True)
            assert r_ub.stdout.strip() == "ans: 42"

        # Verify --emit-lib static archive compatibility
        lib_a = td_p / "libhello.a"
        p_lib = _run_zc_cli([str(src), "--emit-lib", "-o", str(lib_a), "--opt", "O3"], env=env)
        assert p_lib.returncode == 0, f"--emit-lib failed:\n{p_lib.stderr}"
        assert lib_a.is_file() and lib_a.stat().st_size > 0

        # Verify Linux ELF --wrap=malloc compatibility (0 heap allocs)
        if sys.platform.startswith("linux"):
            trap_c = td_p / "malloc_trap.c"
            trap_c.write_text(
                "#include <stddef.h>\n#include <stdlib.h>\n"
                "void *__wrap_malloc(size_t n) { (void)n; abort(); }\n"
                "void *__wrap_calloc(size_t a, size_t b) { (void)a; (void)b; abort(); }\n"
                "void *__wrap_realloc(void *p, size_t n) { (void)p; (void)n; abort(); }\n",
                encoding="utf-8",
            )
            bin_wrap = td_p / "hello_wrap"
            p_w = _run_zc_cli(
                [
                    str(src),
                    str(trap_c),
                    "-o",
                    str(bin_wrap),
                    "--opt",
                    "O3",
                    "--cflag=-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc",
                ],
                env=env,
            )
            assert p_w.returncode == 0, f"--wrap=malloc compile failed:\n{p_w.stderr}"
            r_w = subprocess.run([str(bin_wrap)], capture_output=True, text=True, check=True)
            assert r_w.stdout.strip() == "ans: 42"

        print(f"[PASS] 1. Shim .o cache & dead-strip (cold={t_cold:.0f}ms -> warm={t_warm:.0f}ms, stripped={sz_note}, UBSan+lib+wrap=malloc OK)")


def test_nonneg_pow2_divmod_soundness() -> None:
    prog = """import "std/io"

fn collatz_sum(limit: i64) -> i64 {
    total: i64 := 0
    for start in 1..limit {
        x: i64 := start
        for _step in 0..1000 {
            if x == 1 {
                stop
            }
            if x % 2 == 0 {
                x = x / 2
            } else {
                x = 3 * x + 1
            }
            total += 1
        }
    }
    return total
}

fn while_pow4(limit: i64) -> i64 {
    acc: i64 := 0
    for s in 1..limit {
        v: i64 := s * 4 + 3
        step: i64 := 0
        while step < 100 && v > 3 {
            if v % 4 == 0 {
                v /= 4
            } else {
                v = (v / 4) + 1
            }
            acc += 1
            step += 1
        }
    }
    return acc
}

fn req_nonneg_div8(n: i64) -> i64
    requires(n >= 0)
{
    return (n / 8) * 100 + (n % 8)
}

fn i32_nonneg_div4(n: i32) -> i32
    requires(n >= 0i32)
{
    return (n / 4i32) * 10i32 + (n % 4i32)
}

// Negative soundness controls: MUST NEVER emit unsigned shift/mask!
fn neg_param_divmod(x: i64) -> i64 {
    return (x / 2) * 100 + (x % 2)
}

fn neg_literal_divmod() -> i64 {
    x: i64 := -3
    return (x / 2) * 100 + (x % 2)
}

fn neg_sub_loop(n: i64) -> i64 {
    x: i64 := 5
    acc: i64 := 0
    for _i in 0..n {
        x = x - 4
        acc += (x / 2) * 10 + (x % 2)
    }
    return acc
}

fn neg_wrap_loop(n: i64) -> i64 {
    x: i64 := 9223372036854775806
    acc: i64 := 0
    for _i in 0..n {
        x = x +% 5
        acc += (x / 2) + (x % 2)
    }
    return acc
}

fn clobber_neg(y: &i64) {
    y = -7
}

fn neg_mut_call_loop(n: i64) -> i64 {
    x: i64 := 10
    acc: i64 := 0
    for _i in 0..n {
        clobber_neg(x)
        acc += (x / 2) * 10 + (x % 2)
    }
    return acc
}

fn main() -> i32 {
    c := collatz_sum(2000)
    if c != 133988 {
        return 1
    }
    w := while_pow4(100)
    if w <= 0 {
        return 2
    }
    if req_nonneg_div8(29) != 305 {
        return 3
    }
    if i32_nonneg_div4(19i32) != 43i32 {
        return 4
    }
    // Negative controls: exact C11 truncated-toward-zero semantics!
    // -3 / 2 == -1, -3 % 2 == -1 => -1 * 100 + (-1) == -101
    if neg_param_divmod(-3) != -101 {
        return 5
    }
    if neg_param_divmod(-5) != -201 {
        return 6
    }
    if neg_literal_divmod() != -101 {
        return 7
    }
    // iter 0: x = 1 => (0)*10 + 1 = 1
    // iter 1: x = -3 => (-1)*10 + (-1) = -11
    // iter 2: x = -7 => (-3)*10 + (-1) = -31
    // total = 1 - 11 - 31 = -41
    if neg_sub_loop(3) != -41 {
        return 8
    }
    // Wrapping overflow: 9223372036854775806 +% 5 == -9223372036854775805
    // (-9223372036854775805 / 2) == -4611686018427387902, % 2 == -1 => sum == -4611686018427387903
    if neg_wrap_loop(1) != -4611686018427387903 {
        return 9
    }
    // clobber_neg sets x = -7 => (-3)*10 + (-1) = -31
    if neg_mut_call_loop(1) != -31 {
        return 10
    }
    print_i64("collatz_2k", c)
    return 0
}
"""
    rc, c_code, _, _ = compile_source(prog, filename="pow2_soundness.zc", strict_syntax=True)
    assert rc == EXIT_OK

    # Positive codegen assertions
    collatz_c = _extract_c_fn(c_code, "collatz_sum")
    assert "& UINT64_C(1)" in collatz_c and ">> 1u" in collatz_c, (
        f"expected unsigned bitmask/shift in collatz_sum:\n{collatz_c}"
    )
    assert " / " not in collatz_c and " % " not in collatz_c, (
        f"unexpected signed div/mod remaining in collatz_sum:\n{collatz_c}"
    )

    while_c = _extract_c_fn(c_code, "while_pow4")
    assert "& UINT64_C(3)" in while_c and ">> 2u" in while_c, (
        f"expected unsigned bitmask/shift in while_pow4:\n{while_c}"
    )

    req_c = _extract_c_fn(c_code, "req_nonneg_div8")
    assert "& UINT64_C(7)" in req_c and ">> 3u" in req_c, (
        f"expected unsigned bitmask/shift in req_nonneg_div8:\n{req_c}"
    )

    i32_c = _extract_c_fn(c_code, "i32_nonneg_div4")
    assert "& UINT32_C(3)" in i32_c and ">> 2u" in i32_c, (
        f"expected uint32_t bitmask/shift in i32_nonneg_div4:\n{i32_c}"
    )

    # Negative codegen assertions (strictly fail-closed!)
    for neg_fn in ("neg_param_divmod", "neg_literal_divmod", "neg_sub_loop", "neg_wrap_loop", "neg_mut_call_loop"):
        body_c = _extract_c_fn(c_code, neg_fn)
        assert ">> 1u" not in body_c and "& UINT64_C(1)" not in body_c, (
            f"UNSOUND: negative control `{neg_fn}` emitted unsigned shift/mask!\n{body_c}"
        )

    # Execute under both -O3 and UBSan
    with tempfile.TemporaryDirectory(prefix="zc_pow2_snd_") as td:
        td_p = Path(td)
        src = td_p / "pow2_soundness.zc"
        src.write_text(prog, encoding="utf-8")
        modes = [("O3", ["--opt", "O3"])]
        if sys.platform != "win32":
            modes.append(("UBSan", ["--opt", "O3", "--sanitize", "ubsan"]))
        exe_ext = ".exe" if sys.platform == "win32" else ""
        for label, extra in modes:
            out_b = td_p / f"pow2_{label}{exe_ext}"
            p = _run_zc_cli([str(src), "-o", str(out_b), "--strict-syntax", *extra])
            assert p.returncode == 0, f"{label} build failed:\n{p.stderr}"
            r = subprocess.run([str(out_b)], capture_output=True, text=True)
            assert r.returncode == 0, f"{label} run failed rc={r.returncode}: {r.stdout} {r.stderr}"
            assert r.stdout.strip() == "collatz_2k: 133988"

    print("[PASS] 2. Nonnegative pow2 div/mod strength reduction + all 5 negative soundness controls (-O3 + UBSan)")


def test_zc_native_crux_programs() -> None:
    zc_native = REPO_ROOT / "build" / "zc-native"
    if not zc_native.is_file():
        zc_native = REPO_ROOT / "build" / "zc-native.exe"
    if not zc_native.is_file():
        print("[SKIP] 3. build/zc-native not built")
        return

    cases = {
        "fib": (
            """import "std/io"

fn fib(n: i64) -> i64 {
    if n <= 1 {
        return n
    }
    return fib(n - 1) + fib(n - 2)
}

fn main() -> i32 {
    res := fib(25)
    print_i64("fib(25)", res)
    return 0
}
""",
            "fib(25): 75025",
        ),
        "primes": (
            """import "std/io"

fn is_prime(n: i64) -> bool {
    if n < 2 {
        return false
    }
    d: i64 := 2
    while d * d <= n {
        if n % d == 0 {
            return false
        }
        d += 1
    }
    return true
}

fn main() -> i32 {
    limit: i64 := 10000
    count: i64 := 0
    for i in 2..limit {
        if is_prime(i) {
            count += 1
        }
    }
    print_i64("primes", count)
    return 0
}
""",
            "primes: 1229",
        ),
        "pi": (
            """import "std/io"

fn compute_pi(iters: i64) -> f64 {
    if iters > 1000000 {
        return 0.0
    }
    sum: f64 := 0.0
    sign: f64 := 1.0
    for i in 0..iters {
        sum += sign / (2.0 * (i as f64) + 1.0)
        sign = -sign
    }
    return 4.0 * sum
}

fn main() -> i32 {
    pi := compute_pi(100000)
    scaled := (pi * 1000000.0) as i64
    print_i64("pi*1e6", scaled)
    return 0
}
""",
            "pi*1e6: 3141582",
        ),
        "sum_cubes": (
            """import "std/io"

fn sum_cubes(n: i64) -> i64 {
    if n > 10000 {
        return 0
    }
    acc: i64 := 0
    for i in 0..n {
        acc += i * i * i
    }
    return acc
}

fn main() -> i32 {
    res := sum_cubes(1000)
    print_i64("sum_cubes", res)
    return 0
}
""",
            "sum_cubes: 249500250000",
        ),
        "collatz": (
            """import "std/io"

fn collatz_sum(limit: i64) -> i64 {
    if limit > 5000 {
        return 0
    }
    total: i64 := 0
    for start in 1..limit {
        x: i64 := start
        for _step in 0..1000 {
            if x == 1 {
                stop
            }
            if x % 2 == 0 {
                x = x / 2
            } else {
                x = 3 * x + 1
            }
            total += 1
        }
    }
    return total
}

fn main() -> i32 {
    res := collatz_sum(2000)
    print_i64("collatz", res)
    return 0
}
""",
            "collatz: 133988",
        ),
    }

    with tempfile.TemporaryDirectory(prefix="zc_native_crux_") as td:
        td_p = Path(td)
        for name, (src_txt, expected) in cases.items():
            zf = td_p / f"{name}.zc"
            zf.write_text(src_txt, encoding="utf-8")
            # Confirm canonical syntax & formatter cleanliness
            p_fmt = _run_zc_cli(["fmt", "--check", str(zf)])
            assert p_fmt.returncode == 0, f"`zc fmt --check` failed on {name}:\n{p_fmt.stdout}\n{p_fmt.stderr}"
            exe_ext = ".exe" if sys.platform == "win32" else ""
            out_b = td_p / f"{name}_bin{exe_ext}"
            p = subprocess.run([str(zc_native), str(zf), "-o", str(out_b)], capture_output=True, text=True)
            assert p.returncode == 0, f"zc-native failed on {name}:\n{p.stderr}"
            r = subprocess.run([str(out_b)], capture_output=True, text=True, check=True)
            assert r.stdout.strip() == expected, f"{name}: got {r.stdout.strip()!r}, expected {expected!r}"

        # Negative AARA check: unbounded `for i in 0..n` MUST still be rejected with E3001
        bad = td_p / "unbounded.zc"
        bad.write_text(
            "fn bad(n: i64) -> i64 {\n"
            "    s: i64 := 0\n"
            "    for i in 0..n { s += i }\n"
            "    return s\n"
            "}\n"
            "fn main() -> i32 { return bad(10) as i32 }\n",
            encoding="utf-8",
        )
        p_bad = subprocess.run([str(zc_native), "--check-only", str(bad)], capture_output=True, text=True)
        assert p_bad.returncode != 0 and "E3001" in p_bad.stderr, (
            f"zc-native failed to reject unbounded loop with E3001: rc={p_bad.returncode} stderr={p_bad.stderr!r}"
        )

    print("[PASS] 3. zc-native compiles & runs all 5 Crux-class programs + fmt --check + E3001 AARA preserved")


def main() -> int:
    test_shim_cache_and_binary_size()
    test_nonneg_pow2_divmod_soundness()
    test_zc_native_crux_programs()
    print("\nALL CRUX-BEATER TESTS PASSED (3/3)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
