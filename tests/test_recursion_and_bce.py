#!/usr/bin/env python3
"""Wave 5 Pillar 1 Verification Suite:
  1. D1: Static Out-of-Bounds compile-time check (`E2050`) on fixed arrays.
  2. D5: AARA ergonomics for provably-positive variable-stride `while` loops (Sieve + `requires(step > 0)` + negative controls).
  3. D5b: AARA linear difference variants (`hi - lo`) for divide-and-conquer / quicksort + static max-depth certificates + negative controls.
  4. Recursion Revolution: Guaranteed O(1)-stack TCE (1,000,000-deep at `-O0`), associative-op TRMC (`+`, `*`), and zero-malloc `#[memo(N)]` / `#[memo_ring(K)]` (`fib(80)` exact in O(n)).
  5. GCC <-> LLVM Gap Killer: Function-scope `ZC_RESTRICT` slice hoisting, guaranteed-typed slice elision, and portable `ZC_ASSUME(...)` hints (with `VarArray` safety negative control).
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, "-B", str(REPO_ROOT / "bin" / "zc")]
IS_WIN = sys.platform == "win32"


def _find_non_elan_cc(name: str) -> str | None:
    p = shutil.which(name)
    if p and ".elan" not in p:
        return p
    return None


def _run(cmd: list[str], *, timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def _check_zc(
    src: str, tmp: Path, stem: str, extra: list[str] | None = None
) -> subprocess.CompletedProcess[str]:
    f = tmp / f"{stem}.zc"
    f.write_text(src, encoding="utf-8")
    return _run(ZC_BIN + [str(f), "--check-only", "--strict-syntax"] + (extra or []))


def _definition_start(c_code: str, sig: str) -> int:
    """Where the code of function `sig` (`zc_fn_name(`) is defined. A function
    with an AVX2 copy keeps it in `name__body`; otherwise it follows the prototype."""
    body = c_code.find(sig[:-1] + "__body(")
    return body if body >= 0 else c_code.find(sig, c_code.find(sig) + 1)


def _compile_and_run_zc(
    src: str,
    tmp: Path,
    stem: str,
    *,
    opt: str = "O3",
    sanitize: str = "none",
    cc: str = "auto",
    extra: list[str] | None = None,
) -> tuple[subprocess.CompletedProcess[str], Path, Path]:
    if IS_WIN:
        sanitize = "none"
    zc_file = tmp / f"{stem}.zc"
    c_file = tmp / f"{stem}.c"
    exe = tmp / (f"{stem}.exe" if IS_WIN else stem)
    zc_file.write_text(src, encoding="utf-8")
    r_emit = _run(ZC_BIN + [str(zc_file), "--emit-c", str(c_file), "--strict-syntax"] + (extra or []))
    assert r_emit.returncode == 0, f"emit-c failed for {stem}:\n{r_emit.stdout}\n{r_emit.stderr}"
    cmd = (
        ZC_BIN
        + [
            str(zc_file),
            "-o",
            str(exe),
            "--opt",
            opt,
            "--sanitize",
            sanitize,
            "--strict-syntax",
        ]
        + (["--cc", cc] if cc != "auto" else [])
        + (extra or [])
    )
    r_cc = _run(cmd)
    assert r_cc.returncode == 0, f"compile failed for {stem} ({opt}, {sanitize}, {cc}):\n{r_cc.stdout}\n{r_cc.stderr}"
    r_run = _run([str(exe)], timeout=30)
    return r_run, c_file, exe


def test_d1_static_oob_compile_error(tmp: Path) -> None:
    bad_cases = [
        ("d1_read_oob", "fn bad() -> i64 { a := [1, 2, 3, 4]\n return a[5] }\n"),
        ("d1_neg_oob", "fn bad() -> i64 { a := [1, 2, 3, 4]\n return a[-1] }\n"),
        ("d1_write_eq", "fn bad() -> i64 { a := [0; 4]\n a[4] = 9\n return a[0] }\n"),
        ("d1_const_oob", "const N := 4\nfn bad() -> i64 { a := [1, 2, 3, 4]\n return a[N] }\n"),
        ("d1_expr_oob", "fn bad() -> i64 { a := [1, 2, 3, 4]\n return a[2 + 2] }\n"),
        ("d1_cast_oob", "fn bad() -> i64 { a := [1, 2, 3, 4]\n return a[usize(4)] }\n"),
    ]
    for name, src in bad_cases:
        r = _check_zc(src, tmp, name)
        assert r.returncode != 0, f"{name} unexpectedly passed!"
        assert "E2050" in r.stderr, f"{name} expected E2050, got:\n{r.stderr}"

    ok_src = """
const LAST := 3
fn ok() -> i64 {
    a := [10, 20, 30, 40]
    return a[0] + a[LAST] + a[1 + 1]
}
"""
    r_ok = _check_zc(ok_src, tmp, "d1_ok")
    assert r_ok.returncode == 0, f"valid fixed indexing rejected:\n{r_ok.stderr}"
    print("[PASS] D1 static OOB check (`E2050`: reads, writes, negative, const, expr, cast)")


def test_d5_aara_positive_stride_while(tmp: Path) -> None:
    # 1. Full textbook Sieve of Eratosthenes with `while p * p < n` and `while j < n { j += p }`
    sieve_src = """
fn sieve(flags: u8[], n: i64) -> i64
    requires(n > 2 && n <= flags.len)
{
    for i in 0..n { flags[i] = 1u8 }
    flags[0] = 0u8
    flags[1] = 0u8
    p := 2
    while p * p < n {
        if flags[p] != 0u8 {
            j := p * p
            while j < n {
                flags[j] = 0u8
                j += p
            }
        }
        p += 1
    }
    cnt := 0
    for i in 0..n {
        if flags[i] != 0u8 { cnt += 1 }
    }
    return cnt
}

fn stride_sum(n: i64, step: i64) -> i64
    requires(step > 0)
{
    j := 0
    s := 0
    while j < n {
        s += j
        j += step
    }
    return s
}

fn main() -> i64 {
    flags := [0u8; 10000]
    pi_10k := sieve(flags, 10000)
    if pi_10k != 1229 { return 1 }
    if stride_sum(10, 3) != 18 { return 2 }
    return 0
}
"""
    r_run, _, _ = _compile_and_run_zc(sieve_src, tmp, "d5_sieve", opt="O2", sanitize="ubsan")
    assert r_run.returncode == 0, f"d5_sieve runtime failed: rc={r_run.returncode}\n{r_run.stderr}"

    # 2. Negative controls: unknown step `p` and decreasing `p` MUST STILL BE REJECTED!
    bad_unknown = "fn bad_w(n: i64, p: i64) -> i64 { j := 0\n while j < n { j += p }\n return j }\n"
    r_b1 = _check_zc(bad_unknown, tmp, "d5_bad_unknown")
    assert r_b1.returncode != 0 and "E5001" in r_b1.stderr, f"expected E5001 for unknown stride:\n{r_b1.stderr}"

    bad_dec = "fn bad_w2(n: i64) -> i64 { p := 2\n j := 0\n while j < n { j += p\n p -= 1 }\n return j }\n"
    r_b2 = _check_zc(bad_dec, tmp, "d5_bad_dec")
    assert r_b2.returncode != 0 and "E5001" in r_b2.stderr, f"expected E5001 for decreasing stride:\n{r_b2.stderr}"
    print("[PASS] D5 AARA positive-stride while (Sieve pi(10000)=1229, requires(step>0), negative controls)")


def test_d5b_aara_linear_diff_variant(tmp: Path) -> None:
    # 1. Exact probes + binary search + quicksort with `ensures(lo <= result && result <= hi)`
    src = """
fn q_dec_hi(a: i64[], lo: i64, hi: i64) {
    if lo < hi {
        a[hi] = hi
        q_dec_hi(a, lo, hi - 1)
    }
}

fn q_inc_lo(a: i64[], lo: i64, hi: i64) {
    if lo < hi {
        a[lo] = lo
        q_inc_lo(a, lo + 1, hi)
    }
}

fn bsearch(a: const i64[], key: i64, lo: i64, hi: i64) -> i64 {
    if lo >= hi { return -1 }
    mid := lo + (hi - lo) / 2
    if a[mid] == key { return mid }
    if a[mid] < key { return bsearch(a, key, mid + 1, hi) }
    return bsearch(a, key, lo, mid)
}

fn partition(a: i64[], lo: i64, hi: i64) -> i64
    requires(lo >= 0 && lo <= hi && hi < a.len)
    ensures(lo <= result && result <= hi)
{
    piv := a[hi]
    i := lo
    for j in lo..hi {
        if a[j] <= piv {
            tmp := a[i]
            a[i] = a[j]
            a[j] = tmp
            i += 1
        }
    }
    tmp2 := a[i]
    a[i] = a[hi]
    a[hi] = tmp2
    return i
}

fn qsort_rec(a: i64[], lo: i64, hi: i64)
    requires(lo >= 0 && hi < a.len)
{
    if lo < hi {
        p := partition(a, lo, hi)
        if lo < p { qsort_rec(a, lo, p - 1) }
        if p < hi { qsort_rec(a, p + 1, hi) }
    }
}

fn main() -> i64 {
    arr := [0; 16]
    q_dec_hi(arr, 0, 15)
    q_inc_lo(arr, 0, 16)
    idx := bsearch(arr, 11, 0, 16)
    if idx != 11 { return 1 }
    miss := bsearch(arr, 99, 0, 16)
    if miss != -1 { return 2 }
    unsorted := [9, 3, 7, 1, 8, 2, 6, 4, 5, 0]
    qsort_rec(unsorted, 0, 9)
    for i in 0..10 {
        if unsorted[i] != i { return 3 }
    }
    return 0
}
"""
    r_chk = _check_zc(src, tmp, "d5b_dump", ["--dump-analysis"])
    assert r_chk.returncode == 0, f"d5b check failed:\n{r_chk.stderr}"
    analysis = json.loads(r_chk.stdout)
    aara_fns = analysis["aara"]["functions"]
    assert aara_fns["q_dec_hi"]["max_depth_cert"] == "O(hi - lo) [diff-variant linear]", aara_fns["q_dec_hi"]
    assert aara_fns["q_inc_lo"]["max_depth_cert"] == "O(hi - lo) [diff-variant linear]", aara_fns["q_inc_lo"]
    assert aara_fns["bsearch"]["max_depth_cert"] == "O(H(hi - lo)) [diff-variant halving]", aara_fns["bsearch"]
    assert aara_fns["qsort_rec"]["max_depth_cert"] == "O(hi - lo) [diff-variant linear]", aara_fns["qsort_rec"]

    r_run, _, _ = _compile_and_run_zc(src, tmp, "d5b_exec", opt="O2", sanitize="ubsan")
    assert r_run.returncode == 0, f"d5b runtime failed: rc={r_run.returncode}\n{r_run.stderr}"

    # 2. Negative controls: non-decreasing, expanding, and unguarded recursion MUST FAIL!
    neg_cases = [
        ("d5b_bad_same", "fn bad_q(a: i64[], lo: i64, hi: i64) { if lo < hi { bad_q(a, lo, hi) } }\n"),
        ("d5b_bad_grow", "fn bad_q2(a: i64[], lo: i64, hi: i64) { if lo < hi { bad_q2(a, lo - 1, hi) } }\n"),
        ("d5b_bad_noguard", "fn bad_q3(a: i64[], lo: i64, hi: i64) { bad_q3(a, lo, hi - 1) }\n"),
    ]
    for name, bad_src in neg_cases:
        rb = _check_zc(bad_src, tmp, name)
        assert rb.returncode != 0 and "E5001" in rb.stderr, f"{name} expected E5001:\n{rb.stderr}"
    print("[PASS] D5b AARA linear difference variants (`hi - lo`, halving bsearch, recursive qsort, max_depth_cert, negative controls)")


def test_recursion_tce_trmc_o1_stack(tmp: Path) -> None:
    src = """
fn sum_tail(n: i64, acc: i64) -> i64 {
    if n <= 0 { return acc }
    return sum_tail(n - 1, acc + n)
}

fn fib_tail(n: i64, a: i64, b: i64) -> i64 {
    if n <= 0 { return a }
    return fib_tail(n - 1, b, a + b)
}

fn sum_trmc(n: i64) -> i64 {
    if n <= 0 { return 0 }
    return n + sum_trmc(n - 1)
}

fn fact_trmc(n: i64) -> i64 {
    if n <= 1 { return 1 }
    return fact_trmc(n - 1) * n
}

fn sum_trmc_expr(n: i64) -> i64 {
    if n <= 0 { 0 } else { sum_trmc_expr(n - 1) + n }
}

// TCE return inside an inner `for` loop: must jump to outer TCE label, NOT inner `continue`!
fn nested_loop_tce(n: i64, acc: i64) -> i64 {
    if n <= 0 { return acc }
    for k in 0..3 {
        if k == 2 {
            return nested_loop_tce(n - 1, acc + n)
        }
    }
    return -1
}

fn main() -> i64 {
    if sum_tail(1000000, 0) != 500000500000 { return 1 }
    if fib_tail(80, 0, 1) != 23416728348467685 { return 2 }
    if sum_trmc(1000000) != 500000500000 { return 3 }
    if fact_trmc(20) != 2432902008176640000 { return 4 }
    if sum_trmc_expr(1000000) != 500000500000 { return 5 }
    if nested_loop_tce(100000, 0) != 5000050000 { return 6 }
    return 0
}
"""
    # Run at -O0 to PROVE O(1) stack is guaranteed by ZC's explicit C11 `for (;;)` loop, NOT C optimizer TCO!
    r0, c_file, _ = _compile_and_run_zc(src, tmp, "rec_tce_trmc_o0", opt="O0", sanitize="none")
    assert r0.returncode == 0, f"TCE/TRMC failed at -O0: rc={r0.returncode}\n{r0.stderr}"

    ctxt = c_file.read_text(encoding="utf-8")
    assert "[ZC TCE] O(1)-stack tail-call loop" in ctxt
    assert "[ZC TRMC] O(1)-stack accumulator loop (op: +)" in ctxt
    assert "[ZC TRMC] O(1)-stack accumulator loop (op: *)" in ctxt
    # Verify zero recursive self-calls remain inside lowered functions
    for fn_name in ("sum_tail", "fib_tail", "sum_trmc", "fact_trmc", "sum_trmc_expr", "nested_loop_tce"):
        sig = f"zc_fn_{fn_name}("
        first = ctxt.find(sig)
        defn = ctxt.find(sig, first + 1)
        end = ctxt.find("\n}\n", defn)
        body = ctxt[defn + len(sig) : end]
        assert sig not in body, f"{fn_name} still contains self-call after TCE/TRMC lowering!\n{body}"

    # Also verify at -O3 and UBSan
    r3, _, _ = _compile_and_run_zc(src, tmp, "rec_tce_trmc_o3", opt="O3", sanitize="ubsan")
    assert r3.returncode == 0, f"TCE/TRMC failed at -O3+UBSan: rc={r3.returncode}\n{r3.stderr}"
    print("[PASS] Recursion TCE + TRMC (1,000,000-deep O(1) stack verified at -O0 & -O3+UBSan, 0 self-calls)")


def test_recursion_static_memo_and_memo_ring(tmp: Path) -> None:
    src = """
#[memo(128)]
fn fib_memo(n: i64) -> i64 {
    if n <= 1 { return n }
    return fib_memo(n - 1) + fib_memo(n - 2)
}

#[memo_ring(4)]
fn fib_ring(n: i64) -> i64 {
    if n <= 1 { return n }
    return fib_ring(n - 1) + fib_ring(n - 2)
}

#[memo(64)]
fn tri_memo(n: u64) -> u64 {
    if n == 0u64 { return 0u64 }
    return n + tri_memo(n - 1u64)
}

fn main() -> i64 {
    if fib_memo(80) != 23416728348467685 { return 1 }
    if fib_memo(-5) != -5 { return 2 }
    if fib_ring(80) != 23416728348467685 { return 3 }
    if fib_ring(85) != 259695496911122585 { return 4 }
    if tri_memo(50u64) != 1275u64 { return 5 }
    return 0
}
"""
    t0 = time.perf_counter()
    r_run, c_file, _ = _compile_and_run_zc(src, tmp, "rec_memo", opt="O3", sanitize="ubsan")
    dt_ms = (time.perf_counter() - t0) * 1000.0
    assert r_run.returncode == 0, f"memo runtime failed: rc={r_run.returncode}\n{r_run.stderr}"

    ctxt = c_file.read_text(encoding="utf-8")
    assert "malloc(" not in ctxt and "calloc(" not in ctxt and "realloc(" not in ctxt, "memo must be 0-malloc!"
    assert "static int64_t zc_memo_val_" in ctxt
    assert "static int64_t zc_memo_key_" in ctxt

    # Negative controls: compile-time validation of #[memo] / #[memo_ring] (`E2051`)
    bad_memos = [
        ("memo_zero", "#[memo(0)]\nfn f(n: i64) -> i64 { return n }\n"),
        ("memo_two_args", "#[memo(16)]\nfn f(a: i64, b: i64) -> i64 { return a + b }\n"),
        ("memo_void", "#[memo(16)]\nfn f(n: i64) { _ := n }\n"),
        ("memo_dup", "#[memo(16)]\n#[memo_ring(4)]\nfn f(n: i64) -> i64 { return n }\n"),
    ]
    for name, bad_src in bad_memos:
        rb = _check_zc(bad_src, tmp, name)
        assert rb.returncode != 0 and "E2051" in rb.stderr, f"{name} expected E2051:\n{rb.stderr}"
    print(f"[PASS] Zero-malloc #[memo(128)] & #[memo_ring(4)] (fib(80) & fib(85) exact, 0 malloc, total test {dt_ms:.1f} ms)")


def test_gcc_llvm_parity_restrict_and_assume(tmp: Path) -> None:
    # 1. B4 MatMul + Farkas-proved dot product + VarArray slice safety negative control
    mm_src = """
fn matmul(a: const f64[], b: const f64[], c: f64[], n: i64)
    requires(n == 160 && a.len == 25600 && b.len == 25600 && c.len == 25600)
{
    for i in 0..160 {
        for j in 0..160 {
            c[i * 160 + j] = 0.0
        }
        for k in 0..160 {
            aik := a[i * 160 + k]
            for j in 0..160 {
                c[i * 160 + j] = c[i * 160 + j] + aik * b[k * 160 + j]
            }
        }
    }
}

fn dot_proved(a: const i64[], b: const i64[], n: i64) -> i64
    requires(n >= 0 && n <= a.len && n <= b.len)
{
    acc := 0
    for i in 0..n {
        acc += a[i] * b[i]
    }
    return acc
}

fn main() -> i64 {
    a := [0.0; 25600]
    b := [0.0; 25600]
    c := [0.0; 25600]
    for i in 0..25600 {
        a[i] = f64((i * 17 + 3) % 31) * 0.125
        b[i] = f64((i * 23 + 5) % 29) * 0.125
    }
    matmul(a, b, c, 160)
    s := 0.0
    for i in 0..25600 { s = s + c[i] }
    if i64(s) != 13440253 { return 1 }

    x := [1, 2, 3, 4, 5, 6, 7, 8]
    y := [8, 7, 6, 5, 4, 3, 2, 1]
    if dot_proved(x, y, 8) != 120 { return 2 }
    return 0
}
"""
    r_run, c_file, _ = _compile_and_run_zc(mm_src, tmp, "b4_parity", opt="O3", sanitize="ubsan")
    assert r_run.returncode == 0, f"b4_parity failed: rc={r_run.returncode}\n{r_run.stderr}"

    ctxt = c_file.read_text(encoding="utf-8")
    assert "#  define ZC_ASSUME(cond)" in ctxt
    assert "* ZC_RESTRICT zc_sp_a_" in ctxt
    assert "* ZC_RESTRICT zc_sp_b_" in ctxt
    assert "* ZC_RESTRICT zc_sp_c_" in ctxt
    assert "const int64_t zc_sl_a_" in ctxt
    assert "ZC_ASSUME(" in ctxt
    # Verify matmul has NO `else` byte-memcpy fallback (guaranteed-typed slice params!)
    idx = _definition_start(ctxt, "zc_fn_matmul(")
    end = ctxt.find("\n}\n", idx)
    mm_body = ctxt[idx:end]
    assert "memcpy(" not in mm_body, f"matmul unexpectedly kept byte memcpy fallback:\n{mm_body}"

    # If non-.elan clang is present, compile & run with Clang too!
    if _find_non_elan_cc("clang") is not None and not IS_WIN:
        r_cl, _, _ = _compile_and_run_zc(mm_src, tmp, "b4_parity_clang", opt="O3", sanitize="none", cc="clang")
        assert r_cl.returncode == 0, f"Clang parity run failed: rc={r_cl.returncode}\n{r_cl.stderr}"

    # 2. Soundness check: when a slice param IS passed a region-backed `VarArray`,
    #    alignment guard + safe fallback MUST remain active (zero UBSan strict-aliasing UB!).
    va_src = """
fn sum_slice(s: const i64[], n: i64) -> i64
    requires(n >= 0 && n <= s.len)
{
    acc := 0
    for i in 0..n {
        acc += s[i]
    }
    return acc
}

fn main() -> i64 {
    va := i64[..8]
    for i in 0..8 {
        va.push(i + 1)
    }
    if sum_slice(va, 8) != 36 { return 1 }
    return 0
}
"""
    r_va, c_va, _ = _compile_and_run_zc(va_src, tmp, "va_slice_safe", opt="O3", sanitize="ubsan")
    assert r_va.returncode == 0, f"VarArray slice safety failed: rc={r_va.returncode}\n{r_va.stderr}"
    va_c = c_va.read_text(encoding="utf-8")
    idx_s = _definition_start(va_c, "zc_fn_sum_slice(")
    end_s = va_c.find("\n}\n", idx_s)
    assert "!= NULL" in va_c[idx_s:end_s], "VarArray-backed slice param MUST retain alignment guard!"
    print("[PASS] GCC <-> LLVM parity (`ZC_RESTRICT` function hoisting, `ZC_ASSUME`, guaranteed-typed elision, VarArray safety)")


def test_sub_induction_bce_soundness_and_lomuto(tmp: Path) -> None:
    # 1. Positive control: clean 2x-unrolled Lomuto partition gets 0 inner bounds checks
    pos_src = """
fn part_2x(a: i64[], lo: i64, hi: i64) -> i64 {
    if lo < 0 || hi > a.len || hi - lo <= 1 {
        return lo
    }
    piv := a[lo]
    gap_val := a[lo + 1]
    left := lo + 1
    chunks := (hi - lo - 2) >> 1
    for c in 0..chunks {
        r := lo + 2 + c * 2
        v0 := a[r]
        a[r - 1] = a[left]
        a[left] = v0
        left += v0 < piv ? 1 : 0

        v1 := a[r + 1]
        a[r] = a[left]
        a[left] = v1
        left += v1 < piv ? 1 : 0
    }
    tail_k := lo + 2 + chunks * 2
    if tail_k < hi && tail_k > 0 && left >= 0 && left < a.len {
        v := a[tail_k]
        a[tail_k - 1] = a[left]
        a[left] = v
        left += v < piv ? 1 : 0
    }
    if left >= 0 && left < a.len {
        a[hi - 1] = a[left]
        a[left] = gap_val
    }
    left += gap_val < piv ? 1 : 0
    p := left - 1
    if p >= 0 && p < a.len {
        a[lo] = a[p]
        a[p] = piv
    }
    return p
}

fn main() -> i64 {
    a := [5, 1, 9, 2, 8, 3, 7, 4, 6, 0]
    p := part_2x(a[0..10], 0, 10)
    if p != 5 || a[p] != 5 { return 1 }
    for i in 0..p { if a[i] >= 5 { return 2 } }
    for i in p + 1..10 { if a[i] < 5 { return 3 } }
    return 0
}
"""
    r_pos, c_pos, _ = _compile_and_run_zc(pos_src, tmp, "subind_pos", opt="O3", sanitize="ubsan")
    assert r_pos.returncode == 0, f"clean 2x Lomuto failed: rc={r_pos.returncode}\n{r_pos.stderr}"
    pos_c = c_pos.read_text(encoding="utf-8")
    i0 = _definition_start(pos_c, "zc_fn_part_2x(")
    i1 = pos_c.find("\n}\n", i0)
    part_body = pos_c[i0:i1]
    assert "zc_rt_check_idx(" not in part_body, f"clean 2x Lomuto unexpectedly emitted check_idx:\n{part_body}"

    # 2. Negative controls: `switch` mutation, `if` cond_init mutation, and `while` cond_init mutation
    #    MUST disqualify sub-induction BCE, retain `zc_rt_check_idx`, and trap cleanly at runtime!
    neg_cases = [
        (
            "subind_switch_mut",
            """
fn bad_switch(a: i64[], n: i64)
    requires(n >= 0 && n <= a.len)
{
    v := 0
    for i in 0..n {
        switch i {
            0 => { v += 100000 }
            _ => {}
        }
        a[v] = 42
        v += 1
    }
}
fn main() -> i64 {
    a := [0; 4]
    bad_switch(a[0..4], 4)
    return a[0]
}
""",
            "zc_fn_bad_switch(",
        ),
        (
            "subind_if_cond_init",
            """
fn bad_if_ci(a: i64[], n: i64)
    requires(n >= 0 && n <= a.len)
{
    v := 0
    for i in 0..n {
        if (v = 100000; v > 0) {
            a[v] = 42
        }
        v += 1
    }
}
fn main() -> i64 {
    a := [0; 4]
    bad_if_ci(a[0..4], 4)
    return a[0]
}
""",
            "zc_fn_bad_if_ci(",
        ),
        (
            "subind_while_cond_init",
            """
fn bad_while_ci(a: i64[], n: i64)
    requires(n >= 0 && n <= a.len)
{
    v := 0
    for i in 0..n {
        k := 0
        while (v = 100000; k < 1) {
            k += 1
        }
        a[v] = 42
        v += 1
    }
}
fn main() -> i64 {
    a := [0; 4]
    bad_while_ci(a[0..4], 4)
    return a[0]
}
""",
            "zc_fn_bad_while_ci(",
        ),
    ]
    for stem, neg_src, fn_sig in neg_cases:
        r_neg, c_neg, _ = _compile_and_run_zc(neg_src, tmp, stem, opt="O3", sanitize="ubsan")
        neg_c = c_neg.read_text(encoding="utf-8")
        j0 = _definition_start(neg_c, fn_sig)
        j1 = neg_c.find("\n}\n", j0)
        neg_body = neg_c[j0:j1]
        assert "zc_rt_check_idx(" in neg_body, f"{stem} MUST retain zc_rt_check_idx!\n{neg_body}"
        assert r_neg.returncode != 0, f"{stem} MUST trap OOB at runtime, got rc=0!"
    print("[PASS] Sub-induction Farkas BCE (clean 2x Lomuto 0-BCE + switch/cond_init fail-closed OOB traps)")


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_wave5_rec_") as td:
        tmp = Path(td)
        test_d1_static_oob_compile_error(tmp)
        test_d5_aara_positive_stride_while(tmp)
        test_d5b_aara_linear_diff_variant(tmp)
        test_recursion_tce_trmc_o1_stack(tmp)
        test_recursion_static_memo_and_memo_ring(tmp)
        test_gcc_llvm_parity_restrict_and_assume(tmp)
        test_sub_induction_bce_soundness_and_lomuto(tmp)
    print("\nALL WAVE 5 PILLAR 1 TESTS PASSED (7/7)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
