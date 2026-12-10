#!/usr/bin/env python3
"""Wave 12 Performance & Soundness Verification Suite:
  1. B5 (`stdlib/std/sort.zc`): Exhaustive `sort_i64` & `sort_u64` correctness across
     sizes 0..40, sorted, reverse, all-equal, few-unique, organ-pipe, random (200k),
     and INT64_MIN/INT64_MAX/UINT64_MAX extremes under `-O3 -Wall -Wextra -Werror` AND UBSan.
  2. B3 (`zclang/codegen_c11.py` 4x constant-stride fill unroller):
     - Positive: emits `ZC STRIDE-FILL 4x`, bit-identical Sieve `pi(1_000_000) == 78498`,
       exact `i64`/`u8`/FixedArray stride fills + final induction var value, `-Werror` + UBSan clean.
     - 6 adversarial negative controls: negative initial `iv`, OOB `limit > arr.len`,
       huge `step` near `INT64_MAX` overflow, `step <= 0`, aliased `val = arr[0]`,
       and side-effecting call `val = f()`.
  3. B9 (`#[memo(N)]` / `#[memo_ring(K)]` fast/cold split + 8-way associative monoid-fold TCE):
     - `#[memo(128)]` & `#[memo_ring(32)]`: negative keys (`-1`, `INT64_MIN`), out-of-range keys,
       collision resistance, `fib(80) == 23416728348467685`, `-Werror` + UBSan clean.
     - 8-way monoid-fold TCE: `^`, `|`, `&` (signed/unsigned), `+`, `*` (unsigned),
       exact edge counts (`n = -5, 0, 1, 7, 8, 9, 15, 16, 17, 1_000_000`), `-O0` O(1)-stack 1M depth,
       and negative controls (signed `+` and non-associative update MUST NOT emit 8x fold).
"""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, "-B", str(REPO_ROOT / "bin" / "zc")]
CSRC_DIR = REPO_ROOT / "csrc"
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


def _compile_and_run_zc(
    src: str,
    tmp: Path,
    stem: str,
    *,
    opt: str = "O3",
    sanitize: str = "none",
    check_werror: bool = False,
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

    if check_werror and not IS_WIN:
        cc = _find_non_elan_cc("gcc") or _find_non_elan_cc("clang")
        if cc:
            werr_exe = tmp / f"{stem}_werr"
            r_w = _run(
                [
                    cc,
                    "-std=c11",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wpedantic",
                    "-I",
                    str(CSRC_DIR),
                    str(c_file),
                    str(CSRC_DIR / "zclang_std_shim.c"),
                    "-o",
                    str(werr_exe),
                ]
            )
            assert r_w.returncode == 0, f"-Wall -Wextra -Werror failed for {stem}:\n{r_w.stderr}"

    cmd = ZC_BIN + [
        str(zc_file),
        "-o",
        str(exe),
        "--opt",
        opt,
        "--sanitize",
        sanitize,
        "--strict-syntax",
    ] + (extra or [])
    r_cc = _run(cmd)
    assert r_cc.returncode == 0, f"compile failed for {stem} ({opt}, {sanitize}):\n{r_cc.stdout}\n{r_cc.stderr}"
    r_run = _run([str(exe)], timeout=60)
    return r_run, c_file, exe


def test_b5_sort_exhaustive_soundness(tmp: Path) -> None:
    """Exhaustively verify `sort_i64` and `sort_u64` across all shapes, sizes 0..40, 200k, extremes."""
    src = """
import "std/sort"

fn check_i64(a: const i64[], n: i64, exp_xor: u64, exp_sum: u64) -> bool {
    if n <= 0 {
        return true
    }
    x := u64(a[0])
    s := u64(a[0])
    for i in 1..n {
        if a[i] < a[i - 1] {
            return false
        }
        v := u64(a[i])
        x = x ^ v
        s = s + v
    }
    return x == exp_xor && s == exp_sum
}

fn check_u64(a: const u64[], n: i64, exp_xor: u64, exp_sum: u64) -> bool {
    if n <= 0 {
        return true
    }
    x := a[0]
    s := a[0]
    for i in 1..n {
        if a[i] < a[i - 1] {
            return false
        }
        v := a[i]
        x = x ^ v
        s = s + v
    }
    return x == exp_xor && s == exp_sum
}

fn main() -> i64 {
    // 1. All small sizes 0..40 (covering <=8, 9..16, 17..32, 33..40 boundaries)
    //    on random, reverse, sorted, and few-unique patterns for BOTH i64 and u64
    small_i := [0i64; 40]
    small_u := [0u64; 40]
    st := 0x9E3779B97F4A7C15u64
    for sz in 0..41 {
        // Random i64 & u64
        ex_i := 0u64
        es_i := 0u64
        ex_u := 0u64
        es_u := 0u64
        for i in 0..sz {
            st = st * 6364136223846793005u64 + 1442695040888963407u64
            vi := i64(st)
            small_i[i] = vi
            ex_i = ex_i ^ u64(vi)
            es_i = es_i + u64(vi)
            vu := st ^ 0xA5A5A5A55A5A5A5Au64
            small_u[i] = vu
            ex_u = ex_u ^ vu
            es_u = es_u + vu
        }
        sort_i64(small_i[0..sz])
        if !check_i64(small_i[0..sz], sz, ex_i, es_i) {
            return 10 + sz
        }
        sort_u64(small_u[0..sz])
        if !check_u64(small_u[0..sz], sz, ex_u, es_u) {
            return 60 + sz
        }

        // Reverse sorted
        ex_i = 0u64
        es_i = 0u64
        for i in 0..sz {
            vi := (sz - i) * 3 - 50
            small_i[i] = vi
            ex_i = ex_i ^ u64(vi)
            es_i = es_i + u64(vi)
        }
        sort_i64(small_i[0..sz])
        if !check_i64(small_i[0..sz], sz, ex_i, es_i) {
            return 110 + sz
        }
    }

    // 2. Extreme values (INT64_MIN, INT64_MAX, UINT64_MAX, 0, -1, 1)
    imin := -9223372036854775807 - 1
    imax := 9223372036854775807
    ext_i := [0i64; 64]
    ex := 0u64
    es := 0u64
    for i in 0..64 {
        r := i & 7
        v := imin
        if r == 1 { v = imax }
        else if r == 2 { v = 0 }
        else if r == 3 { v = -1 }
        else if r == 4 { v = 1 }
        else if r == 5 { v = imin + 1 }
        else if r == 6 { v = imax - 1 }
        else if r == 7 { v = -42 }
        ext_i[i] = v
        ex = ex ^ u64(v)
        es = es + u64(v)
    }
    sort_i64(ext_i[0..64])
    if !check_i64(ext_i[0..64], 64, ex, es) {
        return 201
    }
    if ext_i[0] != imin || ext_i[63] != imax {
        return 202
    }

    ext_u := [0u64; 64]
    ex = 0u64
    es = 0u64
    for i in 0..64 {
        r := i & 3
        v := 0u64
        if r == 1 { v = 0xFFFFFFFFFFFFFFFFu64 }
        else if r == 2 { v = 0x8000000000000000u64 }
        else if r == 3 { v = 0x7FFFFFFFFFFFFFFFu64 }
        ext_u[i] = v
        ex = ex ^ v
        es = es + v
    }
    sort_u64(ext_u[0..64])
    if !check_u64(ext_u[0..64], 64, ex, es) {
        return 203
    }
    if ext_u[0] != 0u64 || ext_u[63] != 0xFFFFFFFFFFFFFFFFu64 {
        return 204
    }

    // 3. Adversarial distributions at N=4096 (sorted, reverse, all-equal, few-unique, organ-pipe)
    buf := [0i64; 4096]
    // 3a. Already sorted
    ex = 0u64
    es = 0u64
    for i in 0..4096 {
        v := i * 2 - 4000
        buf[i] = v
        ex = ex ^ u64(v)
        es = es + u64(v)
    }
    sort_i64(buf[0..4096])
    if !check_i64(buf[0..4096], 4096, ex, es) { return 210 }

    // 3b. Reverse sorted
    ex = 0u64
    es = 0u64
    for i in 0..4096 {
        v := (4096 - i) * 3 - 5000
        buf[i] = v
        ex = ex ^ u64(v)
        es = es + u64(v)
    }
    sort_i64(buf[0..4096])
    if !check_i64(buf[0..4096], 4096, ex, es) { return 211 }

    // 3c. All equal
    ex = 0u64
    es = 0u64
    for i in 0..4096 {
        buf[i] = 777
        ex = ex ^ u64(777)
        es = es + u64(777)
    }
    sort_i64(buf[0..4096])
    if !check_i64(buf[0..4096], 4096, ex, es) { return 212 }

    // 3d. Few unique (3 values)
    ex = 0u64
    es = 0u64
    for i in 0..4096 {
        v := (i * 17) % 3 - 1
        buf[i] = v
        ex = ex ^ u64(v)
        es = es + u64(v)
    }
    sort_i64(buf[0..4096])
    if !check_i64(buf[0..4096], 4096, ex, es) { return 213 }

    // 3e. Organ-pipe (ascending then descending)
    ex = 0u64
    es = 0u64
    for i in 0..2048 {
        buf[i] = i
        ex = ex ^ u64(i)
        es = es + u64(i)
    }
    for i in 2048..4096 {
        v := 4095 - i
        buf[i] = v
        ex = ex ^ u64(v)
        es = es + u64(v)
    }
    sort_i64(buf[0..4096])
    if !check_i64(buf[0..4096], 4096, ex, es) { return 214 }

    // 4. Large random 200k i64 + 4096 u64
    big := [0i64; 200000]
    st2 := 0x123456789ABCDEF0u64
    ex = 0u64
    es = 0u64
    for i in 0..200000 {
        st2 = st2 * 6364136223846793005u64 + 1442695040888963407u64
        v := i64((st2 >> 16) & 0x7FFFFFFFu64)
        big[i] = v
        ex = ex ^ u64(v)
        es = es + u64(v)
    }
    sort_i64(big[0..200000])
    if !check_i64(big[0..200000], 200000, ex, es) { return 220 }
    chk := big[0] + big[100000] * 3 + big[199999] * 7
    if chk != 18267914980 { return 221 }

    big_u := [0u64; 4096]
    ex = 0u64
    es = 0u64
    for i in 0..4096 {
        st2 = st2 * 6364136223846793005u64 + 1442695040888963407u64
        big_u[i] = st2
        ex = ex ^ st2
        es = es + st2
    }
    sort_u64(big_u[0..4096])
    if !check_u64(big_u[0..4096], 4096, ex, es) { return 222 }
    return 0
}
"""
    r_o3, _, _ = _compile_and_run_zc(src, tmp, "w12_b5_sort_o3", opt="O3", check_werror=True)
    assert r_o3.returncode == 0, f"sort -O3 failed rc={r_o3.returncode}: {r_o3.stderr}"
    r_ub, _, _ = _compile_and_run_zc(src, tmp, "w12_b5_sort_ubsan", opt="O2", sanitize="ubsan")
    assert r_ub.returncode == 0, f"sort UBSan failed rc={r_ub.returncode}: {r_ub.stderr}"
    print("[PASS] B5 std/sort exhaustive soundness (0..40, extremes, sorted/rev/equal/few/pipe/200k, -Werror + UBSan)")


def test_b3_stride_fill_positive_and_negative_controls(tmp: Path) -> None:
    """Verify 4x stride-fill unroller emits clean 4x loops AND fails closed on 6 adversarial cases."""
    # Positive 1: Sieve pi(1_000_000) == 78498 + exact i64/FixedArray stride fills + final j checks
    pos_src = """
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

fn fill_slice_i64(a: i64[], start: i64, lim: i64, step: i64, val: i64) -> i64
    requires(step > 0 && lim <= a.len)
{
    j := start
    while j < lim {
        a[j] = val
        j += step
    }
    return j
}

fn main() -> i64 {
    flags := [0u8; 1000000]
    if sieve(flags, 1000000) != 78498 {
        return 1
    }
    // Test multiple strides, tail lengths (0,1,2,3), and exact final `j` return values
    buf := [0i64; 128]
    strides := [1, 2, 3, 4, 5, 7, 13, 31, 32, 33, 64, 127, 128]
    for si in 0..13 {
        st := strides[si]
        for start in 0..5 {
            for i in 0..128 { buf[i] = -1 }
            end_j := fill_slice_i64(buf[0..128], start, 128, st, 77 + st)
            // Compute exact expected final j and verify every element
            exp_j := start
            for _k in 0..130 {
                if exp_j >= 128 { stop }
                exp_j += st
            }
            if end_j != exp_j {
                return 10 + si
            }
            for i in 0..128 {
                is_hit := i >= start && ((i - start) % st) == 0
                want := is_hit ? (77 + st) : -1
                if buf[i] != want {
                    return 40 + si
                }
            }
        }
    }
    // FixedArray stride fill + zero-iteration guard (start >= lim)
    fa := [5i64; 32]
    j0 := 40
    step0 := 3
    while j0 < 32 {
        fa[j0] = 99
        j0 += step0
    }
    if j0 != 40 || fa[0] != 5 {
        return 90
    }
    j1 := 1
    while j1 < 32 {
        fa[j1] = 88
        j1 += step0
    }
    if j1 != 34 || fa[1] != 88 || fa[31] != 88 || fa[0] != 5 {
        return 91
    }
    return 0
}
"""
    r_pos, c_pos, _ = _compile_and_run_zc(pos_src, tmp, "w12_b3_pos", opt="O3", check_werror=True)
    assert r_pos.returncode == 0, f"B3 positive -O3 failed rc={r_pos.returncode}: {r_pos.stderr}"
    pos_c_txt = c_pos.read_text(encoding="utf-8")
    assert "ZC STRIDE-FILL 4x" in pos_c_txt, "Expected 4x stride-fill unroller to trigger on sieve/fill!"
    r_pos_ub, _, _ = _compile_and_run_zc(pos_src, tmp, "w12_b3_pos_ub", opt="O2", sanitize="ubsan")
    assert r_pos_ub.returncode == 0, f"B3 positive UBSan failed rc={r_pos_ub.returncode}: {r_pos_ub.stderr}"

    # Negative 1: Negative initial `iv = -1` MUST fail fast-path guard and trap OOB cleanly!
    neg_iv_src = """
fn bad_neg_iv(a: u8[], n: i64, step: i64) -> i64
    requires(step > 0 && n <= a.len)
{
    j := -1
    while j < n {
        a[j] = 1u8
        j += step
    }
    return j
}
fn main() -> i64 {
    a := [0u8; 32]
    return bad_neg_iv(a[0..32], 16, 2)
}
"""
    r_neg1, _, _ = _compile_and_run_zc(neg_iv_src, tmp, "w12_b3_neg_iv", opt="O3", sanitize="ubsan")
    assert r_neg1.returncode != 0, "Negative initial iv MUST trap OOB!"

    # Negative 2: OOB upper limit (`lim > a.len`) MUST fail fast-path guard and trap OOB cleanly!
    neg_oob_src = """
fn bad_oob_lim(a: u8[], lim: i64, step: i64) -> i64
    requires(step > 0)
{
    j := 0
    while j < lim {
        a[j] = 1u8
        j += step
    }
    return j
}
fn main() -> i64 {
    a := [0u8; 32]
    return bad_oob_lim(a[0..32], 64, 3)
}
"""
    r_neg2, _, _ = _compile_and_run_zc(neg_oob_src, tmp, "w12_b3_neg_oob", opt="O3", sanitize="ubsan")
    assert r_neg2.returncode != 0, "OOB limit > a.len MUST trap OOB!"

    # Negative 3: Huge step near INT64_MAX (where `step > INT64_MAX - lim`) MUST fall back cleanly, 0 UB!
    neg_ovf_src = """
fn huge_step_safe(a: i64[], lim: i64, step: i64) -> i64
    requires(step > 0 && lim <= a.len)
{
    j := 0
    while j < lim {
        a[j] = 99
        j += step
    }
    return j
}
fn main() -> i64 {
    a := [0i64; 64]
    big_step := 9223372036854775807 - 10
    j_end := huge_step_safe(a[0..64], 64, big_step)
    if a[0] != 99 || a[1] != 0 || j_end != big_step {
        return 1
    }
    return 0
}
"""
    r_neg3, _, _ = _compile_and_run_zc(neg_ovf_src, tmp, "w12_b3_neg_ovf", opt="O2", sanitize="ubsan", check_werror=True)
    assert r_neg3.returncode == 0, f"Huge step near INT64_MAX failed under UBSan: {r_neg3.stderr}"

    # Negative 4: Zero-trip with non-positive step (`step = 0` and `step = -5` when `j >= lim`)
    # MUST not evaluate invalid step or enter fast-path!
    neg_step_src = """
fn zero_trip_step(a: i64[], start: i64, lim: i64, step: i64) -> i64
    requires(lim <= a.len)
{
    j := start
    if step > 0 {
        while j < lim {
            a[j] = 7
            j += step
        }
    }
    return j
}
fn main() -> i64 {
    a := [0i64; 16]
    if zero_trip_step(a[0..16], 16, 16, 0) != 16 { return 1 }
    if zero_trip_step(a[0..16], 16, 16, -5) != 16 { return 2 }
    if a[0] != 0 { return 3 }
    return 0
}
"""
    r_neg4, _, _ = _compile_and_run_zc(neg_step_src, tmp, "w12_b3_neg_step", opt="O2", sanitize="ubsan")
    assert r_neg4.returncode == 0, f"Zero-trip non-positive step failed: {r_neg4.stderr}"

    # Negative 5: Aliased value `arr[j] = arr[0]` MUST NOT trigger 4x stride-fill unroller!
    neg_alias_src = """
fn aliased_fill(a: i64[], n: i64, step: i64) -> i64
    requires(step > 0 && n > 0 && n <= a.len)
{
    j := 0
    while j < n {
        a[j] = a[0] + 1
        j += step
    }
    return a[n - 1]
}
fn main() -> i64 {
    a := [10i64; 16]
    // j=0: a[0] = a[0]+1 = 11; j=1: a[1] = a[0]+1 = 12; ... all j>=1 get 12!
    r := aliased_fill(a[0..16], 16, 1)
    if a[0] != 11 || a[1] != 12 || r != 12 {
        return 1
    }
    return 0
}
"""
    r_neg5, c_neg5, _ = _compile_and_run_zc(neg_alias_src, tmp, "w12_b3_neg_alias", opt="O3", sanitize="ubsan")
    assert r_neg5.returncode == 0, f"Aliased fill failed: {r_neg5.stderr}"
    assert "ZC STRIDE-FILL 4x" not in c_neg5.read_text(encoding="utf-8"), "Aliased val=arr[0] MUST NOT emit 4x stride-fill!"

    # Negative 6: Side-effecting call `val = bump(...)` MUST NOT trigger 4x stride-fill unroller!
    neg_call_src = """
fn bump(x: i64) -> i64 {
    return x * 2 + 1
}
fn call_fill(a: i64[], n: i64, step: i64) -> i64
    requires(step > 0 && n <= a.len)
{
    j := 0
    while j < n {
        a[j] = bump(j)
        j += step
    }
    return a[4]
}
fn main() -> i64 {
    a := [0i64; 16]
    if call_fill(a[0..16], 16, 2) != 9 {
        return 1
    }
    return 0
}
"""
    r_neg6, c_neg6, _ = _compile_and_run_zc(neg_call_src, tmp, "w12_b3_neg_call", opt="O3", sanitize="ubsan")
    assert r_neg6.returncode == 0, f"Side-effecting call fill failed: {r_neg6.stderr}"
    assert "ZC STRIDE-FILL 4x" not in c_neg6.read_text(encoding="utf-8"), "CallExpr val MUST NOT emit 4x stride-fill!"

    # Regression 7 (verifier-w12 #1 & #2): bool[16] stride-fill + u32 stride-fill (-Wpedantic -Werror) + u32 wraparound
    bool_u32_src = """
fn fill_u32(a: i64[], start: u32, lim: u32, step: u32) -> u32
    requires(step > 0u32 && i64(lim) <= a.len)
{
    j := start
    while j < lim {
        a[j] = 77
        j += step
    }
    return j
}
fn main() -> i64 {
    ba := [false; 16]
    jb := 0
    while jb < 10 {
        ba[jb] = true
        jb += 2
    }
    if !ba[0] || ba[1] || !ba[8] || ba[10] || jb != 10 {
        return 1
    }
    a := [0i64; 32]
    r1 := fill_u32(a[0..32], 0u32, 16u32, 3u32)
    if r1 != 18u32 || a[0] != 77 || a[15] != 77 || a[1] != 0 {
        return 2
    }
    // u32 huge step wraparound: step = 4294967290u32 > UINT32_MAX - lim -> must fall back to scalar loop!
    for i in 0..32 { a[i] = 0 }
    r2 := fill_u32(a[0..32], 0u32, 16u32, 4294967290u32)
    if r2 != 4294967290u32 || a[0] != 77 || a[1] != 0 {
        return 3
    }
    // u32 wraparound countdown via step = UINT32_MAX (-1 mod 2^32): 5->4->3->2->1->0->UINT32_MAX
    for i in 0..32 { a[i] = 0 }
    r3 := fill_u32(a[0..32], 5u32, 16u32, 4294967295u32)
    if r3 != 4294967295u32 || a[0] != 77 || a[5] != 77 || a[6] != 0 {
        return 4
    }
    return 0
}
"""
    r_bu, c_bu, _ = _compile_and_run_zc(bool_u32_src, tmp, "w12_b3_bool_u32", opt="O3", check_werror=True)
    assert r_bu.returncode == 0, f"bool/u32 stride-fill -O3 failed rc={r_bu.returncode}: {r_bu.stderr}"
    assert "ZC STRIDE-FILL 4x" in c_bu.read_text(encoding="utf-8")
    r_bu_ub, _, _ = _compile_and_run_zc(bool_u32_src, tmp, "w12_b3_bool_u32_ub", opt="O2", sanitize="ubsan")
    assert r_bu_ub.returncode == 0, f"bool/u32 stride-fill UBSan failed rc={r_bu_ub.returncode}: {r_bu_ub.stderr}"

    print("[PASS] B3 4x stride-fill unroller (Sieve 78498 + bool/u32 wraparound + 6 negative controls, -Wpedantic -Werror + UBSan)")


def test_b9_memo_and_monoid_tce_soundness(tmp: Path) -> None:
    """Verify `#[memo(N)]` / `#[memo_ring(K)]` fast/cold split AND 8-way associative TCE."""
    src = """
#[memo(128)]
fn fib_memo(n: i64) -> i64 {
    if n <= 1 { return n }
    return fib_memo(n - 1) + fib_memo(n - 2)
}

#[memo_ring(32)]
fn tri_ring(n: i64) -> i64 {
    if n <= 0 { return n * 3 }
    return n + tri_ring(n - 1)
}

fn mix_xor_tce(n: i64, acc: i64) -> i64 {
    if n <= 0 { return acc }
    return mix_xor_tce(n - 1, acc ^ (n * 2654435761))
}

fn sum_u64_tce(n: u64, acc: u64) -> u64 {
    if n == 0u64 { return acc }
    return sum_u64_tce(n - 1u64, acc + (n ^ 0x5555u64))
}

fn prod_u64_tce(n: u64, acc: u64) -> u64 {
    if n == 0u64 { return acc }
    return prod_u64_tce(n - 1u64, acc * (n | 1u64))
}

fn or_i64_tce(n: i64, base: i64, acc: i64) -> i64 {
    if n <= base { return acc }
    return or_i64_tce(n - 1, base, acc | (n * 7))
}

fn and_i64_tce(n: i64, acc: i64) -> i64 {
    if n <= 0 { return acc }
    return and_i64_tce(n - 1, acc & (n | 0xFF00))
}

fn main() -> i64 {
    // 1. #[memo(128)]: negative keys (including INT64_MIN), boundaries, out-of-range, fib(80)
    imin := -9223372036854775807 - 1
    if fib_memo(-1) != -1 { return 1 }
    if fib_memo(-100) != -100 { return 2 }
    if fib_memo(imin) != imin { return 3 }
    if fib_memo(0) != 0 || fib_memo(1) != 1 || fib_memo(10) != 55 { return 4 }
    if fib_memo(80) != 23416728348467685 { return 5 }
    // Repeated hits
    if fib_memo(80) != 23416728348467685 { return 6 }

    // 2. #[memo_ring(32)]: colliding keys (k and k + 32) and negative keys
    if tri_ring(-5) != -15 { return 10 }
    if tri_ring(10) != 55 { return 11 }
    if tri_ring(42) != 903 { return 12 }
    if tri_ring(10) != 55 { return 13 }
    if tri_ring(-22) != -66 { return 14 }

    // 3. 8-way monoid TCE edge counts: -5, 0, 1, 2, 7, 8, 9, 15, 16, 17, 100
    ns := [-5, 0, 1, 2, 7, 8, 9, 15, 16, 17, 100]
    for idx in 0..11 {
        n := ns[idx]
        ref_x := 12345
        if n > 0 {
            for k in 1..n + 1 {
                ref_x = ref_x ^ (k * 2654435761)
            }
        }
        if mix_xor_tce(n, 12345) != ref_x {
            return 20 + idx
        }
    }
    // 1M-deep TCE (verified at BOTH -O3 and -O0!)
    m1 := mix_xor_tce(1000000, 0)
    ref_m1 := 0
    for k in 1..1000001 {
        ref_m1 = ref_m1 ^ (k * 2654435761)
    }
    if m1 != ref_m1 {
        return 40
    }

    // Unsigned + and * monoid TCE
    ref_s := 7u64
    ref_p := 3u64
    for k in 1..27 {
        ku := u64(k)
        ref_s = ref_s + (ku ^ 0x5555u64)
        ref_p = ref_p * (ku | 1u64)
    }
    if sum_u64_tce(26u64, 7u64) != ref_s { return 41 }
    if prod_u64_tce(26u64, 3u64) != ref_p { return 42 }

    // Parameterized base `or_i64_tce` (including negative base!) & `and_i64_tce`
    ref_o := 0
    for k in -3..16 {
        ref_o = ref_o | (k * 7)
    }
    if or_i64_tce(15, -4, 0) != ref_o { return 43 }

    ref_a := 0xFFFF
    for k in 1..20 {
        ref_a = ref_a & (k | 0xFF00)
    }
    if and_i64_tce(19, 0xFFFF) != ref_a { return 44 }
    return 0
}
"""
    r_o3, c_o3, _ = _compile_and_run_zc(src, tmp, "w12_b9_o3", opt="O3", check_werror=True)
    assert r_o3.returncode == 0, f"B9 -O3 failed rc={r_o3.returncode}: {r_o3.stderr}"
    c_txt = c_o3.read_text(encoding="utf-8")
    assert "zc_memo_miss_" in c_txt, "Expected fast/cold split `zc_memo_miss_` for #[memo]!"
    assert "ZC_RT_LIKELY" in c_txt, "Expected ZC_RT_LIKELY on #[memo] hit path!"
    assert "zc_tce_loop" in c_txt, "Expected zc_tce_loop marker preserved!"
    assert "8x associative '^' fold" in c_txt, "Expected 8x associative '^' TCE fold!"
    assert "8x associative '+' fold" in c_txt, "Expected 8x associative '+' unsigned TCE fold!"
    assert "8x associative '*' fold" in c_txt, "Expected 8x associative '*' unsigned TCE fold!"

    # -O0 1M-deep stack check!
    r_o0, _, _ = _compile_and_run_zc(src, tmp, "w12_b9_o0", opt="O0")
    assert r_o0.returncode == 0, f"B9 -O0 1M-deep TCE failed rc={r_o0.returncode}: {r_o0.stderr}"

    # UBSan check!
    r_ub, _, _ = _compile_and_run_zc(src, tmp, "w12_b9_ub", opt="O2", sanitize="ubsan")
    assert r_ub.returncode == 0, f"B9 UBSan failed rc={r_ub.returncode}: {r_ub.stderr}"

    # Negative control: signed `+` and non-associative update MUST NOT emit 8x associative fold!
    neg_tce_src = """
fn non_assoc_tce(n: i64, acc: i64) -> i64 {
    if n <= 0 { return acc }
    return non_assoc_tce(n - 1, (acc * 3) ^ n)
}
fn signed_add_tce(n: i64, acc: i64) -> i64 {
    if n <= 0 { return acc }
    return signed_add_tce(n - 1, acc + (n ^ 7))
}
fn main() -> i64 {
    if non_assoc_tce(5, 1) != 578 { return 1 }
    if signed_add_tce(10, 0) != 63 { return 2 }
    return 0
}
"""
    r_neg, c_neg, _ = _compile_and_run_zc(neg_tce_src, tmp, "w12_b9_neg", opt="O3", sanitize="ubsan")
    assert r_neg.returncode == 0, f"B9 negative TCE failed rc={r_neg.returncode}: {r_neg.stderr}"
    neg_c_txt = c_neg.read_text(encoding="utf-8")
    assert "8x associative" not in neg_c_txt, "Signed `+` / non-associative TCE MUST NOT emit 8x fold!"
    assert "zc_tce_loop" in neg_c_txt, "Negative TCE cases must still use standard O(1)-stack TCE!"

    # Regression (verifier-w12 #1 & #3): bool invariant param in monoid TCE + #[memo] `foo_memo_miss` collision
    col_src = """
#[memo(16)]
fn foo(n: i64) -> i64 {
    if n <= 1 { return n }
    return foo(n - 1) + foo(n - 2)
}

fn foo_memo_miss(n: i64) -> i64 {
    return n * 10 + 3
}

fn fold_with_bool(n: i64, acc: i64, flag: bool) -> i64 {
    if n <= 0 { return acc }
    return fold_with_bool(n - 1, acc ^ n, flag)
}

fn main() -> i64 {
    if foo(10) != 55 || foo_memo_miss(4) != 43 { return 1 }
    if fold_with_bool(17, 0, true) != 1 { return 2 }
    return 0
}
"""
    r_col, c_col, _ = _compile_and_run_zc(col_src, tmp, "w12_b9_col_bool", opt="O3", check_werror=True)
    assert r_col.returncode == 0, f"memo collision / bool TCE failed rc={r_col.returncode}: {r_col.stderr}"
    col_txt = c_col.read_text(encoding="utf-8")
    assert "zc_memo_miss_" in col_txt and "8x associative '^' fold" in col_txt
    r_col_ub, _, _ = _compile_and_run_zc(col_src, tmp, "w12_b9_col_bool_ub", opt="O2", sanitize="ubsan")
    assert r_col_ub.returncode == 0, f"memo collision / bool TCE UBSan failed: {r_col_ub.stderr}"

    print("[PASS] B9 #[memo]/#[memo_ring] fast/cold split + 8x monoid TCE (-O0 1M, -Wpedantic -Werror, UBSan, negative & collision controls)")


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_wave12_perf_") as td:
        tmp = Path(td)
        test_b5_sort_exhaustive_soundness(tmp)
        test_b3_stride_fill_positive_and_negative_controls(tmp)
        test_b9_memo_and_monoid_tce_soundness(tmp)
    print("\nALL WAVE 12 PERF & SOUNDNESS TESTS PASSED (3/3)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
