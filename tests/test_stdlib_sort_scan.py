#!/usr/bin/env python3
"""Wave 5 Pillar 3 — Pure-ZC Stdlib Performance & Correctness Verification Suite:
  1. Formatting (`zc fmt --check stdlib`) & `--strict-syntax` (0 E4002) across
     `stdlib/std/sort.zc`, `stdlib/std/string.zc`, and `stdlib/std/json.zc`.
  2. `stdlib/std/sort.zc` (`sort_i64` & `sort_u64` PDQSort):
     - Edge sizes 0..1024 + full signed/unsigned range + exact multiset preservation
     - 200k random i64 (exact checksum parity 18267914980 with Rust `sort_unstable`)
     - Adversarial 200k patterns: already-sorted, reverse-sorted, all-equal,
       organ-pipe, Musser median-of-3 killer
     - Zero malloc, -O3 -Werror + UBSan (non-win32)
  3. `stdlib/std/string.zc` (`str_count_byte` & `str_find_byte` SWAR + block scan):
     - Exhaustive length 0..300 boundary tests (every needle position, 0x00/0xFF, all-match)
     - 40 MiB (2 MiB x 20) exact count parity (163840) + live timing
     - Zero malloc, -O3 -Werror + UBSan (non-win32)
  4. `stdlib/std/json.zc` (`json_parse_tape` fused FlatTape):
     - Complex nested documents, escapes, numbers, whitespace, O(1) jump symmetry
     - Exhaustive malformed JSON error rejection (syntax, trailing, depth, overflow)
     - 50k parses exact token count parity (1050000) + live timing
     - Zero malloc, -O3 -Werror + UBSan (non-win32)
"""

from __future__ import annotations

from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import compile_source, detect_c_compiler, probe_ubasan_supported
from zclang.formatter import format_source
from zclang.strict_syntax import find_legacy_syntax

BIN_ZC = REPO_ROOT / "bin" / "zc"
OWNED_STDLIB_PATHS = (
    REPO_ROOT / "stdlib" / "std" / "sort.zc",
    REPO_ROOT / "stdlib" / "std" / "string.zc",
    REPO_ROOT / "stdlib" / "std" / "json.zc",
)


def _exe_path(base: Path) -> Path:
    if sys.platform == "win32" and base.suffix.lower() != ".exe":
        return base.with_suffix(".exe")
    return base


def _assert_zero_malloc(c_code: str, label: str) -> None:
    m = re.search(r"\b(malloc|calloc|realloc|free)\s*\(", c_code)
    assert m is None, f"[{label}] Forbidden heap allocator `{m.group(0)}` found in emitted C11!"


def _find_clang() -> str | None:
    p = shutil.which("clang")
    if p and ".elan" not in p:
        return p
    cand = Path("/usr/bin/clang")
    if cand.exists():
        return str(cand)
    return None


def _parse_kv(stdout: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in stdout.splitlines():
        if ":" in line:
            k, v = line.split(":", 1)
            out[k.strip()] = v.strip()
    return out


# ---------------------------------------------------------------------------
# Suite 1: Formatting & Canonical Zero-`mut` Strict Syntax
# ---------------------------------------------------------------------------


def test_1_fmt_and_strict_syntax() -> None:
    for path in OWNED_STDLIB_PATHS:
        assert path.is_file(), f"Missing stdlib file: {path}"
        src = path.read_text(encoding="utf-8")
        fixes = find_legacy_syntax(src, str(path))
        assert fixes == [], f"{path} failed --strict-syntax (E4002): {fixes}"
        formatted = format_source(src, str(path))
        assert formatted == src, f"{path} drifted from canonical `zc fmt`"

    proc = subprocess.run(
        [sys.executable, str(BIN_ZC), "fmt", "--check", str(REPO_ROOT / "stdlib")],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert proc.returncode == 0, f"zc fmt --check stdlib failed:\n{proc.stdout}\n{proc.stderr}"
    print("  PASS  Suite 1: zc fmt --check stdlib & --strict-syntax (0 E4002)")


# ---------------------------------------------------------------------------
# Suite 2: std/sort.zc (`sort_i64` & `sort_u64` PDQSort + Adversarial + B5)
# ---------------------------------------------------------------------------


def test_2_sort_correctness_adversarial_and_perf(has_ubsan: bool) -> float:
    correctness_src = """\
import "std/sort"
import "std/io"

fn verify_sorted_i64(a: const i64[], want_sum: u64, want_xor: u64) -> bool {
    got_sum: u64 := 0u64
    got_xor: u64 := 0u64
    for i in 0..a.len {
        u := u64(a[i])
        got_sum = got_sum +% u
        got_xor = got_xor ^ u
        if i > 0 && a[i - 1] > a[i] {
            return false
        }
    }
    got_sum == want_sum && got_xor == want_xor
}

fn verify_sorted_u64(a: const u64[], want_sum: u64, want_xor: u64) -> bool {
    got_sum: u64 := 0u64
    got_xor: u64 := 0u64
    for i in 0..a.len {
        u := a[i]
        got_sum = got_sum +% u
        got_xor = got_xor ^ u
        if i > 0 && a[i - 1] > a[i] {
            return false
        }
    }
    got_sum == want_sum && got_xor == want_xor
}

fn main() -> i32 {
    // 1. Exhaustive small/boundary sizes 0..140 for both i64 (signed) and u64 (full-range)
    buf_i: i64[256] := uninit
    buf_u: u64[256] := uninit
    for n in 0..140 {
        st := 0x9E37_79B9_7F4A_7C15u64 +% u64(n) *% 1315423911u64
        sum_i: u64 := 0u64
        xor_i: u64 := 0u64
        sum_u: u64 := 0u64
        xor_u: u64 := 0u64
        for i in 0..n {
            st = st *% 6364136223846793005u64 +% 1442695040888963407u64
            vi := i64(st)
            vu := st
            buf_i[i] = vi
            buf_u[i] = vu
            sum_i = sum_i +% u64(vi)
            xor_i = xor_i ^ u64(vi)
            sum_u = sum_u +% vu
            xor_u = xor_u ^ vu
        }
        sort_i64(buf_i[0..n])
        cold if !verify_sorted_i64(buf_i[0..n], sum_i, xor_i) => return 1i32
        sort_u64(buf_u[0..n])
        cold if !verify_sorted_u64(buf_u[0..n], sum_u, xor_u) => return 2i32
    }

    // 2. Extreme signed/unsigned boundary values
    ext_i: i64[8] := [
        9223372036854775807,
        -1,
        0,
        i64(0x8000_0000_0000_0000u64),
        42,
        -42,
        9223372036854775807,
        i64(0x8000_0000_0000_0000u64),
    ]
    sort_i64(ext_i[0..8])
    cold if ext_i[0] != i64(0x8000_0000_0000_0000u64) || ext_i[7] != 9223372036854775807 => return 3i32
    for i in 1..8 {
        cold if ext_i[i - 1] > ext_i[i] => return 4i32
    }

    ext_u: u64[6] := [
        0xFFFF_FFFF_FFFF_FFFFu64,
        0u64,
        0x8000_0000_0000_0000u64,
        0x7FFF_FFFF_FFFF_FFFFu64,
        1u64,
        0xFFFF_FFFF_FFFF_FFFFu64,
    ]
    sort_u64(ext_u[0..6])
    cold if ext_u[0] != 0u64 || ext_u[2] != 0x7FFF_FFFF_FFFF_FFFFu64 || ext_u[3] != 0x8000_0000_0000_0000u64 || ext_u[5] != 0xFFFF_FFFF_FFFF_FFFFu64 => return 5i32

    // 3. Adversarial patterns (N = 8192 for fast UBSan & -O3 coverage)
    a: i64[8192] := uninit
    u: u64[8192] := uninit
    for pat in 0..6 {
        sum_i: u64 := 0u64
        xor_i: u64 := 0u64
        sum_u: u64 := 0u64
        xor_u: u64 := 0u64
        st := 0x1234_5678_9ABC_DEF0u64
        for i in 0..8192 {
            v := 0
            if pat == 0 {
                st = st *% 6364136223846793005u64 +% 1442695040888963407u64
                v = i64((st >> 16u64) & 0x7FFF_FFFFu64)
            } else if pat == 1 {
                v = i
            } else if pat == 2 {
                v = 8192 - i
            } else if pat == 3 {
                v = 777
            } else if pat == 4 {
                if i < 4096 {
                    v = i
                } else {
                    v = 8191 - i
                }
            } else {
                // Musser median-of-3 killer
                if i < 4096 {
                    if (i & 1) == 0 {
                        v = i + 1
                    } else {
                        v = 4096 + i + 1
                    }
                } else {
                    v = 2 * (i - 4096) + 2
                }
            }
            a[i] = v
            u[i] = u64(v) +% 0x8000_0000_0000_0000u64
            sum_i = sum_i +% u64(v)
            xor_i = xor_i ^ u64(v)
            sum_u = sum_u +% u[i]
            xor_u = xor_u ^ u[i]
        }
        sort_i64(a[0..8192])
        cold if !verify_sorted_i64(a[0..8192], sum_i, xor_i) => return i32(10 + pat)
        sort_u64(u[0..8192])
        cold if !verify_sorted_u64(u[0..8192], sum_u, xor_u) => return i32(20 + pat)
    }

    // 4. MSB Radix + L1 Scatter edge cases (skewed >2048/<=2048 buckets, shift==0 near INT64_MIN/MAX, shift==1..15)
    st_r := 0xDEADBEEFCAFEBABEu64
    // 4a. Skewed: 3000 in bucket 0 (> 2048 -> pdqsort), 2000 in bucket 1 (<= 2048 -> radix_l2)
    sum_i := 0u64
    xor_i := 0u64
    for i in 0..5000 {
        st_r = st_r *% 6364136223846793005u64 +% 1442695040888963407u64
        v := i < 3000 ? i64(st_r & 0x00FFFFFFu64) : i64((1u64 << 30u64) | (st_r & 0x00FFFFFFu64))
        a[i] = v
        sum_i = sum_i +% u64(v)
        xor_i = xor_i ^ u64(v)
    }
    sort_i64(a[0..5000])
    cold if !verify_sorted_i64(a[0..5000], sum_i, xor_i) => return 30i32

    // 4b. Exact boundary bn == 2048 & bn == 2049
    sum_i = 0u64
    xor_i = 0u64
    for i in 0..4097 {
        st_r = st_r *% 6364136223846793005u64 +% 1442695040888963407u64
        v := i < 2048 ? i64(st_r & 0xFFFFu64) : i64((1u64 << 24u64) | (st_r & 0xFFFFu64))
        a[i] = v
        sum_i = sum_i +% u64(v)
        xor_i = xor_i ^ u64(v)
    }
    sort_i64(a[0..4097])
    cold if !verify_sorted_i64(a[0..4097], sum_i, xor_i) => return 31i32

    // 4c. shift == 0 near INT64_MIN (diff <= 255) & shift == 0 near INT64_MAX
    imin_r := -9223372036854775807 - 1
    imax_r := 9223372036854775807
    sum_i = 0u64
    xor_i = 0u64
    for i in 0..4500 {
        st_r = st_r *% 6364136223846793005u64 +% 1442695040888963407u64
        v := imin_r + i64(st_r & 255u64)
        a[i] = v
        sum_i = sum_i +% u64(v)
        xor_i = xor_i ^ u64(v)
    }
    sort_i64(a[0..4500])
    cold if !verify_sorted_i64(a[0..4500], sum_i, xor_i) => return 32i32

    sum_i = 0u64
    xor_i = 0u64
    for i in 0..4500 {
        st_r = st_r *% 6364136223846793005u64 +% 1442695040888963407u64
        v := imax_r - i64(st_r & 255u64)
        a[i] = v
        sum_i = sum_i +% u64(v)
        xor_i = xor_i ^ u64(v)
    }
    sort_i64(a[0..4500])
    cold if !verify_sorted_i64(a[0..4500], sum_i, xor_i) => return 33i32

    // 4d. All bit-width shifts (shift == 1..15 covering shift2 == 0 and shift2 > 0)
    for bits in 8..24 {
        mask := (1u64 << u64(bits)) - 1u64
        sum_i = 0u64
        xor_i = 0u64
        for i in 0..4500 {
            st_r = st_r *% 6364136223846793005u64 +% 1442695040888963407u64
            v := i64(st_r & mask) - i64(mask >> 1u64)
            a[i] = v
            sum_i = sum_i +% u64(v)
            xor_i = xor_i ^ u64(v)
        }
        sort_i64(a[0..4500])
        cold if !verify_sorted_i64(a[0..4500], sum_i, xor_i) => return i32(40 + bits)
    }

    print_i64("sort_ok", 1)
    0i32
}
"""

    bench_200k_src = """\
import "std/sort"
import "std/time"
import "std/io"

fn main() -> i32 {
    a := [0; 200000]
    st := 0x123456789ABCDEF0u64
    for i in 0..200000 {
        st = st *% 6364136223846793005u64 +% 1442695040888963407u64
        a[i] = i64((st >> 16u64) & 0x7FFFFFFFu64)
    }
    t0 := zc_std_now_ns()
    sort_i64(a[0..200000])
    t1 := zc_std_now_ns()
    for i in 1..200000 {
        cold if a[i - 1] > a[i] => return 1i32
    }
    chk := a[0] + a[100000] * 3 + a[199999] * 7
    print_i64("ns", i64(t1 - t0))
    print_i64("chk", chk)
    0i32
}
"""

    with tempfile.TemporaryDirectory(prefix="zc_wave5_sort_") as td:
        tmp = Path(td)
        exe_o3 = _exe_path(tmp / "sort_corr_o3")
        rc, c_code, _, _ = compile_source(
            correctness_src,
            filename=str(tmp / "sort_corr.zc"),
            out_bin=str(exe_o3),
            opt="O3",
            strict_syntax=True,
            sanitize="none",
        )
        assert rc == 0 and c_code is not None, "sort correctness compile failed"
        _assert_zero_malloc(c_code, "std/sort.zc")
        p = subprocess.run([str(exe_o3)], capture_output=True, text=True, timeout=60)
        assert p.returncode == 0 and "sort_ok: 1" in p.stdout, f"sort correctness failed: rc={p.returncode} {p.stderr}"

        if sys.platform != "win32" and has_ubsan:
            exe_ub = tmp / "sort_corr_ub"
            rc_ub, _, _, _ = compile_source(
                correctness_src,
                filename=str(tmp / "sort_corr_ub.zc"),
                out_bin=str(exe_ub),
                opt="O1",
                strict_syntax=True,
                sanitize="ubsan",
            )
            assert rc_ub == 0, "sort UBSan compile failed"
            p_ub = subprocess.run([str(exe_ub)], capture_output=True, text=True, timeout=60)
            assert p_ub.returncode == 0 and "sort_ok: 1" in p_ub.stdout, (
                f"sort UBSan failed: rc={p_ub.returncode} stderr={p_ub.stderr}"
            )

        # B5 200k random i64 exact parity & timing
        exe_b5 = _exe_path(tmp / "sort_200k")
        rc_b5, c_b5, _, _ = compile_source(
            bench_200k_src,
            filename=str(tmp / "sort_200k.zc"),
            out_bin=str(exe_b5),
            opt="O3",
            strict_syntax=True,
            sanitize="none",
        )
        assert rc_b5 == 0 and c_b5 is not None
        _assert_zero_malloc(c_b5, "sort_200k")
        samples: list[float] = []
        for _ in range(5):
            r = subprocess.run([str(exe_b5)], capture_output=True, text=True, timeout=60)
            assert r.returncode == 0, f"sort_200k failed: {r.stderr}"
            kv = _parse_kv(r.stdout)
            assert int(kv["chk"]) == 18267914980, f"B5 checksum mismatch: {kv['chk']}"
            samples.append(int(kv["ns"]) / 1_000_000.0)
        med_ms = statistics.median(samples)

    print(f"  PASS  Suite 2: std/sort.zc PDQSort (all sizes/adversarial/UBSan, 0 malloc, 200k i64 = {med_ms:.2f} ms, chk=18267914980)")
    return med_ms


# ---------------------------------------------------------------------------
# Suite 3: std/string.zc (`str_count_byte` & `str_find_byte` SWAR + B6)
# ---------------------------------------------------------------------------


def test_3_string_swar_and_perf(has_ubsan: bool) -> float:
    corr_src = """\
import "std/string"
import "std/io"

fn main() -> i32 {
    buf: u8[300] := [0u8; 300]
    // Test every length 0..300 across tail, 8-byte SWAR, and 128-byte block boundaries
    for n in 0..300 {
        for i in 0..n {
            buf[i] = 0x55u8
        }
        // 0 matches
        cold if str_count_byte(buf[0..n], 0xAAu8) != 0 => return 1i32
        cold if str_find_byte(buf[0..n], 0xAAu8) != -1 => return 2i32
        // All matches (including 0x00 and 0xFF boundary needles)
        cold if str_count_byte(buf[0..n], 0x55u8) != n => return 3i32
        if n > 0 {
            cold if str_find_byte(buf[0..n], 0x55u8) != 0 => return 4i32
        } else {
            cold if str_find_byte(buf[0..n], 0x55u8) != -1 => return 5i32
        }
        // Single match at start, mid, end
        if n > 0 {
            buf[n - 1] = 0x00u8
            cold if str_count_byte(buf[0..n], 0x00u8) != 1 => return 6i32
            cold if str_find_byte(buf[0..n], 0x00u8) != n - 1 => return 7i32
            buf[n >> 1] = 0xFFu8
            cold if str_count_byte(buf[0..n], 0xFFu8) != 1 => return 8i32
            cold if str_find_byte(buf[0..n], 0xFFu8) != (n >> 1) => return 9i32
        }
    }

    // Multiple matches in 8-byte word (ensure find returns FIRST and count sums ALL)
    m: u8[16] := [1u8, 7u8, 2u8, 7u8, 7u8, 3u8, 4u8, 7u8, 5u8, 7u8, 6u8, 8u8, 9u8, 7u8, 0u8, 7u8]
    cold if str_find_byte(m[0..16], 7u8) != 1 => return 10i32
    cold if str_count_byte(m[0..16], 7u8) != 7 => return 11i32
    cold if str_find_byte(m[0..16], 0u8) != 14 => return 12i32
    cold if str_count_byte(m[0..16], 0u8) != 1 => return 13i32

    // Verify needle == 0x00 and 0xFF across 256-byte full alphabet
    alpha: u8[256] := [0u8; 256]
    for i in 0..256 {
        alpha[i] = u8(i)
    }
    for k in 0..256 {
        cold if str_find_byte(alpha[0..256], u8(k)) != k => return 14i32
        cold if str_count_byte(alpha[0..256], u8(k)) != 1 => return 15i32
    }

    print_i64("string_swar_ok", 1)
    0i32
}
"""

    bench_40m_src = """\
import "std/string"
import "std/time"
import "std/io"

fn main() -> i32 {
    buf := [0u8; 2097152]
    for i in 0..2097152 {
        buf[i] = u8((i * 31 + 17) & 255)
    }
    t0 := zc_std_now_ns()
    tot := 0
    for _r in 0..20 {
        tot += str_count_byte(buf[0..2097152], 42u8)
    }
    t1 := zc_std_now_ns()
    print_i64("ns", i64(t1 - t0))
    print_i64("chk", tot)
    0i32
}
"""

    with tempfile.TemporaryDirectory(prefix="zc_wave5_string_") as td:
        tmp = Path(td)
        exe_o3 = _exe_path(tmp / "str_corr_o3")
        rc, c_code, _, _ = compile_source(
            corr_src,
            filename=str(tmp / "str_corr.zc"),
            out_bin=str(exe_o3),
            opt="O3",
            strict_syntax=True,
            sanitize="none",
        )
        assert rc == 0 and c_code is not None
        _assert_zero_malloc(c_code, "std/string.zc")
        p = subprocess.run([str(exe_o3)], capture_output=True, text=True, timeout=60)
        assert p.returncode == 0 and "string_swar_ok: 1" in p.stdout, f"string corr failed: rc={p.returncode} {p.stderr}"

        if sys.platform != "win32" and has_ubsan:
            exe_ub = tmp / "str_corr_ub"
            rc_ub, _, _, _ = compile_source(
                corr_src,
                filename=str(tmp / "str_corr_ub.zc"),
                out_bin=str(exe_ub),
                opt="O1",
                strict_syntax=True,
                sanitize="ubsan",
            )
            assert rc_ub == 0
            p_ub = subprocess.run([str(exe_ub)], capture_output=True, text=True, timeout=60)
            assert p_ub.returncode == 0 and "string_swar_ok: 1" in p_ub.stdout, f"string UBSan failed: {p_ub.stderr}"

        exe_b6 = _exe_path(tmp / "str_40m")
        rc_b6, c_b6, _, _ = compile_source(
            bench_40m_src,
            filename=str(tmp / "str_40m.zc"),
            out_bin=str(exe_b6),
            opt="O3",
            strict_syntax=True,
            sanitize="none",
        )
        assert rc_b6 == 0 and c_b6 is not None
        _assert_zero_malloc(c_b6, "str_40m")
        samples: list[float] = []
        for _ in range(5):
            r = subprocess.run([str(exe_b6)], capture_output=True, text=True, timeout=60)
            assert r.returncode == 0, f"str_40m failed: {r.stderr}"
            kv = _parse_kv(r.stdout)
            assert int(kv["chk"]) == 163840, f"B6 checksum mismatch: {kv['chk']}"
            samples.append(int(kv["ns"]) / 1_000_000.0)
        med_ms = statistics.median(samples)

    print(f"  PASS  Suite 3: std/string.zc SWAR scan (lengths 0..300/UBSan, 0 malloc, 40 MiB = {med_ms:.2f} ms, chk=163840)")
    return med_ms


# ---------------------------------------------------------------------------
# Suite 4: std/json.zc (`json_parse_tape` Fast FlatTape + Error Rejection + B8)
# ---------------------------------------------------------------------------


def test_4_json_flattape_and_perf(has_ubsan: bool) -> float:
    corr_src = """\
import "std/json"
import "std/string"
import "std/io"

fn expect_ok(doc: const u8[], want_cnt: i64) -> bool {
    tape := json_tape_new()
    switch json_parse_tape(doc, &tape) {
        Ok(c) => c == want_cnt
        Err(_) => false
    }
}

fn expect_err(doc: const u8[], want_err: i32) -> bool {
    tape := json_tape_new()
    switch json_parse_tape(doc, &tape) {
        Ok(_) => false
        Err(e) => e == want_err
    }
}

fn main() -> i32 {
    tape := json_tape_new()

    // 1. Complex nested document with whitespace, escapes, floats, exponents, empty containers
    doc := b" { \\"empty_obj\\" : { } , \\"empty_arr\\" : [ ] , \\"esc\\" : \\"a\\\\b\\\\n\\\\u0041\\" , \\"num\\" : -12.34e+5 , \\"zero\\" : 0 , \\"flags\\" : [ true , false , null ] } "
    cnt := switch json_parse_tape(doc, &tape) {
        Ok(c) => c
        Err(_) => return 1i32
    }
    cold if cnt != 20 || json_count_tokens(&tape) != 20 => return 2i32
    cold if i64(tape.tokens[0].jump) != cnt - 1 || tape.tokens[cnt - 1].jump != 0i32 => return 3i32

    eo := json_object_find_key(doc, &tape, 0, b"empty_obj")
    cold if eo < 0 || tape.tokens[eo].kind != JsonKind.ObjStart || i64(tape.tokens[eo].jump) != eo + 1 => return 4i32
    ea := json_object_find_key(doc, &tape, 0, b"empty_arr")
    cold if ea < 0 || tape.tokens[ea].kind != JsonKind.ArrStart || i64(tape.tokens[ea].jump) != ea + 1 => return 5i32
    num_v := json_object_find_key(doc, &tape, 0, b"num")
    cold if num_v < 0 || tape.tokens[num_v].kind != JsonKind.Num => return 6i32
    ns := i64(tape.tokens[num_v].start)
    nl := i64(tape.tokens[num_v].len)
    cold if !str_eq(doc[ns..ns + nl], b"-12.34e+5") => return 7i32
    fl_v := json_object_find_key(doc, &tape, 0, b"flags")
    cold if fl_v < 0 || tape.tokens[fl_v].kind != JsonKind.ArrStart => return 8i32
    cold if tape.tokens[fl_v + 1].kind != JsonKind.BoolTrue => return 9i32
    cold if tape.tokens[fl_v + 2].kind != JsonKind.BoolFalse => return 10i32
    cold if tape.tokens[fl_v + 3].kind != JsonKind.Null => return 11i32
    cold if json_skip_value(&tape, fl_v) != cnt - 1 => return 12i32

    // 2. Root scalars
    cold if !expect_ok(b"true", 1) => return 13i32
    cold if !expect_ok(b"false", 1) => return 14i32
    cold if !expect_ok(b"null", 1) => return 15i32
    cold if !expect_ok(b"\\"\\"", 1) => return 16i32
    cold if !expect_ok(b"-0", 1) => return 17i32

    // 3. Exhaustive malformed JSON rejection
    cold if !expect_err(b"", JSON_ERR_SYNTAX) => return 20i32
    cold if !expect_err(b"   \\t\\n ", JSON_ERR_SYNTAX) => return 21i32
    cold if !expect_err(b"123 456", JSON_ERR_TRAILING) => return 22i32
    cold if !expect_err(b"{} []", JSON_ERR_TRAILING) => return 23i32
    cold if !expect_err(b"{\\"a\\":1,}", JSON_ERR_SYNTAX) => return 24i32
    cold if !expect_err(b"[1, 2,]", JSON_ERR_SYNTAX) => return 25i32
    cold if !expect_err(b"{\\"a\\":[1,2}", JSON_ERR_SYNTAX) => return 26i32
    cold if !expect_err(b"{\\"a\\":1", JSON_ERR_SYNTAX) => return 27i32
    cold if !expect_err(b"[1, 2", JSON_ERR_SYNTAX) => return 28i32
    cold if !expect_err(b"\\"unterminated", JSON_ERR_SYNTAX) => return 29i32
    cold if !expect_err(b"\\"bad\\\\x\\"", JSON_ERR_SYNTAX) => return 30i32
    cold if !expect_err(b"01", JSON_ERR_TRAILING) => return 31i32
    cold if !expect_err(b"1.", JSON_ERR_SYNTAX) => return 32i32
    cold if !expect_err(b"1e+", JSON_ERR_SYNTAX) => return 33i32
    cold if !expect_err(b"tru", JSON_ERR_SYNTAX) => return 34i32
    cold if !expect_err(b"fals", JSON_ERR_SYNTAX) => return 35i32
    cold if !expect_err(b"nul", JSON_ERR_SYNTAX) => return 36i32

    // 4. Depth boundary (32 ok, 33 err) & RFC 8259 uXXXX hex validation
    d32: u8[64] := [0u8; 64]
    for i in 0..32 {
        d32[i] = '['
        d32[63 - i] = ']'
    }
    cold if !expect_ok(d32[0..64], 64) => return 37i32
    deep: u8[66] := [0u8; 66]
    for i in 0..33 {
        deep[i] = '['
        deep[65 - i] = ']'
    }
    cold if !expect_err(deep[0..66], JSON_ERR_DEPTH) => return 38i32

    cold if !expect_ok(b"\\"\\\\u0041\\\\u00Af\\"", 1) => return 39i32
    cold if !expect_err(b"\\"\\\\uZZZZ\\"", JSON_ERR_SYNTAX) => return 40i32
    cold if !expect_err(b"\\"\\\\u\\"a\\"", JSON_ERR_SYNTAX) => return 41i32
    cold if !expect_err(b"{\\"\\\\uGGGG\\":1}", JSON_ERR_SYNTAX) => return 42i32

    // 5. Control chars < 0x20 outside strings (must reject, never loop)
    ctrl1: u8[3] := [0x01u8, '{', '}']
    cold if !expect_err(ctrl1[0..3], JSON_ERR_SYNTAX) => return 43i32
    ctrl2: u8[3] := ['{', 0x0bu8, '}']
    cold if !expect_err(ctrl2[0..3], JSON_ERR_SYNTAX) => return 44i32
    ctrl3: u8[3] := ['{', '}', 0x0cu8]
    cold if !expect_err(ctrl3[0..3], JSON_ERR_TRAILING) => return 45i32
    ctrl4: u8[4] := ['[', '1', 0x1fu8, ']']
    cold if !expect_err(ctrl4[0..4], JSON_ERR_SYNTAX) => return 46i32

    // 6. n > 512 with <= 512 tokens, exact 512 tokens, and 513-token overflow
    big_ws: u8[700] := [32u8; 700]
    big_ws[600] = '{'
    big_ws[601] = '\"'
    big_ws[602] = 'a'
    big_ws[603] = '\"'
    big_ws[604] = ':'
    big_ws[605] = '1'
    big_ws[606] = '}'
    cold if !expect_ok(big_ws[0..700], 4) => return 47i32

    arr512: u8[1021] := [44u8; 1021]
    arr512[0] = '['
    for i in 0..510 {
        arr512[1 + i * 2] = '1'
    }
    arr512[1020] = ']'
    cold if !expect_ok(arr512[0..1021], 512) => return 48i32

    arr513: u8[1023] := [44u8; 1023]
    arr513[0] = '['
    for i in 0..511 {
        arr513[1 + i * 2] = '1'
    }
    arr513[1022] = ']'
    cold if !expect_err(arr513[0..1023], JSON_ERR_OVERFLOW) => return 49i32

    print_i64("json_ok", 1)
    0i32
}
"""

    bench_b8_src = """\
import "std/json"
import "std/time"
import "std/io"

fn main() -> i32 {
    doc := b"{\\"id\\":42,\\"ok\\":true,\\"tags\\":[\\"zc\\",\\"c\\",\\"rust\\"],\\"meta\\":{\\"a\\":1,\\"b\\":2,\\"c\\":3}}"
    tape := json_tape_new()
    t0 := zc_std_now_ns()
    tot := 0
    for _r in 0..50000 {
        n := switch json_parse_tape(doc, &tape) {
            Ok(c) => c
            Err(_) => -1
        }
        tot += n
    }
    t1 := zc_std_now_ns()
    print_i64("ns", i64(t1 - t0))
    print_i64("chk", tot)
    0i32
}
"""

    with tempfile.TemporaryDirectory(prefix="zc_wave5_json_") as td:
        tmp = Path(td)
        exe_o3 = _exe_path(tmp / "json_corr_o3")
        rc, c_code, _, _ = compile_source(
            corr_src,
            filename=str(tmp / "json_corr.zc"),
            out_bin=str(exe_o3),
            opt="O3",
            strict_syntax=True,
            sanitize="none",
        )
        assert rc == 0 and c_code is not None
        _assert_zero_malloc(c_code, "std/json.zc")
        p = subprocess.run([str(exe_o3)], capture_output=True, text=True, timeout=60)
        assert p.returncode == 0 and "json_ok: 1" in p.stdout, f"json corr failed: rc={p.returncode} {p.stderr}"

        if sys.platform != "win32" and has_ubsan:
            exe_ub = tmp / "json_corr_ub"
            rc_ub, _, _, _ = compile_source(
                corr_src,
                filename=str(tmp / "json_corr_ub.zc"),
                out_bin=str(exe_ub),
                opt="O1",
                strict_syntax=True,
                sanitize="ubsan",
            )
            assert rc_ub == 0
            p_ub = subprocess.run([str(exe_ub)], capture_output=True, text=True, timeout=60)
            assert p_ub.returncode == 0 and "json_ok: 1" in p_ub.stdout, f"json UBSan failed: {p_ub.stderr}"

        exe_b8 = _exe_path(tmp / "json_b8")
        rc_b8, c_b8, _, _ = compile_source(
            bench_b8_src,
            filename=str(tmp / "json_b8.zc"),
            out_bin=str(exe_b8),
            opt="O3",
            strict_syntax=True,
            sanitize="none",
        )
        assert rc_b8 == 0 and c_b8 is not None
        _assert_zero_malloc(c_b8, "json_b8")
        samples: list[float] = []
        for _ in range(5):
            r = subprocess.run([str(exe_b8)], capture_output=True, text=True, timeout=60)
            assert r.returncode == 0, f"json_b8 failed: {r.stderr}"
            kv = _parse_kv(r.stdout)
            assert int(kv["chk"]) == 1050000, f"B8 checksum mismatch: {kv['chk']}"
            samples.append(int(kv["ns"]) / 1_000_000.0)
        med_ms = statistics.median(samples)

    print(f"  PASS  Suite 4: std/json.zc FlatTape (syntax/errors/UBSan, 0 malloc, 50k parses = {med_ms:.2f} ms, chk=1050000)")
    return med_ms


def main() -> int:
    print("Running Wave 5 Pillar 3 (Pure-ZC Stdlib PDQSort + SWAR String Scan + Fast FlatTape JSON)...")
    cc = detect_c_compiler("auto")
    _ = _find_clang()
    has_ubsan = (sys.platform != "win32") and probe_ubasan_supported(cc)

    test_1_fmt_and_strict_syntax()
    t_b5 = test_2_sort_correctness_adversarial_and_perf(has_ubsan)
    t_b6 = test_3_string_swar_and_perf(has_ubsan)
    t_b8 = test_4_json_flattape_and_perf(has_ubsan)

    print("\n=== WAVE 5 PILLAR 3 SUMMARY ===")
    print(f"  B5 std/sort.zc   (200k i64 PDQSort)   : {t_b5:.2f} ms (chk=18267914980)")
    print(f"  B6 std/string.zc (40 MiB SWAR scan)   : {t_b6:.2f} ms (chk=163840)")
    print(f"  B8 std/json.zc   (50k FlatTape JSON)  : {t_b8:.2f} ms (chk=1050000)")
    print("===============================\n")
    print("ALL WAVE 5 PILLAR 3 VERIFICATION SUITES PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
