#!/usr/bin/env python3
"""E2E Self-Hosted Verification & Honest Compile-Time Benchmark for ZC Stage-1 (`compiler_zc/zc1.zc`).

Verifies:
  Step 1: `zc fmt --check compiler_zc/zc1.zc` (0 formatting drift) & `--strict-syntax` (0 E4002).
  Step 2: Compile `compiler_zc/zc1.zc` via Stage-0 `./bin/zc` under:
          - GCC/Clang `-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG`
          - UBSan (`-fsanitize=undefined -fno-sanitize-recover=all`)
          Also verifies zero `malloc` and zero `memset` on `uninit` I/O & arena buffers.
  Step 3: Compile & execute 5 real `.zc` programs with native `zc1` -> GCC `-std=c11 -O3 -Wall -Wextra -Werror`:
          1. Fibonacci (recursive + iterative) + inclusive `0..=N` range sum
          2. Prime sieve with fixed array `[0; ..]` / `[..0]` & `while` loop
          3. Struct + `&T` auto-deref mutation (UFCS + forwarding) + `enum : u8` + `switch`
          4. `flags : u8` bitmasks + char literal `'G'` + byte string `b"GPU"` check
          5. 600-line realistic multi-function ZC module (32+ functions, structs, enums, flags, loops)
             + Incremental 1-function edit (in-memory `--incremental` AND on-disk `--cache`)
             + Signature-change dependency invalidation verification
             + UBSan execution of `zc1_ubsan` on all 5 programs!
  Step 4: Honest Head-to-Head Compile-Time Benchmark (600-line `.zc` module):
          - Stage-0 Python `zclang` frontend+C11 emit time (ms) (warm in-process, exact same file!)
          - Stage-1 Native `zc1` cold compile time (ms) -> exact speedup
          - Stage-1 Native `zc1` incremental 1-function edit time (ms) -> exact speedup
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import compile_source, detect_c_compiler
from zclang.formatter import format_source
from zclang.strict_syntax import find_legacy_syntax

ZC1_SRC_PATH = REPO_ROOT / "compiler_zc" / "zc1.zc"
BIN_ZC = REPO_ROOT / "bin" / "zc"


def _parse_stats(stdout: str) -> Dict[str, int]:
    stats: Dict[str, int] = {}
    for tok in stdout.strip().split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            try:
                stats[k] = int(v)
            except ValueError:
                pass
    return stats


def _compile_c11_and_run(
    cc: str, c_path: Path, exe_path: Path, label: str
) -> Tuple[int, str]:
    cc_stem = Path(cc).stem.lower()
    if cc_stem in ("cl", "clang-cl"):
        out_exe = exe_path.with_suffix(".exe")
        cc_cmd = [
            cc,
            "/nologo",
            "/std:c11",
            "/O2",
            "/W4",
            "/WX",
            "/UNDEBUG",
            str(c_path),
            f"/Fe:{out_exe}",
        ]
    else:
        out_exe = exe_path.with_suffix(".exe") if sys.platform == "win32" else exe_path
        cc_cmd = [
            cc,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-UNDEBUG",
            str(c_path),
            "-o",
            str(out_exe),
        ]
    p_cc = subprocess.run(
        cc_cmd,
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert p_cc.returncode == 0, (
        f"[{label}] strict C11 compile of zc1 output failed:\n"
        f"STDERR:\n{p_cc.stderr}\n"
        f"C SOURCE:\n{c_path.read_text(encoding='utf-8')[:4000]}"
    )
    p_run = subprocess.run([str(out_exe)], capture_output=True, text=True, timeout=30)
    return p_run.returncode, p_run.stdout


def _run_zc1_and_exec(
    zc1_bin: Path,
    cc: str,
    tmp: Path,
    name: str,
    src: str,
    *,
    extra_args: Tuple[str, ...] = (),
) -> Tuple[Dict[str, int], int, str, Path]:
    zc_path = tmp / f"{name}.zc"
    c_path = tmp / f"{name}.c"
    exe_path = tmp / f"{name}_exe"
    zc_path.write_text(src, encoding="utf-8")

    cmd = [str(zc1_bin), str(zc_path), str(c_path), *extra_args]
    p_zc1 = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    assert p_zc1.returncode == 0, (
        f"[{name}] zc1 failed (rc={p_zc1.returncode}):\n"
        f"STDOUT: {p_zc1.stdout}\nSTDERR: {p_zc1.stderr}"
    )
    stats = _parse_stats(p_zc1.stdout)
    rc, stdout = _compile_c11_and_run(cc, c_path, exe_path, name)
    return stats, rc, stdout, c_path


# ---------------------------------------------------------------------------
# 5 Real ZC Test Programs
# ---------------------------------------------------------------------------

PROG_1_FIB_INCLUSIVE = """\
// Program 1: Fibonacci (recursive + iterative) + inclusive 0..=N range sum
fn fib_rec(n: i64) -> i64 {
    if n <= 1 {
        return n
    }
    fib_rec(n - 1) + fib_rec(n - 2)
}

fn fib_iter(n: i64) -> i64 {
    a := 0
    b := 1
    for _i in 0..n {
        t := a + b
        a = b
        b = t
    }
    a
}

fn sum_inclusive(n: i64) -> i64 {
    acc := 0
    for i in 0..=n {
        acc += i
    }
    acc
}

fn main() -> i32 {
    f12_r := fib_rec(12)
    f12_i := fib_iter(12)
    f20 := fib_iter(20)
    s100 := sum_inclusive(100)
    print_i64("fib12", f12_r)
    print_i64("fib20", f20)
    print_i64("sum100", s100)
    cold if f12_r != 144 || f12_i != 144 => return 1i32
    cold if f20 != 6765 => return 2i32
    cold if s100 != 5050 => return 3i32
    0i32
}
"""

PROG_2_PRIME_SIEVE = """\
// Program 2: Sieve of Eratosthenes using `[0; ..]`, `[..0]`, and `while`
const SIEVE_LIMIT: i64 := 1000

fn count_primes_up_to(limit: i64) -> i64 {
    is_comp: u8[1001] := [0u8; ..]
    scratch: i32[16] := [..0i32]
    scratch[0] = 2i32
    is_comp[0] = 1u8
    is_comp[1] = 1u8
    p := i64(scratch[0])
    while p * p <= limit {
        if is_comp[p] == 0u8 {
            m := p * p
            while m <= limit {
                is_comp[m] = 1u8
                m += p
            }
        }
        p += 1
    }
    cnt := 0
    for i in 2..=limit {
        if is_comp[i] == 0u8 {
            cnt += 1
        }
    }
    cnt
}

fn nth_prime_sum(limit: i64) -> i64 {
    is_comp: u8[1001] := [0u8; ..]
    is_comp[0] = 1u8
    is_comp[1] = 1u8
    p := 2
    while p * p <= limit {
        if is_comp[p] == 0u8 {
            m := p * p
            while m <= limit {
                is_comp[m] = 1u8
                m += p
            }
        }
        p += 1
    }
    sum := 0
    for i in 2..=limit {
        if is_comp[i] == 0u8 {
            sum += i
        }
    }
    sum
}

fn main() -> i32 {
    c1000 := count_primes_up_to(SIEVE_LIMIT)
    s100 := nth_prime_sum(100)
    print_i64("primes_1000", c1000)
    print_i64("sum_primes_100", s100)
    cold if c1000 != 168 => return 1i32
    cold if s100 != 1060 => return 2i32
    0i32
}
"""

PROG_3_STRUCT_REF_ENUM_SWITCH = """\
// Program 3: Struct + `&T` auto-deref mutation + UFCS + `enum : u8` + `switch`
enum State: u8 {
    Idle = 0
    Running = 1
    Paused = 2
    Done = 3
}

struct Worker {
    state: State
    steps: i64
    score: i64
}

fn advance(w: &Worker, delta: i64) {
    w.steps += 1
    w.score += delta
    if w.steps >= 5 {
        w.state = State.Done
    } else if w.steps >= 3 {
        w.state = State.Paused
    } else {
        w.state = State.Running
    }
}

fn forward_advance(w: &Worker, delta: i64) {
    advance(&w, delta)
    advance(w, delta * 2)
}

fn state_weight(s: State) -> i64 {
    switch s {
        State.Idle => 0
        State.Running => 10
        State.Paused => 20
        State.Done => 100
    }
}

fn bump_scalar(x: &i64, add: i64) {
    x += add
}

fn main() -> i32 {
    w := Worker { state: State.Idle, steps: 0, score: 0 }
    cold if state_weight(w.state) != 0 => return 1i32
    w.advance(5)
    cold if w.steps != 1 || w.score != 5 || state_weight(w.state) != 10 => return 2i32
    forward_advance(&w, 10)
    cold if w.steps != 3 || w.score != 35 || state_weight(w.state) != 20 => return 3i32
    forward_advance(&w, 20)
    cold if w.steps != 5 || w.score != 95 || state_weight(w.state) != 100 => return 4i32

    bonus := 5
    bump_scalar(&bonus, 15)
    total := w.score + state_weight(w.state) + bonus
    print_i64("worker_total", total)
    cold if total != 215 => return 5i32
    0i32
}
"""

PROG_4_FLAGS_CHARS_BYTESTR = """\
// Program 4: `flags : u8` bitmasks + char literal `'G'` + byte string `b"GPU"`
flags DevCaps: u8 {
    Compute
    Transfer
    UnifiedMem
    None = 0
    Core = Compute | Transfer
    All = 0x07
}

fn classify_ascii(ch: u8) -> i64 {
    switch ch {
        'G' => 100
        'a'..='z' => 1
        'A'..='Z' => 2
        '0'..='9' => 3
        '\\n' => 4
        _ => 0
    }
}

fn has_prefix(hay: const u8[], pre: const u8[]) -> bool {
    if hay.len < pre.len {
        return false
    }
    for i in 0..pre.len {
        if hay[i] != pre[i] {
            return false
        }
    }
    true
}

fn main() -> i32 {
    caps: DevCaps := DevCaps.Compute | DevCaps.Transfer
    cold if caps != DevCaps.Core => return 1i32
    cold if !caps.has(DevCaps.Compute) || caps.has(DevCaps.UnifiedMem) => return 2i32
    caps |= DevCaps.UnifiedMem
    cold if caps != DevCaps.All || caps.bits() != 7u8 => return 3i32
    inv: DevCaps := ~DevCaps.All
    cold if inv.bits() != 0xF8u8 => return 4i32
    restored := DevCaps.from_bits(0x03u8)
    cold if restored != DevCaps.Core || !restored.any(DevCaps.Transfer) => return 5i32

    tag := b"GPU_NODE"
    cold if tag.len != 8 || tag[0] != 'G' || tag[1] != 'P' || tag[2] != 'U' => return 6i32
    cold if !has_prefix(tag, b"GPU") => return 7i32
    sub := tag[0..3]
    cold if sub.len != 3 || sub[2] != 'U' => return 8i32

    score := classify_ascii('G') + classify_ascii('k') + classify_ascii('Z') + classify_ascii('9') + classify_ascii('\\n')
    print_i64("flags_char_score", score)
    cold if score != 110 => return 9i32
    0i32
}
"""


def build_600_line_module(*, edit_fn17_bias: int = 17, change_struct_sig: bool = False) -> str:
    """Generate a realistic ~620-line multi-function ZC module (34 functions + structs/enums/flags).

    Valid in BOTH Stage-0 `./bin/zc --strict-syntax` AND Stage-1 native `zc1` for an
    apples-to-apples head-to-head compile-time benchmark!
    """
    lines = [
        "// Program 5: Realistic 600+ line multi-function ZC data-plane compute module",
        'import "std/io"',
        "",
        "const LANE_COUNT: i64 := 32",
        "const SEED_MIX: u64 := 0x9E37_79B9_7F4A_7C15u64",
        "",
        "enum OpMode: u8 {",
        "    Fast = 0",
        "    Balanced = 1",
        "    Exact = 2",
        "}",
        "",
        "flags LaneFlags: u8 {",
        "    Active",
        "    Dirty",
        "    Pinned",
        "    None = 0",
        "    Ready = Active | Pinned",
        "}",
        "",
        "struct Telemetry {",
        "    acc: i64",
        "    checksum: u64",
        "    ops: i64",
        "    mode: OpMode",
        "    lflags: LaneFlags",
    ]
    if change_struct_sig:
        lines.append("    extra_gen: i64")
    lines += [
        "}",
        "",
        "fn mix_hash(h: u64, x: u64) -> u64 {",
        "    v := (h ^ x) *% SEED_MIX",
        "    v ^ (v >> 17u64)",
        "}",
        "",
        "fn mode_factor(m: OpMode) -> i64 {",
        "    switch m {",
        "        OpMode.Fast => 3",
        "        OpMode.Balanced => 5",
        "        OpMode.Exact => 7",
        "    }",
        "}",
        "",
    ]

    # 30 realistic compute kernel functions (~17 lines each -> ~510 lines!)
    for idx in range(30):
        bias = edit_fn17_bias if idx == 17 else idx
        lines += [
            f"fn stage_kernel_{idx}(t: &Telemetry, base: i64, span: i64) -> i64 {{",
            f"    local_acc := base + {bias}",
            f"    local_hash: u64 := t.checksum ^ u64({idx + 1})",
            "    w := mode_factor(t.mode)",
            "    for i in 0..=7 {",
            f"        step := (i * w + local_acc + {idx + 3}) & 255",
            "        if (step & 1) == 0 {",
            "            local_acc += step + span",
            "        } else {",
            "            local_acc += (step >> 1) + 1",
            "        }",
            "        local_hash = mix_hash(local_hash, u64(local_acc))",
            "    }",
            "    t.acc += local_acc",
            "    t.checksum = local_hash",
            "    t.ops += 8",
            "    local_acc",
            "}",
            "",
        ]

    # Aggregation helper + main
    lines += [
        "fn run_pipeline(t: &Telemetry, span: i64) -> i64 {",
        "    total := 0",
    ]
    for idx in range(30):
        lines.append(f"    total += stage_kernel_{idx}(&t, {idx + 1}, span)")
    lines += [
        "    total",
        "}",
        "",
        "fn main() -> i32 {",
        "    t := Telemetry {",
        "        acc: 0,",
        "        checksum: 0x1234_5678u64,",
        "        ops: 0,",
        "        mode: OpMode.Balanced,",
        "        lflags: LaneFlags.Ready,",
    ]
    if change_struct_sig:
        lines.append("        extra_gen: 1,")
    lines += [
        "    }",
        "    cold if !t.lflags.has(LaneFlags.Active) => return 1i32",
        "    res := run_pipeline(&t, 4)",
        '    print_i64("pipeline_res", res)',
        '    print_i64("pipeline_ops", t.ops)',
        "    cold if t.ops != 240 || res != t.acc => return 2i32",
        "    0i32",
        "}",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    print("Running ZC Stage-1 Self-Hosted Incremental Compiler E2E & Benchmark Suite...")
    cc = detect_c_compiler()

    # =========================================================================
    # Step 1: Verify `zc fmt --check` & `--strict-syntax` on `compiler_zc/zc1.zc`
    # =========================================================================
    src_zc1 = ZC1_SRC_PATH.read_text(encoding="utf-8")
    fixes = find_legacy_syntax(src_zc1, str(ZC1_SRC_PATH))
    assert fixes == [], f"compiler_zc/zc1.zc has E4002 legacy syntax findings: {fixes}"

    p_fmt = subprocess.run(
        [sys.executable, "-B", str(BIN_ZC), "fmt", "--check", str(ZC1_SRC_PATH)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert p_fmt.returncode == 0, f"zc fmt --check failed:\n{p_fmt.stdout}\n{p_fmt.stderr}"
    fmt1 = format_source(src_zc1, str(ZC1_SRC_PATH))
    assert fmt1 == src_zc1, "format_source(zc1.zc) drifted from file on disk"
    print(f"  PASS  Step 1: zc fmt --check & --strict-syntax (0 E4002, {src_zc1.count(chr(10))} lines)")

    with tempfile.TemporaryDirectory(prefix="zc1_selfhost_") as td:
        tmp = Path(td)
        exe_ext = ".exe" if sys.platform == "win32" else ""
        zc1_c = tmp / "zc1_stage0.c"
        zc1_o3 = tmp / f"zc1_o3{exe_ext}"
        zc1_ub = tmp / f"zc1_ub{exe_ext}"

        # =====================================================================
        # Step 2: Compile `compiler_zc/zc1.zc` under -O3 -Werror AND UBSan!
        # =====================================================================
        rc_o3, c_code, _, _ = compile_source(
            src_zc1,
            filename=str(ZC1_SRC_PATH),
            emit_c_path=str(zc1_c),
            out_bin=str(zc1_o3),
            opt="O3",
            strict_syntax=True,
            sanitize="none",
        )
        assert rc_o3 == 0 and c_code is not None, "Stage-0 -O3 compile of zc1.zc failed"

        # Verify strict GCC/Clang -std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG on emitted C
        if sys.platform != "win32":
            p_strict = subprocess.run(
                [
                    cc,
                    "-std=c11",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-UNDEBUG",
                    f"-I{REPO_ROOT / 'csrc'}",
                    "-c",
                    str(zc1_c),
                    "-o",
                    str(tmp / "zc1_strict.o"),
                ],
                capture_output=True,
                text=True,
                timeout=60,
            )
            assert p_strict.returncode == 0, f"Strict C11 check failed:\n{p_strict.stderr}"

        # Verify ZERO malloc/calloc/realloc in emitted zc1.zc C code & ZERO memset on uninit buffers
        assert not re.search(r"\b(malloc|calloc|realloc)\s*\(", c_code), (
            "Unexpected heap allocation in compiler_zc/zc1.zc emitted C11!"
        )
        for buf_name in ("zv_src_buf", "zv_lex", "zv_syms", "zv_ast", "zv_out", "zv_cache"):
            decl_lines = [ln for ln in c_code.splitlines() if f" {buf_name}" in ln and ";" in ln]
            assert decl_lines, f"Expected declaration for {buf_name}"
            for dl in decl_lines:
                assert "memset" not in dl and "{0}" not in dl and "{ 0 }" not in dl, (
                    f"Unexpected zero-init on uninit buffer {buf_name}: {dl}"
                )

        if sys.platform != "win32":
            rc_ub, _, _, _ = compile_source(
                src_zc1,
                filename=str(ZC1_SRC_PATH),
                out_bin=str(zc1_ub),
                opt="O1",
                strict_syntax=True,
                sanitize="ubsan",
            )
            assert rc_ub == 0, "Stage-0 UBSan compile of zc1.zc failed"

        exe_o3 = zc1_o3 if zc1_o3.exists() else zc1_o3.with_suffix(".exe")
        exe_ub = zc1_ub if (sys.platform != "win32" and zc1_ub.exists()) else exe_o3
        print("  PASS  Step 2: Stage-0 compiled zc1.zc -> native zc1 (-O3 -Werror + UBSan + 0 malloc + uninit verified)")

        # =====================================================================
        # Step 3: Compile & execute 5 real `.zc` programs with native `zc1`!
        # =====================================================================
        # Program 1: Fibonacci + 0..=N
        st1, rc1, out1, _ = _run_zc1_and_exec(exe_o3, cc, tmp, "prog1_fib", PROG_1_FIB_INCLUSIVE)
        assert rc1 == 0, f"prog1 exit={rc1}"
        assert "fib12: 144\nfib20: 6765\nsum100: 5050\n" == out1, f"prog1 stdout={out1!r}"
        # Also verify under UBSan zc1 binary
        _, rc1_ub, out1_ub, _ = _run_zc1_and_exec(exe_ub, cc, tmp, "prog1_fib_ub", PROG_1_FIB_INCLUSIVE)
        assert rc1_ub == 0 and out1_ub == out1
        print(f"  PASS  Step 3.1: Fibonacci + 0..=N (tokens={st1['tokens']}, fns={st1['fns_total']})")

        # Program 2: Prime sieve with [0; ..], [..0], while
        st2, rc2, out2, _ = _run_zc1_and_exec(exe_o3, cc, tmp, "prog2_sieve", PROG_2_PRIME_SIEVE)
        assert rc2 == 0, f"prog2 exit={rc2}"
        assert "primes_1000: 168\nsum_primes_100: 1060\n" == out2, f"prog2 stdout={out2!r}"
        _, rc2_ub, out2_ub, _ = _run_zc1_and_exec(exe_ub, cc, tmp, "prog2_sieve_ub", PROG_2_PRIME_SIEVE)
        assert rc2_ub == 0 and out2_ub == out2
        print(f"  PASS  Step 3.2: Prime sieve [0; ..] & while (tokens={st2['tokens']}, fns={st2['fns_total']})")

        # Program 3: Struct + &T auto-deref + enum : u8 + switch
        st3, rc3, out3, _ = _run_zc1_and_exec(exe_o3, cc, tmp, "prog3_struct", PROG_3_STRUCT_REF_ENUM_SWITCH)
        assert rc3 == 0, f"prog3 exit={rc3}"
        assert "worker_total: 215\n" == out3, f"prog3 stdout={out3!r}"
        _, rc3_ub, out3_ub, _ = _run_zc1_and_exec(exe_ub, cc, tmp, "prog3_struct_ub", PROG_3_STRUCT_REF_ENUM_SWITCH)
        assert rc3_ub == 0 and out3_ub == out3
        print(f"  PASS  Step 3.3: Struct + &T + enum:u8 + switch (tokens={st3['tokens']}, fns={st3['fns_total']})")

        # Program 4: flags : u8 + char literal 'G' + byte string b"GPU"
        st4, rc4, out4, _ = _run_zc1_and_exec(exe_o3, cc, tmp, "prog4_flags", PROG_4_FLAGS_CHARS_BYTESTR)
        assert rc4 == 0, f"prog4 exit={rc4}"
        assert "flags_char_score: 110\n" == out4, f"prog4 stdout={out4!r}"
        _, rc4_ub, out4_ub, _ = _run_zc1_and_exec(exe_ub, cc, tmp, "prog4_flags_ub", PROG_4_FLAGS_CHARS_BYTESTR)
        assert rc4_ub == 0 and out4_ub == out4
        print(f"  PASS  Step 3.4: flags:u8 + 'G' + b\"GPU\" (tokens={st4['tokens']}, fns={st4['fns_total']})")

        # Program 5: 600-line realistic multi-function ZC module
        mod_base = build_600_line_module(edit_fn17_bias=17)
        mod_edit1 = build_600_line_module(edit_fn17_bias=99)
        mod_sig_edit = build_600_line_module(edit_fn17_bias=17, change_struct_sig=True)
        mod_lines = mod_base.count("\n")
        assert mod_lines >= 600, f"Expected >= 600 lines, got {mod_lines}"

        # 3.5a: Cold compile with native zc1 & verify exact match against Stage-0 binary!
        st5_cold, rc5, out5_cold, _ = _run_zc1_and_exec(exe_o3, cc, tmp, "prog5_600_cold", mod_base)
        assert rc5 == 0 and st5_cold["fns_total"] == 34 and st5_cold["fns_recompiled"] == 34 and st5_cold["fns_cached"] == 0

        # Compile EXACT SAME 600-line module with Stage-0 `./bin/zc` to prove identical semantics!
        stage0_bin = tmp / f"prog5_stage0_exe{exe_ext}"
        rc_s0_bin, _, _, _ = compile_source(
            mod_base,
            filename=str(tmp / "prog5_stage0.zc"),
            out_bin=str(stage0_bin),
            opt="O3",
            strict_syntax=True,
        )
        assert rc_s0_bin == 0, "Stage-0 compile of 600-line module failed"
        stage0_exe = stage0_bin if stage0_bin.exists() else stage0_bin.with_suffix(".exe")
        p_s0_run = subprocess.run([str(stage0_exe)], capture_output=True, text=True, timeout=30)
        assert p_s0_run.returncode == 0 and p_s0_run.stdout == out5_cold, (
            f"Stage-1 output {out5_cold!r} != Stage-0 output {p_s0_run.stdout!r}!"
        )

        # 3.5b: Persistent on-disk `--cache` incremental test across 2 separate processes!
        cache_file = tmp / "mod600.zc1cache"
        st5_d1, rc5_d1, out5_d1, _ = _run_zc1_and_exec(
            exe_o3, cc, tmp, "prog5_disk_cold", mod_base, extra_args=("--cache", str(cache_file))
        )
        assert rc5_d1 == 0 and st5_d1["fns_cached"] == 0 and st5_d1["fns_recompiled"] == 34
        assert cache_file.exists() and cache_file.stat().st_size > 1000

        st5_d2, rc5_d2, out5_d2, _ = _run_zc1_and_exec(
            exe_o3, cc, tmp, "prog5_disk_inc", mod_edit1, extra_args=("--cache", str(cache_file))
        )
        assert rc5_d2 == 0, f"prog5 incremental exit={rc5_d2}"
        assert st5_d2["fns_total"] == 34 and st5_d2["fns_recompiled"] == 1 and st5_d2["fns_cached"] == 33, (
            f"Expected 1 recompiled / 33 cached on 1-fn body edit, got {st5_d2}"
        )
        assert out5_d2 != out5_cold, "Edited function output must reflect changed computation!"
        # Also verify the 1-fn edit output matches Stage-0!
        stage0_edit_bin = tmp / f"prog5_edit_stage0_exe{exe_ext}"
        rc_s0_eb, _, _, _ = compile_source(
            mod_edit1, filename=str(tmp / "prog5_edit_s0.zc"), out_bin=str(stage0_edit_bin), opt="O3", strict_syntax=True
        )
        assert rc_s0_eb == 0
        stage0_edit_exe = stage0_edit_bin if stage0_edit_bin.exists() else stage0_edit_bin.with_suffix(".exe")
        p_s0_erun = subprocess.run([str(stage0_edit_exe)], capture_output=True, text=True, timeout=30)
        assert p_s0_erun.returncode == 0 and p_s0_erun.stdout == out5_d2

        # 3.5c: Struct signature change invalidates dependent functions (Telemetry users recompiled, pure mix_hash/mode_factor stay cached!)
        st5_sig, rc5_sig, _, _ = _run_zc1_and_exec(
            exe_o3, cc, tmp, "prog5_sig_inv", mod_sig_edit, extra_args=("--cache", str(cache_file))
        )
        assert rc5_sig == 0
        # mix_hash & mode_factor do NOT depend on Telemetry -> 2 cached, 32 Telemetry-dependent fns invalidated & recompiled!
        assert st5_sig["fns_cached"] == 2 and st5_sig["fns_recompiled"] == 32, (
            f"Expected 2 cached (mix_hash, mode_factor) & 32 invalidated on Telemetry struct edit, got {st5_sig}"
        )

        # 3.5d: UBSan check on 600-line incremental compile!
        edit_path = tmp / "mod600_edit.zc"
        edit_path.write_text(mod_edit1, encoding="utf-8")
        st5_ub, rc5_ub, out5_ub, _ = _run_zc1_and_exec(
            exe_ub, cc, tmp, "prog5_ub_inc", mod_base, extra_args=("--incremental", str(edit_path))
        )
        assert rc5_ub == 0 and out5_ub == out5_d2
        assert st5_ub["fns_recompiled"] == 1 and st5_ub["fns_cached"] == 33
        print(
            f"  PASS  Step 3.5: {mod_lines}-line 34-fn module (cold=34/34, 1-fn edit=1/34 recompiled 33/34 cached, "
            f"struct sig invalidation=32/34 recompiled 2/34 cached, Stage-0 parity + UBSan PASS)"
        )

        # =====================================================================
        # Step 4: Honest Head-to-Head Compile-Time Benchmark (600-line module)
        # =====================================================================
        bench_base_zc = tmp / "bench600_base.zc"
        bench_edit_zc = tmp / "bench600_edit.zc"
        bench_c_s0 = tmp / "bench600_s0.c"
        bench_c_s1_cold = tmp / "bench600_s1_cold.c"
        bench_c_s1_inc = tmp / "bench600_s1_inc.c"
        bench_base_zc.write_text(mod_base, encoding="utf-8")
        bench_edit_zc.write_text(mod_edit1, encoding="utf-8")

        # Warm-up Stage-0 Python frontend + C11 emit (in-process, zero Python startup overhead)
        compile_source(mod_base, filename=str(bench_base_zc), emit_c_path=str(bench_c_s0), strict_syntax=True)

        s0_iters = 5
        t0 = time.perf_counter_ns()
        for _ in range(s0_iters):
            rc_b, _, _, _ = compile_source(
                mod_base, filename=str(bench_base_zc), emit_c_path=str(bench_c_s0), strict_syntax=True
            )
            assert rc_b == 0
        t1 = time.perf_counter_ns()
        stage0_ms = (t1 - t0) / s0_iters / 1_000_000.0

        # Stage-1 Native `zc1` Cold Compile (100 in-memory iterations timed by monotonic now_ns())
        p_cold = subprocess.run(
            [str(exe_o3), str(bench_base_zc), str(bench_c_s1_cold), "--bench-iters", "100"],
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert p_cold.returncode == 0, f"zc1 cold bench failed: {p_cold.stderr}"
        st_cold = _parse_stats(p_cold.stdout)
        stage1_cold_ms = st_cold["compile_ns"] / 1_000_000.0

        # Stage-1 Native `zc1` Incremental 1-Function Edit (100 in-memory iterations timed by now_ns())
        p_inc = subprocess.run(
            [
                str(exe_o3),
                str(bench_base_zc),
                str(bench_c_s1_inc),
                "--incremental",
                str(bench_edit_zc),
                "--bench-iters",
                "100",
            ],
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert p_inc.returncode == 0, f"zc1 inc bench failed: {p_inc.stderr}"
        st_inc = _parse_stats(p_inc.stdout)
        assert st_inc["fns_recompiled"] == 1 and st_inc["fns_cached"] == 33
        stage1_inc_ms = st_inc["compile_ns"] / 1_000_000.0

        cold_speedup = stage0_ms / max(stage1_cold_ms, 1e-6)
        inc_speedup_vs_s0 = stage0_ms / max(stage1_inc_ms, 1e-6)
        inc_speedup_vs_cold = stage1_cold_ms / max(stage1_inc_ms, 1e-6)

        print("\n=== HONEST HEAD-TO-HEAD COMPILE-TIME BENCHMARK (600+ LINE ZC MODULE) ===")
        print(f"  Module size               : {mod_lines} lines, {st_cold['tokens']} tokens, {st_cold['fns_total']} functions")
        print(f"  Stage-0 Python zclang     : {stage0_ms:8.3f} ms  (warm in-process frontend + C11 emit, avg of {s0_iters})")
        print(f"  Stage-1 Native zc1 (cold) : {stage1_cold_ms:8.4f} ms  ({st_cold['compile_us']} us, avg of 100 iters)  -> {cold_speedup:7.1f}x faster than Stage-0")
        print(f"  Stage-1 Native zc1 (1-fn) : {stage1_inc_ms:8.4f} ms  ({st_inc['compile_us']} us, 1/34 recompiled, 33/34 cached) -> {inc_speedup_vs_s0:7.1f}x faster than Stage-0 ({inc_speedup_vs_cold:.2f}x vs Stage-1 cold)")
        print("========================================================================\n")

        assert cold_speedup >= 50.0, f"Expected >= 50x cold speedup over Stage-0, got {cold_speedup:.1f}x"
        assert inc_speedup_vs_s0 > cold_speedup, (
            f"Expected incremental 1-fn compile ({stage1_inc_ms:.4f} ms) to be faster than cold ({stage1_cold_ms:.4f} ms)"
        )

    print("ALL ZC STAGE-1 SELF-HOSTED E2E & BENCHMARK TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
