#!/usr/bin/env python3
"""Wave 3 Flagship C — Comprehensive E2E Verification Suite:
  1. Formatting (`zc fmt --check`) & `--strict-syntax` (0 E4002) across all 6 new
     pure-ZC stdlib modules, `examples/12_neural_kkrieger_pure.zc`, and `compiler_zc/zc1.zc`.
  2. Full E2E verification of all 6 pure-ZC zero-malloc stdlib modules:
     - `stdlib/std/succinct.zc` (popcount/rank1/select1/LOUDS navigation)
     - `stdlib/std/delta_state.zc` (DBSP Z-set Abelian insert/retract/consolidate/distinct)
     - `stdlib/std/string.zc` (str_eq/starts_with/find_byte/trim/FNV-1a/parse_i64)
     - `stdlib/std/fmt.zc` (FmtBuf push_byte/bytes/i64/u64/hex/overflow)
     - `stdlib/std/json.zc` (FlatTape tokenizer + O(1) open<->close jumps + syntax errors)
     - `stdlib/std/fs.zc` (fs_write_file/fs_read_file_into/fs_file_exists/fs_file_size)
  3. True 3-Stage Self-Hosting Bootstrap (`compiler_zc/zc1.zc`):
     - Stage-0 `zclang` -> `zc1`
     - Stage-1 `zc1` compiles `compiler_zc/zc1.zc` -> `zc2.c` -> C11 `-O3 -Werror` -> `zc2`
     - Stage-2 `zc2` compiles `compiler_zc/zc1.zc` -> `zc3.c` -> C11 `-O3 -Werror` -> `zc3`
     - Exact Fixed Point: `sha256(zc2.c) == sha256(zc3.c)` (+ Clang & UBSan checks)
     - Stage-3 `zc3` compiles a real `.zc` program importing ALL 6 new pure-ZC stdlib
       modules and produces bit-identical output to Stage-0 `zclang`!
  4. 100% Pure-ZC Neural-.kkrieger (`examples/12_neural_kkrieger_pure.zc`):
     - Compile-time `#[ram_budget(65536)]` verified (<= 65,536 B, 0 malloc)
     - -O3 & UBSan (non-win32) bit-exact execution
     - Valid P6 `64x64` `.ppm` image with non-constant 3D shaded RGB pixels
     - Valid RIFF PCM `.wav` (`22050 Hz`, 16-bit mono, 0.5s) with non-silent synth waveform
"""

from __future__ import annotations

import hashlib
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import wave

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import compile_source, detect_c_compiler, probe_ubasan_supported
from zclang.formatter import format_source
from zclang.strict_syntax import find_legacy_syntax

STDLIB_MODULES = (
    "succinct",
    "delta_state",
    "string",
    "fmt",
    "json",
    "fs",
)
ZC1_SRC_PATH = REPO_ROOT / "compiler_zc" / "zc1.zc"
KKRIEGER_PURE_PATH = REPO_ROOT / "examples" / "12_neural_kkrieger_pure.zc"
BIN_ZC = REPO_ROOT / "bin" / "zc"


def _exe_path(base: Path) -> Path:
    if sys.platform == "win32" and base.suffix.lower() != ".exe":
        return base.with_suffix(".exe")
    return base


def _assert_zero_malloc(c_code: str, label: str) -> None:
    m = re.search(r"\b(malloc|calloc|realloc|free)\s*\(", c_code)
    assert m is None, f"[{label}] Forbidden heap allocator `{m.group(0)}` found in emitted C11!"


def _compile_c11_strict(
    cc: str,
    c_path: Path,
    out_exe: Path,
    label: str,
    *,
    ubsan: bool = False,
) -> Path:
    cc_stem = Path(cc).stem.lower()
    exe = _exe_path(out_exe)
    if cc_stem in ("cl", "clang-cl"):
        cmd = [
            cc,
            "/nologo",
            "/std:c11",
            "/O2",
            "/W4",
            "/WX",
            "/UNDEBUG",
            str(c_path),
            f"/Fe:{exe}",
        ]
    else:
        cmd = [
            cc,
            "-std=c11",
            "-O1" if ubsan else "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-UNDEBUG",
        ]
        if ubsan:
            cmd += ["-g", "-fsanitize=undefined", "-fno-sanitize-recover=all"]
        cmd += [str(c_path), "-o", str(exe)]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
    assert proc.returncode == 0, (
        f"[{label}] C11 compile failed (rc={proc.returncode}):\n"
        f"CMD: {' '.join(cmd)}\nSTDERR:\n{proc.stderr[:4000]}"
    )
    return exe


# ---------------------------------------------------------------------------
# Suite 1: Formatting & Canonical Zero-`mut` Strict Syntax
# ---------------------------------------------------------------------------


def test_1_fmt_and_strict_syntax() -> None:
    targets = [REPO_ROOT / "stdlib" / "std" / f"{m}.zc" for m in STDLIB_MODULES]
    targets += [KKRIEGER_PURE_PATH, ZC1_SRC_PATH]

    for path in targets:
        assert path.is_file(), f"Missing owned ZC file: {path}"
        src = path.read_text(encoding="utf-8")
        fixes = find_legacy_syntax(src, str(path))
        assert fixes == [], f"{path} failed --strict-syntax (E4002): {fixes}"
        formatted = format_source(src, str(path))
        assert formatted == src, f"{path} drifted from canonical `zc fmt`"

    proc = subprocess.run(
        [sys.executable, str(BIN_ZC), "fmt", "--check", *(str(p) for p in targets)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert proc.returncode == 0, f"zc fmt --check failed:\n{proc.stdout}\n{proc.stderr}"
    print(f"  PASS  Suite 1: zc fmt --check & --strict-syntax (0 E4002 across {len(targets)} files)")


# ---------------------------------------------------------------------------
# Suite 2: All 6 Pure-ZC Zero-Malloc Stdlib Modules (E2E -O3 + UBSan)
# ---------------------------------------------------------------------------


def _build_stdlib_e2e_program(fs_probe_path: str) -> str:
    escaped_path = fs_probe_path.replace("\\", "/")
    return f'''\
import "std/succinct"
import "std/delta_state"
import "std/string"
import "std/fmt"
import "std/json"
import "std/fs"
import "std/io"

fn main() -> i32 {{
    // ---------------------------------------------------------------------
    // 1. std/succinct: BitVec popcount/rank1/select1 + 15-node LOUDS tree
    // ---------------------------------------------------------------------
    cold if popcount64(0u64) != 0u64 => return 1i32
    cold if popcount64(0xFFFF_FFFF_FFFF_FFFFu64) != 64u64 => return 2i32
    cold if popcount64(0x0123_4567_89AB_CDEFu64) != 32u64 => return 3i32

    bv := bitvec_new()
    for i in 0..130 {{
        _ := bitvec_push(&bv, (i % 3) == 0)
    }}
    bitvec_build_index(&bv)
    // 0, 3, 6, ..., 129 -> 44 ones in [0, 130)
    cold if rank1(&bv, 130) != 44 => return 4i32
    cold if rank1(&bv, 1) != 1 || rank1(&bv, 3) != 1 || rank1(&bv, 4) != 2 => return 5i32
    cold if select1(&bv, 1) != 0 || select1(&bv, 2) != 3 || select1(&bv, 44) != 129 => return 6i32
    cold if select1(&bv, 45) != SUCCINCT_NONE => return 7i32

    // Complete 15-node binary tree in BFS order (nodes 0..6 have degree 2, nodes 7..14 are leaves)
    degs: u32[15] := [
        2u32, 2u32, 2u32, 2u32, 2u32, 2u32, 2u32,
        0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32,
    ]
    tree := louds_new()
    cold if !louds_build(&tree, degs[0..15]) => return 8i32
    cold if louds_parent(&tree, 0) != SUCCINCT_NONE => return 9i32
    for u in 0..7 {{
        fc := louds_first_child(&tree, u)
        cold if fc != 2 * u + 1 => return 10i32
        cold if louds_degree(&tree, u) != 2 => return 11i32
        cold if louds_nth_child(&tree, u, 1) != 2 * u + 2 => return 12i32
        cold if louds_parent(&tree, fc) != u => return 13i32
        cold if louds_parent(&tree, fc + 1) != u => return 14i32
    }}
    for leaf in 7..15 {{
        cold if louds_first_child(&tree, leaf) != SUCCINCT_NONE => return 15i32
        cold if louds_degree(&tree, leaf) != 0 => return 16i32
    }}

    // ---------------------------------------------------------------------
    // 2. std/delta_state: Exact Abelian Z-Set insert(+w) + retract(-w) == 0
    // ---------------------------------------------------------------------
    dt := delta_new()
    _ := delta_insert(&dt, 100u64, 1, 7)
    _ := delta_retract(&dt, 100u64, 1, 7)
    _ := delta_insert(&dt, 200u64, 2, 10)
    _ := delta_retract(&dt, 200u64, 2, 4)
    _ := delta_insert(&dt, 50u64, 9, 2)
    _ := delta_insert(&dt, 300u64, 3, -5)
    nnz := delta_consolidate(&dt)
    cold if nnz != 3 => return 20i32
    cold if delta_get_weight(&dt, 100u64, 1) != 0 => return 21i32
    cold if delta_get_weight(&dt, 200u64, 2) != 6 => return 22i32
    cold if delta_get_weight(&dt, 50u64, 9) != 2 => return 23i32
    cold if delta_get_weight(&dt, 300u64, 3) != -5 => return 24i32

    // Abelian inverse check: dt + (-dt) == 0
    neg_dt := delta_new()
    delta_negate(&dt, &neg_dt)
    zero_dt := delta_new()
    cold if !delta_add(&dt, &neg_dt, &zero_dt) => return 25i32
    cold if zero_dt.len != 0 => return 26i32
    empty_dt := delta_new()
    cold if !delta_equal(&zero_dt, &empty_dt) => return 27i32

    // DBSP distinct: keeps positive entries with weight +1, drops negative
    dist := delta_new()
    d_cnt := delta_distinct(&dt, &dist)
    cold if d_cnt != 2 => return 28i32
    cold if delta_get_weight(&dist, 200u64, 2) != 1 => return 29i32
    cold if delta_get_weight(&dist, 50u64, 9) != 1 => return 30i32
    cold if delta_get_weight(&dist, 300u64, 3) != 0 => return 31i32

    // ---------------------------------------------------------------------
    // 3. std/string: byte-slice utilities + exact FNV-1a + safe i64 parse
    // ---------------------------------------------------------------------
    cold if !str_eq(b"hello", b"hello") || str_eq(b"hello", b"world") => return 40i32
    cold if !str_starts_with(b"zclang_v3", b"zclang") || str_starts_with(b"zc", b"zclang") => return 41i32
    cold if !str_ends_with(b"compiler.zc", b".zc") => return 42i32
    cold if str_find_byte(b"alpha:beta", ':') != 5 || str_find_byte(b"alpha", ':') != -1 => return 43i32

    padded := b" \\t -987654321 \\r\\n"
    sp := str_trim_spaces(padded)
    cold if !str_eq(padded[sp.start..sp.start + sp.len], b"-987654321") => return 44i32
    // Exact FNV-1a 64-bit reference vectors: "" and "foobar" (0x85944171f73967e8)
    cold if str_hash_fnv1a(b"") != 0xCBF2_9CE4_8422_2325u64 => return 45i32
    cold if str_hash_fnv1a(b"foobar") != 0x8594_4171_F739_67E8u64 => return 46i32

    p1 := switch str_parse_i64(padded) {{
        Ok(v) => v
        Err(_) => return 47i32
    }}
    cold if p1 != -987654321 => return 48i32
    p_min := switch str_parse_i64(b"-9223372036854775808") {{
        Ok(v) => v
        Err(_) => return 49i32
    }}
    cold if p_min >= 0 => return 50i32
    bad_ok := switch str_parse_i64(b"12x34") {{
        Ok(_) => true
        Err(_) => false
    }}
    cold if bad_ok => return 51i32
    ovf_ok := switch str_parse_i64(b"99999999999999999999") {{
        Ok(_) => true
        Err(_) => false
    }}
    cold if ovf_ok => return 52i32

    // ---------------------------------------------------------------------
    // 4. std/fmt: zero-malloc fixed-buffer formatter
    // ---------------------------------------------------------------------
    fb := fmt_new()
    _ := fmt_push_bytes(&fb, b"val=")
    _ := fmt_push_i64(&fb, -42)
    _ := fmt_push_byte(&fb, ',')
    _ := fmt_push_u64(&fb, 9001u64)
    _ := fmt_push_bytes(&fb, b",0x")
    _ := fmt_push_hex(&fb, 0x0A5Fu64, 6)
    _ := fmt_push_byte(&fb, ',')
    _ := fmt_push_bool(&fb, true)
    cold if fmt_is_overflow(&fb) => return 60i32
    cold if !str_eq(fb.data[0..fb.len], b"val=-42,9001,0x000a5f,true") => return 61i32

    // ---------------------------------------------------------------------
    // 5. std/json: zero-DOM FlatTape tokenizer + O(1) open<->close jumps
    // ---------------------------------------------------------------------
    js := b"{{\\"meta\\":{{\\"ver\\":3,\\"tags\\":[\\"zc\\",\\"pure\\"]}},\\"ok\\":true,\\"score\\":-128,\\"nil\\":null}}"
    tape := json_tape_new()
    jcnt := switch json_parse_tape(js, &tape) {{
        Ok(c) => c
        Err(_) => return 70i32
    }}
    cold if jcnt != json_count_tokens(&tape) || jcnt != 18 => return 71i32
    // Verify O(1) open <-> close jump symmetry on root object and nested "meta" object
    cold if tape.tokens[0].kind != JsonKind.ObjStart => return 72i32
    cold if i64(tape.tokens[0].jump) != jcnt - 1 => return 73i32
    cold if tape.tokens[jcnt - 1].jump != 0i32 => return 74i32
    meta_v := json_object_find_key(js, &tape, 0, b"meta")
    cold if meta_v < 0 || tape.tokens[meta_v].kind != JsonKind.ObjStart => return 75i32
    after_meta := json_skip_value(&tape, meta_v)
    cold if after_meta != i64(tape.tokens[meta_v].jump) + 1 => return 76i32
    score_v := json_object_find_key(js, &tape, 0, b"score")
    cold if score_v < 0 || tape.tokens[score_v].kind != JsonKind.Num => return 77i32
    st_s := i64(tape.tokens[score_v].start)
    st_l := i64(tape.tokens[score_v].len)
    cold if !str_eq(js[st_s..st_s + st_l], b"-128") => return 78i32

    // Negative controls: malformed JSON must be rejected
    bad_tape := json_tape_new()
    bad_j1 := switch json_parse_tape(b"{{\\"a\\": [1, 2}}", &bad_tape) {{
        Ok(_) => true
        Err(_) => false
    }}
    cold if bad_j1 => return 79i32
    bad_j2 := switch json_parse_tape(b"123 456", &bad_tape) {{
        Ok(_) => true
        Err(_) => false
    }}
    cold if bad_j2 => return 80i32

    // ---------------------------------------------------------------------
    // 6. std/fs: zero-malloc safe file I/O
    // ---------------------------------------------------------------------
    fpath := b"{escaped_path}"
    wlen := switch fs_write_file(fpath, fb.data[0..fb.len]) {{
        Ok(n) => n
        Err(_) => return 90i32
    }}
    cold if wlen != fb.len => return 91i32
    cold if !fs_file_exists(fpath) => return 92i32
    cold if fs_file_exists(b"{escaped_path}.does_not_exist") => return 93i32
    fsz := switch fs_file_size(fpath) {{
        Ok(sz) => i64(sz)
        Err(_) => return 94i32
    }}
    cold if fsz != fb.len => return 95i32
    rbuf: u8[128] := uninit
    rlen := switch fs_read_file_into(fpath, rbuf[0..128]) {{
        Ok(n) => n
        Err(_) => return 96i32
    }}
    cold if rlen != fb.len || !str_eq(rbuf[0..rlen], fb.data[0..fb.len]) => return 97i32
    // Small buffer bounds guard
    tiny: u8[4] := uninit
    tiny_ok := switch fs_read_file_into(fpath, tiny[0..4]) {{
        Ok(_) => true
        Err(_) => false
    }}
    cold if tiny_ok => return 98i32

    print_i64("stdlib_louds_nodes", tree.node_count)
    print_i64("stdlib_delta_nnz", nnz)
    print_i64("stdlib_json_tokens", jcnt)
    print_i64("stdlib_fs_bytes", rlen)
    0i32
}}
'''


def test_2_six_stdlib_modules_e2e(cc: str, has_ubsan: bool) -> None:
    with tempfile.TemporaryDirectory(prefix="zc_wave3_stdlib_") as td:
        tmp = Path(td)
        probe_file = tmp / "fs_probe.txt"
        src = _build_stdlib_e2e_program(str(probe_file))
        src_path = tmp / "stdlib_e2e.zc"
        src_path.write_text(src, encoding="utf-8")

        exe_o3 = _exe_path(tmp / "stdlib_e2e_o3")
        rc, c_code, _, _ = compile_source(
            src,
            filename=str(src_path),
            out_bin=str(exe_o3),
            opt="O3",
            strict_syntax=True,
            sanitize="none",
        )
        assert rc == 0 and c_code is not None, "Stage-0 compile of 6-module stdlib E2E failed"
        _assert_zero_malloc(c_code, "stdlib_e2e")

        p_o3 = subprocess.run([str(exe_o3)], capture_output=True, text=True, timeout=30)
        assert p_o3.returncode == 0, f"stdlib E2E -O3 failed (rc={p_o3.returncode}): {p_o3.stderr}"
        expected_out = (
            "stdlib_louds_nodes: 15\n"
            "stdlib_delta_nnz: 3\n"
            "stdlib_json_tokens: 18\n"
            "stdlib_fs_bytes: 26\n"
        )
        assert p_o3.stdout == expected_out, f"Unexpected stdout:\n{p_o3.stdout!r}"

        if sys.platform != "win32" and has_ubsan:
            exe_ub = tmp / "stdlib_e2e_ub"
            rc_ub, _, _, _ = compile_source(
                src,
                filename=str(src_path),
                out_bin=str(exe_ub),
                opt="O1",
                strict_syntax=True,
                sanitize="ubsan",
            )
            assert rc_ub == 0, "UBSan compile of 6-module stdlib E2E failed"
            p_ub = subprocess.run([str(exe_ub)], capture_output=True, text=True, timeout=30)
            assert p_ub.returncode == 0 and p_ub.stdout == expected_out, (
                f"UBSan stdlib E2E failed: rc={p_ub.returncode} stderr={p_ub.stderr}"
            )

    print("  PASS  Suite 2: All 6 pure-ZC stdlib modules verified E2E (0 malloc, -O3 -Werror + UBSan)")


# ---------------------------------------------------------------------------
# Suite 3: True 3-Stage Self-Hosting Bootstrap (`sha256(zc2.c) == sha256(zc3.c)`)
# ---------------------------------------------------------------------------


def test_3_true_three_stage_selfhost(cc: str, has_ubsan: bool) -> tuple[str, int]:
    src_zc1 = ZC1_SRC_PATH.read_text(encoding="utf-8")
    clang_bin = shutil.which("clang")
    if clang_bin and ".elan" in clang_bin:
        clang_bin = "/usr/bin/clang" if Path("/usr/bin/clang").exists() else None

    with tempfile.TemporaryDirectory(prefix="zc_wave3_3stage_") as td:
        tmp = Path(td)

        # Stage 0 -> Stage 1 (`zc1`)
        zc1_exe = _exe_path(tmp / "zc1")
        rc0, c0, _, _ = compile_source(
            src_zc1,
            filename=str(ZC1_SRC_PATH),
            out_bin=str(zc1_exe),
            opt="O3",
            strict_syntax=True,
            sanitize="none",
        )
        assert rc0 == 0 and c0 is not None, "Stage-0 compile of compiler_zc/zc1.zc failed"
        _assert_zero_malloc(c0, "zc1_stage0")

        # Stage 1 (`zc1`) compiles `compiler_zc/zc1.zc` -> `zc2.c` -> native `zc2`
        zc2_c = tmp / "zc2.c"
        p1 = subprocess.run([str(zc1_exe), str(ZC1_SRC_PATH), str(zc2_c)], capture_output=True, text=True, timeout=60)
        assert p1.returncode == 0, f"Stage-1 zc1 self-compile failed:\nSTDOUT:{p1.stdout}\nSTDERR:{p1.stderr}"
        zc2_bytes = zc2_c.read_bytes()
        _assert_zero_malloc(zc2_bytes.decode("utf-8"), "zc2.c")
        zc2_exe = _compile_c11_strict(cc, zc2_c, tmp / "zc2", "zc2_o3")

        # Also check Clang `-std=c11 -O3 -Wall -Wextra -Werror` on `zc2.c` if clang is available
        if clang_bin and sys.platform != "win32":
            p_cl = subprocess.run(
                [clang_bin, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-UNDEBUG", "-c", str(zc2_c), "-o", str(tmp / "zc2_clang.o")],
                capture_output=True,
                text=True,
                timeout=90,
            )
            assert p_cl.returncode == 0, f"Clang strict check on zc2.c failed:\n{p_cl.stderr[:4000]}"

        # Stage 2 (`zc2`) compiles `compiler_zc/zc1.zc` -> `zc3.c` -> native `zc3`
        zc3_c = tmp / "zc3.c"
        p2 = subprocess.run([str(zc2_exe), str(ZC1_SRC_PATH), str(zc3_c)], capture_output=True, text=True, timeout=60)
        assert p2.returncode == 0, f"Stage-2 zc2 self-compile failed:\nSTDOUT:{p2.stdout}\nSTDERR:{p2.stderr}"
        zc3_bytes = zc3_c.read_bytes()

        sha_zc2 = hashlib.sha256(zc2_bytes).hexdigest()
        sha_zc3 = hashlib.sha256(zc3_bytes).hexdigest()
        assert sha_zc2 == sha_zc3, (
            f"3-STAGE FIXED POINT MISMATCH!\n  sha256(zc2.c) = {sha_zc2}\n  sha256(zc3.c) = {sha_zc3}"
        )

        # Also verify UBSan-instrumented `zc2_ub` produces the EXACT same `zc3.c` SHA-256!
        if sys.platform != "win32" and has_ubsan:
            zc2_ub = _compile_c11_strict(cc, zc2_c, tmp / "zc2_ub", "zc2_ubsan", ubsan=True)
            zc3_ub_c = tmp / "zc3_ub.c"
            p2_ub = subprocess.run([str(zc2_ub), str(ZC1_SRC_PATH), str(zc3_ub_c)], capture_output=True, text=True, timeout=60)
            assert p2_ub.returncode == 0, f"UBSan zc2 self-compile failed:\n{p2_ub.stderr}"
            assert hashlib.sha256(zc3_ub_c.read_bytes()).hexdigest() == sha_zc2

        zc3_exe = _compile_c11_strict(cc, zc3_c, tmp / "zc3", "zc3_o3")

        # Stage 3 (`zc3`) compiles a real `.zc` program importing ALL 6 new stdlib modules
        # and verifies bit-identical output against Stage-0 `zclang`!
        probe_z3 = tmp / "zc3_fs_probe.txt"
        probe_s0 = tmp / "s0_fs_probe.txt"
        prog_z3_src = _build_stdlib_e2e_program(str(probe_z3))
        prog_s0_src = _build_stdlib_e2e_program(str(probe_s0))
        prog_z3_zc = tmp / "prog_z3.zc"
        prog_z3_zc.write_text(prog_z3_src, encoding="utf-8")
        prog_z3_c = tmp / "prog_z3.c"

        p3 = subprocess.run(
            [str(zc3_exe), str(prog_z3_zc), str(prog_z3_c), "--stdlib-dir", str(REPO_ROOT / "stdlib")],
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert p3.returncode == 0, f"zc3 failed on 6-stdlib program:\nSTDOUT:{p3.stdout}\nSTDERR:{p3.stderr}"
        _assert_zero_malloc(prog_z3_c.read_text(encoding="utf-8"), "zc3_prog.c")
        prog_z3_exe = _compile_c11_strict(cc, prog_z3_c, tmp / "prog_z3_exe", "zc3_prog_o3")
        r_z3 = subprocess.run([str(prog_z3_exe)], capture_output=True, text=True, timeout=30)
        assert r_z3.returncode == 0, f"zc3-compiled program failed (rc={r_z3.returncode}): {r_z3.stderr}"

        # Compile identical program with Stage-0 and assert exact stdout parity
        prog_s0_exe = _exe_path(tmp / "prog_s0_exe")
        rc_s0, _, _, _ = compile_source(
            prog_s0_src,
            filename=str(tmp / "prog_s0.zc"),
            out_bin=str(prog_s0_exe),
            opt="O3",
            strict_syntax=True,
            sanitize="none",
        )
        assert rc_s0 == 0
        r_s0 = subprocess.run([str(prog_s0_exe)], capture_output=True, text=True, timeout=30)
        assert r_s0.returncode == 0 and r_z3.stdout == r_s0.stdout, (
            f"zc3 vs Stage-0 output mismatch!\n  zc3   : {r_z3.stdout!r}\n  stage0: {r_s0.stdout!r}"
        )

    print(
        f"  PASS  Suite 3: True 3-Stage Self-Hosting Fixed Point "
        f"(sha256(zc2.c) == sha256(zc3.c) == {sha_zc2[:16]}..., {len(zc2_bytes)} B, zc3==Stage-0 on all 6 stdlib modules)"
    )
    return sha_zc2, len(zc2_bytes)


# ---------------------------------------------------------------------------
# Suite 4: 100% Pure-ZC Neural-.kkrieger (< 64 KiB RAM, real .ppm + .wav)
# ---------------------------------------------------------------------------


def test_4_pure_zc_neural_kkrieger(has_ubsan: bool) -> tuple[int, int, int, int]:
    src = KKRIEGER_PURE_PATH.read_text(encoding="utf-8")
    assert "#[ram_budget(65536)]" in src, "Missing #[ram_budget(65536)] in 12_neural_kkrieger_pure.zc"

    with tempfile.TemporaryDirectory(prefix="zc_wave3_kkrieger_") as td:
        tmp = Path(td)
        exe_o3 = _exe_path(tmp / "kkrieger_o3")
        rc, c_code, analysis, _ = compile_source(
            src,
            filename=str(KKRIEGER_PURE_PATH),
            out_bin=str(exe_o3),
            opt="O3",
            strict_syntax=True,
            dump_analysis=True,
            sanitize="none",
        )
        assert rc == 0 and c_code is not None and analysis is not None
        _assert_zero_malloc(c_code, "12_neural_kkrieger_pure")

        rb = analysis.get("ram_budget")
        assert rb is not None and rb["status"] == "ok", f"#[ram_budget(65536)] failed: {rb}"
        ram_bytes = int(rb["total_bytes"])
        assert ram_bytes <= 65536, f"RAM footprint {ram_bytes} B > 65536 B!"

        ppm_path = tmp / "zc_kkrieger_pure.ppm"
        wav_path = tmp / "zc_kkrieger_pure.wav"
        p_run = subprocess.run([str(exe_o3), str(ppm_path), str(wav_path)], capture_output=True, text=True, timeout=60)
        assert p_run.returncode == 0, f"Neural-.kkrieger failed (rc={p_run.returncode}): {p_run.stderr}"

        # Validate P6 64x64 RGB PPM
        assert ppm_path.is_file(), "PPM output file was not created"
        ppm_bytes = ppm_path.read_bytes()
        assert ppm_bytes.startswith(b"P6\n64 64\n255\n"), f"Invalid PPM header: {ppm_bytes[:20]!r}"
        pixels = ppm_bytes[13:]
        assert len(pixels) == 64 * 64 * 3, f"Expected 12288 RGB bytes, got {len(pixels)}"
        uniq_rgb = len(set(zip(pixels[0::3], pixels[1::3], pixels[2::3])))
        assert uniq_rgb >= 64, f"PPM pixels appear constant/degenerate (unique RGB={uniq_rgb})"

        # Validate RIFF 22050 Hz 16-bit mono 0.5s WAV
        assert wav_path.is_file(), "WAV output file was not created"
        wav_raw = wav_path.read_bytes()
        assert wav_raw[:4] == b"RIFF" and wav_raw[8:12] == b"WAVE", "Invalid RIFF/WAVE header"
        with wave.open(str(wav_path), "rb") as wf:
            assert wf.getnchannels() == 1
            assert wf.getsampwidth() == 2
            assert wf.getframerate() == 22050
            assert wf.getnframes() == 11025
            frames = wf.readframes(11025)
        samples = struct.unpack("<11025h", frames)
        peak_amp = max(abs(s) for s in samples)
        uniq_samples = len(set(samples))
        assert peak_amp >= 2000, f"WAV audio is silent/too quiet (peak={peak_amp})"
        assert uniq_samples >= 200, f"WAV audio waveform appears constant (unique={uniq_samples})"

        # UBSan bit-exact verification (skip on win32)
        if sys.platform != "win32" and has_ubsan:
            exe_ub = tmp / "kkrieger_ub"
            rc_ub, _, _, _ = compile_source(
                src,
                filename=str(KKRIEGER_PURE_PATH),
                out_bin=str(exe_ub),
                opt="O1",
                strict_syntax=True,
                sanitize="ubsan",
            )
            assert rc_ub == 0, "UBSan compile of 12_neural_kkrieger_pure.zc failed"
            ppm_ub = tmp / "ub.ppm"
            wav_ub = tmp / "ub.wav"
            p_ub = subprocess.run([str(exe_ub), str(ppm_ub), str(wav_ub)], capture_output=True, text=True, timeout=60)
            assert p_ub.returncode == 0 and p_ub.stdout == p_run.stdout, f"UBSan mismatch: {p_ub.stderr}"
            assert ppm_ub.read_bytes() == ppm_bytes, "UBSan PPM mismatch"
            assert wav_ub.read_bytes() == wav_raw, "UBSan WAV mismatch"

    print(
        f"  PASS  Suite 4: Pure-ZC Neural-.kkrieger "
        f"(RAM={ram_bytes} B <= 65536 B, 0 malloc, PPM=64x64 {uniq_rgb} colors, "
        f"WAV=22050Hz 0.5s peak={peak_amp} {uniq_samples} unique samples, UBSan bit-exact)"
    )
    return ram_bytes, uniq_rgb, peak_amp, uniq_samples


def main() -> int:
    print("Running Wave 3 Flagship C (Pure-ZC Stdlib + 3-Stage Self-Host + Neural-.kkrieger)...")
    cc = detect_c_compiler("auto")
    has_ubsan = (sys.platform != "win32") and probe_ubasan_supported(cc)

    test_1_fmt_and_strict_syntax()
    test_2_six_stdlib_modules_e2e(cc, has_ubsan)
    sha_fp, zc2_bytes = test_3_true_three_stage_selfhost(cc, has_ubsan)
    ram_b, uniq_rgb, peak_amp, uniq_s = test_4_pure_zc_neural_kkrieger(has_ubsan)

    print("\n=== WAVE 3 FLAGSHIP C SUMMARY ===")
    print(f"  Pure-ZC stdlib modules  : 6/6 verified (succinct, delta_state, string, fmt, json, fs)")
    print(f"  3-Stage Fixed Point     : sha256(zc2.c) == sha256(zc3.c) == {sha_fp}")
    print(f"  Self-hosted C11 size    : {zc2_bytes} bytes (0 malloc, -std=c11 -O3 -Wall -Wextra -Werror)")
    print(f"  Neural-.kkrieger RAM    : {ram_b} B / 65536 B (#[ram_budget(65536)] verified, 0 malloc)")
    print(f"  Neural-.kkrieger media  : 64x64 P6 PPM ({uniq_rgb} RGB colors) + 22050Hz WAV (peak={peak_amp}, {uniq_s} unique)")
    print("=================================\n")
    print("ALL WAVE 3 FLAGSHIP C VERIFICATION SUITES PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
