"""Tier 1 (Feature Coverage — Happy Paths):
- Area A4: CLI Toolchain, Diagnostics, Formatter & BuildSys
- Area A5: Everyday Zero-Malloc Standard Library
- Area A6: Peak-RAM Footprint, Static `.bss` & Runtime Efficiency
- Area A7: Documentation Truth, Syntax Reference & CI Parity
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import sys

from . import CI_VERIFY_SCRIPT, REPO_ROOT
from .harness import (
    E2EFailure,
    E2ESession,
    TestCase,
    assert_no_python_traceback,
    assert_run_ok,
    extract_zc_code_blocks,
    lsp_session_exchange,
    measure_elf_bss_bytes,
    parse_diag_json,
    run_cmd,
    zc_check,
    zc_cli,
    zc_compile_and_run,
)


# ---------------------------------------------------------------------------
# Area A4 — CLI Toolchain, Diagnostics, Formatter & BuildSys (7 tests)
# ---------------------------------------------------------------------------


def _t1_a4_01_emit_lib_without_main(session: E2ESession) -> None:
    lib_src = """\
pub fn add_pair(a: i64, b: i64) -> i64 {
    a + b
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        (td_path / "lib.zc").write_text(lib_src, encoding="utf-8")
        out_o = td_path / "lib.o"
        out_a = td_path / "libadd.a"
        r1 = zc_cli(session, ["lib.zc", "--emit-lib", "--strict-syntax", "-o", str(out_o)], cwd=td_path)
        assert_no_python_traceback(r1, context="F14 --emit-lib .o")
        if r1.rc != 0 or not out_o.exists():
            raise E2EFailure(f"F14 --emit-lib .o failed (rc={r1.rc}):\n{r1.stderr[:800]}")
        r2 = zc_cli(session, ["lib.zc", "--emit-lib", "--strict-syntax", "-o", str(out_a)], cwd=td_path)
        assert_no_python_traceback(r2, context="F14 --emit-lib .a")
        if r2.rc != 0 or not out_a.exists():
            raise E2EFailure(f"F14 --emit-lib .a failed (rc={r2.rc}):\n{r2.stderr[:800]}")


def _t1_a4_02_zc_check_single_file_and_project(session: E2ESession) -> None:
    single_src = """\
fn double_it(x: i64) -> i64 {
    x * 2
}

fn main() -> i32 {
    cold if double_it(21) != 42 => return 1i32
    0i32
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        (td_path / "app.zc").write_text(single_src, encoding="utf-8")
        r_single = zc_cli(session, ["check", "app.zc", "--strict-syntax"], cwd=td_path)
        assert_no_python_traceback(r_single, context="F21 zc check app.zc")
        if r_single.rc != 0:
            raise E2EFailure(
                f"F21 `zc check app.zc` failed (rc={r_single.rc}):\n{r_single.stderr[:800]}"
            )
        if (td_path / "a.out").exists() or (td_path / "app").exists():
            raise E2EFailure("F21 `zc check app.zc` must not emit a compiled executable")

        # Project mode `zc check`
        proj_dir = td_path / "proj"
        r_init = zc_cli(session, ["init", str(proj_dir), "--name", "chkdemo"], cwd=td_path)
        if r_init.rc != 0:
            raise E2EFailure(f"F21 `zc init` failed (rc={r_init.rc}):\n{r_init.stderr[:600]}")
        r_proj = zc_cli(session, ["check"], cwd=proj_dir)
        assert_no_python_traceback(r_proj, context="F21 zc check (project)")
        if r_proj.rc != 0:
            raise E2EFailure(
                f"F21 project `zc check` failed (rc={r_proj.rc}):\n{r_proj.stderr[:800]}"
            )


def _t1_a4_03_zc_build_parity_flags_and_strict_test(session: E2ESession) -> None:
    with session.tempdir() as td:
        proj = Path(td) / "demo_proj"
        r_init = zc_cli(session, ["init", str(proj), "--name", "demo_proj"], cwd=td)
        if r_init.rc != 0:
            raise E2EFailure(f"`zc init` failed (rc={r_init.rc}):\n{r_init.stderr[:600]}")

        manifest = """\
[package]
name = "demo_proj"
version = "0.1.0"
kind = "bin"
entry = "src/main.zc"

[build]
opt = "O2"
strict_syntax = true
include_dirs = ["src"]
"""
        main_zc = """\
fn add(a: i64, b: i64) -> i64 {
    a + b
}

fn test_add_strict() -> i32 {
    cold if add(19, 23) != 42 => return 1i32
    0i32
}

fn main() -> i32 {
    cold if add(1, 2) != 3 => return 1i32
    0i32
}
"""
        (proj / "zc.toml").write_text(manifest, encoding="utf-8")
        (proj / "src" / "main.zc").write_text(main_zc, encoding="utf-8")
        # Remove scaffolded test if present so our strict test drives the harness directly
        tests_dir = proj / "tests"
        if tests_dir.exists():
            shutil.rmtree(tests_dir)

        r_build = zc_cli(
            session,
            [
                "build",
                "--diag=json",
                "--contracts=check",
                "--ram-budget",
                "65536",
                "--tiny",
                "--no-fusion",
            ],
            cwd=proj,
        )
        assert_no_python_traceback(r_build, context="F21 zc build parity flags")
        if r_build.rc != 0:
            raise E2EFailure(
                f"F21 `zc build` with parity flags failed (rc={r_build.rc}):\n{r_build.stderr[:1000]}"
            )

        r_test = zc_cli(session, ["test"], cwd=proj)
        assert_no_python_traceback(r_test, context="F21 zc test strict_syntax=true")
        if r_test.rc != 0:
            raise E2EFailure(
                f"F21 `zc test` with `strict_syntax = true` failed (rc={r_test.rc}):\n"
                f"STDOUT:\n{r_test.stdout[:800]}\nSTDERR:\n{r_test.stderr[:800]}"
            )


def _t1_a4_04_zc_explain_new_codes_and_canonical_type_pretty(session: E2ESession) -> None:
    with session.tempdir() as td:
        for code in ("E2016", "E2050", "E2051", "E2008", "E5205"):
            res = zc_cli(session, ["explain", code], cwd=td)
            assert_no_python_traceback(res, context=f"F22 zc explain {code}")
            if res.rc != 0:
                raise E2EFailure(
                    f"F22 `zc explain {code}` failed (rc={res.rc}):\n{res.stderr[:600]}"
                )
            if code == "E5205":
                low = res.stdout.lower()
                if "ldl" not in low and "sos" not in low:
                    raise E2EFailure(
                        f"F22 `zc explain E5205` must note LDL^T / SOS quadratic proving:\n{res.stdout[:600]}"
                    )

    # Trigger type mismatches using canonical types and confirm `Type.pretty()` avoids legacy spelling
    bad_src = """\
fn need_slice(s: const u8[]) -> i64 { s.len }
fn need_opt(x: ?i64) -> i64 { x ?? 0 }
fn need_res(r: i64 ! i32) -> i64 { 0 }

fn main() -> i32 {
    _ := need_slice(123)
    _ := need_opt(b"abc")
    _ := need_res(456)
    0i32
}
"""
    res, parsed = zc_check(session, bad_src, strict=True, diag="json")
    assert_no_python_traceback(res, context="F22 canonical Type.pretty()")
    if res.rc == 0 or not parsed or not parsed.get("diagnostics"):
        raise E2EFailure(f"F22 expected type mismatch diagnostics, got rc={res.rc}")
    all_msgs = "\n".join(str(d.get("message", "")) for d in parsed["diagnostics"])
    for legacy_tok in ("Slice<", "MutSlice<", "Option<", "Result<", "mut "):
        if legacy_tok in all_msgs:
            raise E2EFailure(
                f"F22 diagnostic message leaked legacy type token `{legacy_tok}`:\n{all_msgs}"
            )
    for expected_tok in ("const u8[]", "?i64", "i64 ! i32"):
        if expected_tok not in all_msgs:
            raise E2EFailure(
                f"F22 diagnostic message missing canonical `{expected_tok}`:\n{all_msgs}"
            )


def _t1_a4_05_zc_fmt_ternary_contracts_and_m2_syntax(session: E2ESession) -> None:
    unformatted = """\
import "std/time" as tm

fn pick_ok(c: bool, a: i64 ! i32, b: i64 ! i32) -> i64 ! i32
    requires(true)
{
    defer {
        _ := tm.now_ns()
    }
    x := c ? a? : b?
    arr := [1, 2, 3]
    total := 0
    for item in arr {
        total += switch item {
            1 | 2 => item
            n if n > 2 => n * 2
            _ => 0
        }
    }
    Ok(x + total)
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        f = td_path / "sample.zc"
        f.write_text(unformatted, encoding="utf-8")
        r1 = zc_cli(session, ["fmt", "--stdout", str(f)], cwd=td_path)
        assert_no_python_traceback(r1, context="F26 zc fmt --stdout")
        if r1.rc != 0:
            raise E2EFailure(f"F26 `zc fmt --stdout` failed (rc={r1.rc}):\n{r1.stderr[:800]}")
        formatted1 = r1.stdout
        if "c ? a? : b?" not in formatted1:
            raise E2EFailure(
                f"F26 formatter corrupted ternary-with-try `c ? a? : b?`:\n{formatted1}"
            )
        # Check idempotence & `zc fmt --check`
        f.write_text(formatted1, encoding="utf-8")
        r2 = zc_cli(session, ["fmt", "--stdout", str(f)], cwd=td_path)
        if r2.rc != 0 or r2.stdout != formatted1:
            raise E2EFailure("F26 `zc fmt` is not idempotent on M2 syntax + ternary + contracts")
        r_chk = zc_cli(session, ["fmt", "--check", str(f)], cwd=td_path)
        if r_chk.rc != 0:
            raise E2EFailure(f"F26 `zc fmt --check` failed after formatting (rc={r_chk.rc})")


def _t1_a4_06_zc_lsp_new_methods_and_zc_toml(session: E2ESession) -> None:
    with session.tempdir() as td:
        proj = Path(td)
        (proj / "zc.toml").write_text(
            '[package]\nname = "lsp_e2e"\nversion = "0.1.0"\nkind = "bin"\nentry = "src/main.zc"\n\n'
            '[build]\ninclude_dirs = ["src"]\n',
            encoding="utf-8",
        )
        (proj / "src").mkdir()
        (proj / "src" / "helper.zc").write_text(
            "pub fn add_two(a: i64, b: i64) -> i64 {\n    a + b\n}\n",
            encoding="utf-8",
        )
        main_src = (
            'import "helper.zc"\n\n'
            "fn compute(val: i64) -> i64 {\n"
            "    add_two(val, 10)\n"
            "}\n\n"
            "fn main() -> i32 {\n"
            "    x := compute(32)\n"
            "    cold if x != 42 => return 1i32\n"
            "    0i32\n"
            "}\n"
        )
        main_path = proj / "src" / "main.zc"
        main_path.write_text(main_src, encoding="utf-8")
        uri = main_path.as_uri()
        root_uri = proj.as_uri()

        msgs = [
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {"processId": None, "rootUri": root_uri, "capabilities": {}},
            },
            {"jsonrpc": "2.0", "method": "initialized", "params": {}},
            {
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": uri,
                        "languageId": "zc",
                        "version": 1,
                        "text": main_src,
                    }
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "textDocument/documentSymbol",
                "params": {"textDocument": {"uri": uri}},
            },
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "textDocument/references",
                "params": {
                    "textDocument": {"uri": uri},
                    "position": {"line": 2, "character": 4},
                    "context": {"includeDeclaration": True},
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "textDocument/rename",
                "params": {
                    "textDocument": {"uri": uri},
                    "position": {"line": 2, "character": 4},
                    "newName": "calc_val",
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 5,
                "method": "textDocument/signatureHelp",
                "params": {
                    "textDocument": {"uri": uri},
                    "position": {"line": 3, "character": 13},
                },
            },
            {"jsonrpc": "2.0", "id": 6, "method": "shutdown", "params": None},
            {"jsonrpc": "2.0", "method": "exit", "params": None},
        ]
        rc, responses, stderr_s = lsp_session_exchange(session, msgs, cwd=proj)
        by_id = {m.get("id"): m for m in responses if "id" in m}
        for req_id, mname in (
            (1, "initialize"),
            (2, "textDocument/documentSymbol"),
            (3, "textDocument/references"),
            (4, "textDocument/rename"),
            (5, "textDocument/signatureHelp"),
        ):
            if req_id not in by_id:
                raise E2EFailure(
                    f"F26 LSP missing response for `{mname}` (id={req_id}, rc={rc}):\nSTDERR: {stderr_s[:600]}"
                )
            resp = by_id[req_id]
            if "error" in resp:
                raise E2EFailure(f"F26 LSP `{mname}` returned JSON-RPC error: {resp['error']}")
            if "result" not in resp:
                raise E2EFailure(f"F26 LSP `{mname}` response missing `result`: {resp}")

        syms = by_id[2]["result"]
        if not isinstance(syms, list) or len(syms) < 2:
            raise E2EFailure(f"F26 LSP documentSymbol expected >=2 symbols (`compute`, `main`), got: {syms}")


def _t1_a4_07_diag_ai_json_sarif_schemas(session: E2ESession) -> None:
    oob_src = """\
fn main() -> i32 {
    arr := [10, 20, 30, 40]
    x := arr[4]
    i32(x)
}
"""
    # 1. JSON
    r_json, p_json = zc_check(session, oob_src, strict=True, diag="json")
    if r_json.rc != 3 or not p_json:
        raise E2EFailure(f"--diag=json expected rc=3 + valid JSON, got rc={r_json.rc}:\n{r_json.stderr[:600]}")
    if p_json.get("exit_code") != 3 or not p_json.get("diagnostics"):
        raise E2EFailure(f"--diag=json invalid schema: {p_json}")
    d0 = p_json["diagnostics"][0]
    if d0.get("code") != "E2050" or "span" not in d0:
        raise E2EFailure(f"--diag=json missing E2050/span: {d0}")

    # 2. AI (compact single-line JSON)
    r_ai, p_ai = zc_check(session, oob_src, strict=True, diag="ai")
    if r_ai.rc != 3 or not p_ai:
        raise E2EFailure(f"--diag=ai expected rc=3 + valid JSON, got rc={r_ai.rc}")
    if "\n" in r_ai.stderr.strip():
        raise E2EFailure(f"--diag=ai must be single-line compact JSON:\n{r_ai.stderr[:400]}")
    ad0 = p_ai["diagnostics"][0]
    if ad0.get("code") != "E2050" or "loc" not in ad0:
        raise E2EFailure(f"--diag=ai missing E2050/loc: {ad0}")

    # 3. SARIF 2.1.0
    r_sarif, p_sarif = zc_check(session, oob_src, strict=True, diag="sarif")
    if r_sarif.rc != 3 or not p_sarif:
        raise E2EFailure(f"--diag=sarif expected rc=3 + valid JSON, got rc={r_sarif.rc}")
    if p_sarif.get("version") != "2.1.0" or not p_sarif.get("runs"):
        raise E2EFailure(f"--diag=sarif invalid SARIF 2.1.0 header: {list(p_sarif.keys())}")
    results = p_sarif["runs"][0].get("results", [])
    if not any(item.get("ruleId") == "E2050" for item in results):
        raise E2EFailure(f"--diag=sarif missing ruleId E2050: {results}")


# ---------------------------------------------------------------------------
# Area A5 — Everyday Zero-Malloc Standard Library (9 tests)
# ---------------------------------------------------------------------------


def _t1_a5_01_shim_io_stderr_stdin_and_print_i64(session: E2ESession) -> None:
    src = """\
import "std/io"

extern "C" {
    fn zc_std_stderr_write(buf: const *u8, len: i64) -> i64
    fn zc_std_stdin_read(buf: *u8, cap: i64) -> i64
    fn zc_std_stdin_read_line(buf: *u8, cap: i64) -> i64
}

fn main() -> i32 {
    print_i64("ans", 42)
    err_msg := b"err_ok"
    w_err := zc_std_stderr_write(as_bytes_ptr(err_msg), err_msg.len)
    cold if w_err != 6 => return 1i32

    line := [0u8; 64]
    n1 := zc_std_stdin_read_line(as_mut_bytes_ptr(line), 64)
    cold if n1 < 5 => return 2i32
    _ := stdout_writeln(line[0..5])

    rest := [0u8; 64]
    n2 := zc_std_stdin_read(as_mut_bytes_ptr(rest), 64)
    cold if n2 < 5 => return 3i32
    _ := stdout_write(rest[0..5])
    0i32
}
"""
    cr = zc_compile_and_run(
        session,
        src,
        strict=True,
        stdin_bytes=b"hello\nworld\n",
        wrap_malloc=True,
    )
    assert_run_ok(cr, expected_rc=0, context="F23/F24 std/io + stderr/stdin shim under --wrap=malloc")
    assert cr.run_res is not None
    if "ans: 42\n" not in cr.run_res.stdout or "hello\n" not in cr.run_res.stdout or "world" not in cr.run_res.stdout:
        raise E2EFailure(f"Unexpected stdout: {cr.run_res.stdout!r}")
    if cr.run_res.stderr != "err_ok":
        raise E2EFailure(f"Expected stderr 'err_ok', got {cr.run_res.stderr!r}")


def _t1_a5_02_shim_env_args_envvar_cwd_exit(session: E2ESession) -> None:
    src = """\
import "std/env"
import "std/string"

extern "C" {
    fn zc_std_env_get(name: const *u8, name_len: i64, out: *u8, out_cap: i64) -> i64
    fn zc_std_cwd(out: *u8, out_cap: i64) -> i64
    fn zc_std_exit(code: i32)
}

fn main() -> i32 {
    cold if args_count() != 3i32 => return 1i32
    abuf := [0u8; 32]
    alen := switch arg_copy(1i32, abuf[0..32]) {
        Ok(n) => i64(n)
        Err(_) => return 2i32
    }
    cold if !str_eq(abuf[0..alen], b"--k") => return 3i32

    k := b"ZC_E2E_ENV"
    vbuf := [0u8; 64]
    vlen := zc_std_env_get(as_bytes_ptr(k), k.len, as_mut_bytes_ptr(vbuf), 64)
    cold if vlen != 8 => return 4i32
    cold if !str_eq(vbuf[0..vlen], b"hello_zc") => return 5i32

    cbuf := [0u8; 512]
    clen := zc_std_cwd(as_mut_bytes_ptr(cbuf), 512)
    cold if clen <= 0 => return 6i32

    zc_std_exit(42i32)
    99i32
}
"""
    cr = zc_compile_and_run(
        session,
        src,
        strict=True,
        run_args=("--k", "val"),
        env_extra={"ZC_E2E_ENV": "hello_zc"},
        wrap_malloc=True,
    )
    assert_run_ok(cr, expected_rc=42, context="F23/F24 std/env + env_get/cwd/exit under --wrap=malloc")


def _t1_a5_03_shim_fs_lifecycle_and_file_handle(session: E2ESession) -> None:
    src = """\
import "std/fs"
import "std/string"

extern "C" {
    fn zc_std_fs_write_file_bytes(path: const *u8, path_len: i64, data: const *u8, data_len: i64) -> i64
    fn zc_std_fs_append_file_bytes(path: const *u8, path_len: i64, data: const *u8, data_len: i64) -> i64
    fn zc_std_fs_remove(path: const *u8, path_len: i64) -> i32
    fn zc_std_fs_rename(old_p: const *u8, old_len: i64, new_p: const *u8, new_len: i64) -> i32
    fn zc_std_fs_mkdir(path: const *u8, path_len: i64) -> i32
    fn zc_std_fs_exists(path: const *u8, path_len: i64) -> i32
    fn zc_std_file_open(path: const *u8, path_len: i64, mode: i32) -> i64
    fn zc_std_file_read(handle: i64, buf: *u8, cap: i64) -> i64
    fn zc_std_file_write(handle: i64, buf: const *u8, len: i64) -> i64
    fn zc_std_file_close(handle: i64) -> i32
}

fn main() -> i32 {
    dir := b"sub_e2e"
    cold if zc_std_fs_mkdir(as_bytes_ptr(dir), dir.len) != 0i32 => return 1i32

    p1 := b"sub_e2e/a.txt"
    p2 := b"sub_e2e/b.txt"
    empty := [0u8; 1]
    // 0-byte create via std/fs `fs_write_file`
    _ := switch fs_write_file(p1, empty[0..0]) {
        Ok(n) => {
            cold if n != 0 => return 2i32
            n
        }
        Err(_) => return 3i32
    }
    cold if zc_std_fs_exists(as_bytes_ptr(p1), p1.len) != 1i32 => return 4i32

    part1 := b"abc"
    part2 := b"def"
    cold if zc_std_fs_write_file_bytes(as_bytes_ptr(p1), p1.len, as_bytes_ptr(part1), part1.len) != 3 => return 5i32
    cold if zc_std_fs_append_file_bytes(as_bytes_ptr(p1), p1.len, as_bytes_ptr(part2), part2.len) != 3 => return 6i32
    cold if zc_std_fs_rename(as_bytes_ptr(p1), p1.len, as_bytes_ptr(p2), p2.len) != 0i32 => return 7i32
    cold if zc_std_fs_exists(as_bytes_ptr(p1), p1.len) != 0i32 => return 8i32

    // File handle append + read
    fh_a := zc_std_file_open(as_bytes_ptr(p2), p2.len, 2i32)
    cold if fh_a < 0 => return 9i32
    part3 := b"!"
    cold if zc_std_file_write(fh_a, as_bytes_ptr(part3), part3.len) != 1 => return 10i32
    cold if zc_std_file_close(fh_a) != 0i32 => return 11i32

    fh_r := zc_std_file_open(as_bytes_ptr(p2), p2.len, 0i32)
    cold if fh_r < 0 => return 12i32
    rbuf := [0u8; 32]
    rn := zc_std_file_read(fh_r, as_mut_bytes_ptr(rbuf), 32)
    cold if zc_std_file_close(fh_r) != 0i32 => return 13i32
    cold if rn != 7 or !str_eq(rbuf[0..7], b"abcdef!") => return 14i32

    cold if zc_std_fs_remove(as_bytes_ptr(p2), p2.len) != 0i32 => return 15i32
    cold if zc_std_fs_exists(as_bytes_ptr(p2), p2.len) != 0i32 => return 16i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, wrap_malloc=True)
    assert_run_ok(cr, expected_rc=0, context="F23/F24 std/fs + Contract §2 file handle lifecycle")


def _t1_a5_04_string_fmt_sort_and_float_fmt(session: E2ESession) -> None:
    # 1. Core frozen string/fmt/sort APIs
    base_src = """\
import "std/string"
import "std/fmt"
import "std/sort"

fn main() -> i32 {
    // FNV-1a 64-bit official reference vectors
    cold if str_hash_fnv1a(b"") != 0xCBF2_9CE4_8422_2325u64 => return 1i32
    cold if str_hash_fnv1a(b"foobar") != 0x8594_4171_F739_67E8u64 => return 2i32
    cold if str_count_byte(b"banana", 'a') != 3 => return 3i32

    parsed := switch str_parse_i64(b"  -12345  ") {
        Ok(v) => v
        Err(_) => return 4i32
    }
    cold if parsed != -12345 => return 5i32

    fb := fmt_new()
    cold if !fmt_push_bytes(&fb, b"n=") => return 6i32
    cold if !fmt_push_i64(&fb, -42) => return 7i32
    cold if !fmt_push_byte(&fb, ' ') => return 8i32
    cold if !fmt_push_hex(&fb, 0xABu64, 4) => return 9i32
    cold if !fmt_push_byte(&fb, ' ') => return 10i32
    cold if !fmt_push_bool(&fb, true) => return 11i32
    cold if fmt_is_overflow(&fb) => return 12i32
    cold if !str_eq(fb.data[0..fmt_len(&fb)], b"n=-42 00ab true") => return 13i32

    nums := [5, -3, 99, 0, -3, 42]
    sort_i64(nums[0..6])
    cold if nums[0] != -3 or nums[1] != -3 or nums[2] != 0 or nums[5] != 99 => return 14i32
    0i32
}
"""
    cr = zc_compile_and_run(session, base_src, strict=True, wrap_malloc=True)
    assert_run_ok(cr, expected_rc=0, context="F24 std/string + std/fmt + std/sort core")

    # 2. Verify M4 F24 float formatter exists in stdlib/std/fmt.zc and compiles + formats `3.14159`
    fmt_path = REPO_ROOT / "stdlib" / "std" / "fmt.zc"
    fmt_text = fmt_path.read_text(encoding="utf-8")
    # Match `pub fn <name>(buf: &FmtBuf, val: f64[, prec: i64|i32|u32]) -> bool`
    m = re.search(
        r"pub\s+fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*\bf64\b[^)]*)\)",
        fmt_text,
    )
    if not m:
        raise E2EFailure(
            "F24 `stdlib/std/fmt.zc` does not define any `pub fn` float (`f64`) formatter yet!"
        )
    fn_name = m.group(1)
    params_raw = [p.strip() for p in m.group(2).split(",") if p.strip()]
    if len(params_raw) == 2:
        call_expr = f"{fn_name}(&fb, 3.14159)"
    elif len(params_raw) == 3:
        p3 = params_raw[2]
        if "i32" in p3:
            prec_arg = "2i32"
        elif "u32" in p3:
            prec_arg = "2u32"
        elif "u64" in p3:
            prec_arg = "2u64"
        else:
            prec_arg = "2"
        call_expr = f"{fn_name}(&fb, 3.14159, {prec_arg})"
    else:
        raise E2EFailure(f"F24 unexpected float formatter signature `{fn_name}({m.group(2)})`")

    float_src = f"""\
import "std/fmt"
import "std/string"

fn main() -> i32 {{
    fb := fmt_new()
    ok := {call_expr}
    cold if !ok or fmt_is_overflow(&fb) => return 1i32
    out := fb.data[0..fmt_len(&fb)]
    cold if !str_starts_with(out, b"3.14") => return 2i32
    0i32
}}
"""
    cr_f = zc_compile_and_run(session, float_src, strict=True, wrap_malloc=True)
    assert_run_ok(cr_f, expected_rc=0, context=f"F24 float formatter `{fn_name}` runtime check")


def _t1_a5_05_json_parse_tape_and_object_lookup(session: E2ESession) -> None:
    src = r"""import "std/json"
import "std/string"

fn main() -> i32 {
    payload := b"{\"name\":\"\\u0041BC\",\"nums\":[1,2,3],\"ok\":true,\"nil\":null}"
    tape := json_tape_new()
    cnt := switch json_parse_tape(payload, &tape) {
        Ok(n) => n
        Err(_) => return 1i32
    }
    cold if cnt != json_count_tokens(&tape) or cnt < 10 => return 2i32

    k_nums := json_object_find_key(payload, &tape, 0, b"nums")
    cold if k_nums < 0 => return 3i32
    next_after := json_skip_value(&tape, k_nums)
    cold if next_after <= k_nums => return 4i32

    k_ok := json_object_find_key(payload, &tape, 0, b"ok")
    cold if k_ok < 0 => return 5i32
    is_true := switch tape.tokens[k_ok].kind {
        JsonKind.BoolTrue => true
        _ => false
    }
    cold if !is_true => return 6i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, wrap_malloc=True)
    assert_run_ok(cr, expected_rc=0, context="F24 std/json parse/lookup/skip under --wrap=malloc")


def _t1_a5_06_time_monotonic_sleep_wallclock(session: E2ESession) -> None:
    src = """\
import "std/time"

extern "C" {
    fn zc_std_sleep_ns(ns: i64) -> i32
    fn zc_std_wall_clock_ns() -> i64
}

fn main() -> i32 {
    wall := zc_std_wall_clock_ns()
    // Unix epoch ns must be after 2023-11-14 (1.7e18 ns)
    cold if wall < 1700000000000000000 => return 1i32

    t0 := now_ns()
    rc := zc_std_sleep_ns(10000000)
    cold if rc != 0i32 => return 2i32
    dt := elapsed_ns(t0)
    cold if dt < 5000000u64 => return 3i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, wrap_malloc=True)
    assert_run_ok(cr, expected_rc=0, context="F23/F24 std/time + sleep_ns + wall_clock_ns")


def _t1_a5_07_net_udp_ipv4_and_tcp_loopback(session: E2ESession) -> None:
    src = """\
import "std/net"
import "std/string"

extern "C" {
    fn zc_std_udp_bind_ipv4(ipv4_host_order: u32, port: u16, out_port: *u16) -> i64
    fn zc_std_udp_send_to_ipv4(sock: i64, ipv4_host_order: u32, port: u16, buf: const *u8, len: i64) -> i64
    fn zc_std_udp_recv_from_ipv4(sock: i64, buf: *u8, cap: i64, out_ipv4: *u32, out_port: *u16) -> i64
    fn zc_std_tcp_listen_ipv4(ipv4_host_order: u32, port: u16, out_port: *u16) -> i64
    fn zc_std_tcp_accept(listener_handle: i64, timeout_ms: i32) -> i64
    fn zc_std_tcp_connect_ipv4(ipv4_host_order: u32, port: u16) -> i64
    fn zc_std_tcp_read(stream_handle: i64, buf: *u8, cap: i64) -> i64
    fn zc_std_tcp_write(stream_handle: i64, buf: const *u8, len: i64) -> i64
    fn zc_std_tcp_close(handle: i64) -> i32
}

fn main() -> i32 {
    // 1. Existing std/net loopback UDP on ephemeral port 0
    s_lo := switch udp_bind_loopback(0u16) {
        Ok(s) => s
        Err(_) => return 1i32
    }
    p_lo := udp_local_port(s_lo)
    cold if p_lo == 0u16 => return 2i32
    _ := udp_set_recv_timeout_ms(s_lo, 200u32)
    _ := switch udp_send_loopback(s_lo, p_lo, b"ping") {
        Ok(n) => n
        Err(_) => return 3i32
    }
    ubuf := [0u8; 16]
    un := switch udp_recv(s_lo, ubuf[0..16]) {
        Ok(n) => i64(n)
        Err(_) => return 4i32
    }
    udp_close(s_lo)
    cold if un != 4 or !str_eq(ubuf[0..4], b"ping") => return 5i32

    // 2. Contract §2 IPv4 UDP bind/send_to/recv_from on 127.0.0.1:0
    loopback := 0x7F000001u32
    uport := [0u16; 1]
    u_sock := zc_std_udp_bind_ipv4(loopback, 0u16, as_ptr(uport))
    cold if u_sock < 0 or uport[0] == 0u16 => return 6i32
    umsg := b"udp4"
    cold if zc_std_udp_send_to_ipv4(u_sock, loopback, uport[0], as_bytes_ptr(umsg), umsg.len) != 4 => return 7i32
    urx := [0u8; 16]
    src_ip := [0u32; 1]
    src_port := [0u16; 1]
    urn := zc_std_udp_recv_from_ipv4(u_sock, as_mut_bytes_ptr(urx), 16, as_ptr(src_ip), as_ptr(src_port))
    cold if urn != 4 or src_ip[0] != loopback or !str_eq(urx[0..4], b"udp4") => return 8i32

    // 3. Contract §2 TCP loopback listen/connect/accept/write/read/close
    tport := [0u16; 1]
    lst := zc_std_tcp_listen_ipv4(loopback, 0u16, as_ptr(tport))
    cold if lst < 0 or tport[0] == 0u16 => return 9i32
    cli := zc_std_tcp_connect_ipv4(loopback, tport[0])
    cold if cli < 0 => return 10i32
    srv := zc_std_tcp_accept(lst, 500i32)
    cold if srv < 0 => return 11i32

    tmsg := b"hello_tcp"
    cold if zc_std_tcp_write(cli, as_bytes_ptr(tmsg), tmsg.len) != 9 => return 12i32
    trx := [0u8; 32]
    trn := zc_std_tcp_read(srv, as_mut_bytes_ptr(trx), 32)
    cold if trn != 9 or !str_eq(trx[0..9], b"hello_tcp") => return 13i32

    _ := zc_std_tcp_close(srv)
    _ := zc_std_tcp_close(cli)
    _ := zc_std_tcp_close(lst)
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, wrap_malloc=True, run_timeout=15.0)
    assert_run_ok(cr, expected_rc=0, context="F23/F24 UDP IPv4 + TCP loopback under --wrap=malloc")


def _t1_a5_08_vmem_swissmap_vvec_tape_and_arena(session: E2ESession) -> None:
    src = """\
import "std/vmem"
import "std/arena"

fn main() -> i32 {
    // 1. VmemVec address stability across growth
    vv := switch vvec_open(4194304u64, 65536u64) {
        Ok(v) => v
        Err(_) => return 1i32
    }
    base0 := vvec_base_addr(vv)
    for i in 0..1000 {
        _ := switch vvec_push_u64(vv, u64(i * 7)) {
            Ok(x) => x
            Err(_) => return 2i32
        }
    }
    cold if vvec_base_addr(vv) != base0 or vvec_len_u64(vv) != 1000u64 => return 3i32
    v999 := switch vvec_get_u64(vv, 999u64) {
        Ok(val) => val
        Err(_) => return 4i32
    }
    cold if v999 != 6993u64 => return 5i32
    vvec_close(vv)

    // 2. SwissMap 2,000 entries insert/update/delete
    sm := switch smap_open(64u64) {
        Ok(m) => m
        Err(_) => return 6i32
    }
    for k in 1..=2000 {
        _ := switch smap_put(sm, u64(k), u64(k * 11)) {
            Ok(x) => x
            Err(_) => return 7i32
        }
    }
    cold if smap_len(sm) != 2000u64 => return 8i32
    _ := smap_put(sm, 42u64, 9999u64)
    got42 := smap_get(sm, 42u64) ?? 0u64
    cold if got42 != 9999u64 => return 9i32
    cold if !smap_del(sm, 42u64) or smap_len(sm) != 1999u64 => return 10i32
    smap_close(sm)

    // 3. BootArena reserve/carve/seal/release
    ar := switch arena_reserve(65536u64) {
        Ok(a) => a
        Err(_) => return 11i32
    }
    _ := switch arena_carve_offset(ar, 256u64, 64u64) {
        Ok(off) => off
        Err(_) => return 12i32
    }
    cold if arena_used(ar) < 256u64 => return 13i32
    _ := switch arena_seal(ar) {
        Ok(x) => x
        Err(_) => return 14i32
    }
    cold if !arena_is_sealed(ar) => return 15i32
    arena_release(ar)
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, wrap_malloc=True)
    assert_run_ok(cr, expected_rc=0, context="F24/F29 std/vmem + std/arena under --wrap=malloc")


def _t1_a5_09_new_m4_pure_zc_modules_audit(session: E2ESession) -> None:
    required = ("math", "mem", "collections", "path", "rand", "hash", "testing")
    stdlib_dir = REPO_ROOT / "stdlib" / "std"
    missing = [m for m in required if not (stdlib_dir / f"{m}.zc").is_file()]
    if missing:
        raise E2EFailure(
            f"F24 missing new M4 pure-ZC stdlib module(s): {missing} under {stdlib_dir}"
        )

    heap_re = re.compile(r"\b(?:malloc|calloc|realloc|free)\s*\(")
    for mod in required:
        mod_path = stdlib_dir / f"{mod}.zc"
        text = mod_path.read_text(encoding="utf-8")
        if len(text.strip()) < 40:
            raise E2EFailure(f"F24 module `std/{mod}.zc` appears stubbed/empty ({len(text)} B)")
        if heap_re.search(text):
            raise E2EFailure(f"F24 module `std/{mod}.zc` contains forbidden heap call")

        # Must pass `--check-only --strict-syntax` via importing it
        imp_src = f'import "std/{mod}"\n\nfn main() -> i32 {{\n    0i32\n}}\n'
        res, _ = zc_check(session, imp_src, strict=True, diag="json")
        if res.rc != 0:
            raise E2EFailure(
                f"F24 importing `std/{mod}` failed `--check-only --strict-syntax` (rc={res.rc}):\n{res.stderr[:600]}"
            )
        # Must pass `zc fmt --check`
        with session.tempdir() as td:
            rfmt = zc_cli(session, ["fmt", "--check", str(mod_path)], cwd=td)
            if rfmt.rc != 0:
                raise E2EFailure(
                    f"F24 `stdlib/std/{mod}.zc` failed `zc fmt --check` (rc={rfmt.rc})"
                )


# ---------------------------------------------------------------------------
# Area A6 — Peak-RAM Footprint, Static `.bss` & Runtime Efficiency (7 tests)
# ---------------------------------------------------------------------------


def _t1_a6_01_gcc13_ai_infer_supercore_and_no_lean_guard(session: E2ESession) -> None:
    gcc = shutil.which("gcc")
    if not gcc:
        raise E2EFailure("Host `gcc` not found")
    csrc_dir = REPO_ROOT / "csrc"

    with session.tempdir() as td:
        td_path = Path(td)
        # (a) csrc/test_ai_infer.c under strict GCC 13.3 -Werror
        ai_exe = td_path / "test_ai_infer"
        r_ai = run_cmd(
            [
                gcc,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-UNDEBUG",
                "-pthread",
                f"-I{csrc_dir}",
                str(csrc_dir / "test_ai_infer.c"),
                "-lm",
                "-o",
                str(ai_exe),
            ],
            cwd=td_path,
            env=session.make_env(),
            timeout=60,
        )
        if r_ai.rc != 0:
            raise E2EFailure(
                f"F15 `csrc/test_ai_infer.c` failed strict GCC -Werror build (rc={r_ai.rc}):\n{r_ai.stderr[:1000]}"
            )
        rr_ai = run_cmd([str(ai_exe)], cwd=td_path, env=session.make_env(), timeout=60)
        if rr_ai.rc != 0:
            raise E2EFailure(f"F15 `test_ai_infer` execution failed (rc={rr_ai.rc}):\n{rr_ai.stderr[:600]}")

        # (b) csrc/test_supercore.c under --wrap=malloc 3x deterministically
        sc_exe = td_path / "test_supercore"
        trap_c = session.ensure_wrap_trap_c()
        r_sc = run_cmd(
            [
                gcc,
                "-std=c11",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-UNDEBUG",
                "-pthread",
                f"-I{csrc_dir}",
                str(csrc_dir / "test_supercore.c"),
                str(trap_c),
                "-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free",
                "-lm",
                "-o",
                str(sc_exe),
            ],
            cwd=td_path,
            env=session.make_env(),
            timeout=60,
        )
        if r_sc.rc != 0:
            raise E2EFailure(f"F15 `test_supercore.c` build failed (rc={r_sc.rc}):\n{r_sc.stderr[:800]}")
        for trial in range(1, 4):
            rr_sc = run_cmd([str(sc_exe)], cwd=td_path, env=session.make_env(), timeout=30)
            if rr_sc.rc != 0:
                raise E2EFailure(
                    f"F15 `test_supercore` flaked/failed on run {trial}/3 (rc={rr_sc.rc}):\n"
                    f"STDOUT:\n{rr_sc.stdout[:500]}\nSTDERR:\n{rr_sc.stderr[:500]}"
                )

        # (c) tests/test_compiler_core.py exits 0 with `lean` absent from PATH
        env_nolean = session.make_env()
        path_parts = [p for p in env_nolean.get("PATH", "").split(os.pathsep) if p and not (Path(p) / "lean").exists()]
        env_nolean["PATH"] = os.pathsep.join(path_parts)
        r_core = run_cmd(
            [sys.executable, "-B", str(REPO_ROOT / "tests" / "test_compiler_core.py")],
            cwd=REPO_ROOT,
            env=env_nolean,
            timeout=120,
        )
        if r_core.rc != 0:
            raise E2EFailure(
                f"F15 `tests/test_compiler_core.py` failed without `lean` on PATH (rc={r_core.rc}):\n"
                f"STDERR:\n{r_core.stderr[-1000:]}\nSTDOUT:\n{r_core.stdout[-600:]}"
            )


def _t1_a6_02_print_i64_no_printf_peak_rss(session: E2ESession) -> None:
    src = """\
import "std/io"

fn main() -> i32 {
    print_i64("ans", 42)
    print_i64("zero", 0)
    print_i64("neg", -1)
    print_i64("max", 9223372036854775807)
    print_i64("min", -9223372036854775807 - 1)
    0i32
}
"""
    base_rss = session.get_baseline_noio_rss_kib()
    cr = zc_compile_and_run(
        session,
        src,
        strict=True,
        opt="O3",
        wrap_malloc=True,
        measure_rss=True,
        rss_runs=3,
    )
    assert_run_ok(cr, expected_rc=0, context="F27 print_i64 execution + --wrap=malloc")
    assert cr.run_res is not None
    expected_out = (
        "ans: 42\n"
        "zero: 0\n"
        "neg: -1\n"
        "max: 9223372036854775807\n"
        "min: -9223372036854775808\n"
    )
    if cr.run_res.stdout != expected_out:
        raise E2EFailure(f"F27 stdout mismatch:\nEXPECTED:\n{expected_out!r}\nGOT:\n{cr.run_res.stdout!r}")
    assert cr.rss_kib is not None
    limit = base_rss + 32
    if cr.rss_kib > limit:
        raise E2EFailure(
            f"F27 `zc_print_i64` Peak RSS bloat: median={cr.rss_kib} KiB (samples={cr.rss_samples}) "
            f"exceeds baseline zc_noio ({base_rss} KiB) + 32 KiB = {limit} KiB "
            f"(delta=+{cr.rss_kib - base_rss} KiB; likely glibc printf buffer!)"
        )


def _t1_a6_03_emit_lib_selective_shim_bss_and_cc_cmd(session: E2ESession) -> None:
    lib_src = """\
import "std/io"

pub fn log_value(v: i64) {
    print_i64("val", v)
}
"""
    bin_src = """\
import "std/io"

fn main() -> i32 {
    print_i64("ok", 7)
    0i32
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        (td_path / "io_lib.zc").write_text(lib_src, encoding="utf-8")
        (td_path / "io_bin.zc").write_text(bin_src, encoding="utf-8")

        lib_a = td_path / "libio.a"
        lib_so = td_path / "libio.so"
        ra = zc_cli(session, ["io_lib.zc", "--emit-lib", "--strict-syntax", "-o", str(lib_a)], cwd=td_path)
        if ra.rc != 0 or not lib_a.exists():
            raise E2EFailure(f"F28 --emit-lib .a failed (rc={ra.rc}):\n{ra.stderr[:600]}")
        rso = zc_cli(session, ["io_lib.zc", "--emit-lib", "--strict-syntax", "-o", str(lib_so)], cwd=td_path)
        if rso.rc != 0 or not lib_so.exists():
            raise E2EFailure(f"F28 --emit-lib .so failed (rc={rso.rc}):\n{rso.stderr[:600]}")

        bss_a = measure_elf_bss_bytes(lib_a)
        bss_so = measure_elf_bss_bytes(lib_so)
        if bss_a >= 65_536:
            raise E2EFailure(
                f"F28 `--emit-lib` libio.a `.bss` leak: {bss_a:,} B >= 65,536 B (selective shim gating missing)"
            )
        if bss_so >= 65_536:
            raise E2EFailure(
                f"F28 `--emit-lib` libio.so `.bss` leak: {bss_so:,} B >= 65,536 B (selective shim gating missing)"
            )

        rcmd = zc_cli(session, ["io_bin.zc", "--strict-syntax", "--print-cc-cmd"], cwd=td_path)
        if rcmd.rc != 0:
            raise E2EFailure(f"F28 `--print-cc-cmd` failed (rc={rcmd.rc}):\n{rcmd.stderr[:600]}")
        cc_out = f"{rcmd.stdout}\n{rcmd.stderr}"
        for tok in ("-DZC_STD_SELECTIVE", "-DZC_STD_NEED_IO", "-Wl,--as-needed"):
            if tok not in cc_out:
                raise E2EFailure(f"F28 `--print-cc-cmd` missing `{tok}`:\n{cc_out[:1000]}")
        if "ZC_STD_NEED_URING" in cc_out:
            raise E2EFailure(f"F28 `--print-cc-cmd` unexpectedly enabled `ZC_STD_NEED_URING` for std/io-only program")


def _t1_a6_04_zero_malloc_ci_audit_and_multi_stdlib_wrap_trap(session: E2ESession) -> None:
    r_audit = run_cmd(
        [sys.executable, "-B", str(CI_VERIFY_SCRIPT), "--zero-malloc-audit"],
        cwd=REPO_ROOT,
        env=session.make_env(),
        timeout=60,
    )
    if r_audit.rc != 0:
        raise E2EFailure(
            f"F15/F27/F28 `zc_ci_verify.py --zero-malloc-audit` failed (rc={r_audit.rc}):\n"
            f"{r_audit.stdout}\n{r_audit.stderr}"
        )

    src = """\
import "std/io"
import "std/fmt"
import "std/string"
import "std/json"
import "std/vmem"
import "std/sort"

fn main() -> i32 {
    fb := fmt_new()
    _ := fmt_push_bytes(&fb, b"{\\"a\\":")
    _ := fmt_push_i64(&fb, 77)
    _ := fmt_push_byte(&fb, '}')
    tape := json_tape_new()
    _ := switch json_parse_tape(fb.data[0..fmt_len(&fb)], &tape) {
        Ok(n) => n
        Err(_) => return 1i32
    }
    arr := [9, 2, 7, 1]
    sort_i64(arr[0..4])
    cold if arr[0] != 1 or arr[3] != 9 => return 2i32
    sm := switch smap_open(32u64) {
        Ok(m) => m
        Err(_) => return 3i32
    }
    _ := smap_put(sm, 1u64, 100u64)
    got := smap_get(sm, 1u64) ?? 0u64
    smap_close(sm)
    cold if got != 100u64 => return 4i32
    print_i64("multi_ok", i64(got))
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, wrap_malloc=True)
    assert_run_ok(cr, expected_rc=0, context="multi-module stdlib program under --wrap=malloc")


def _t1_a6_05_f29_c11_runtime_tests_and_swissmap_rss(session: E2ESession) -> None:
    gcc = shutil.which("gcc")
    if not gcc:
        raise E2EFailure("Host `gcc` not found")
    csrc_dir = REPO_ROOT / "csrc"

    arena_hdr = (csrc_dir / "zc_boot_arena.h").read_text(encoding="utf-8")
    if "zc_boot_arena_carve_aligned" not in arena_hdr:
        raise E2EFailure("F29 `csrc/zc_boot_arena.h` missing `zc_boot_arena_carve_aligned` API")

    with session.tempdir() as td:
        td_path = Path(td)
        for test_name in ("test_vmem", "test_boot_arena", "test_packed_compact", "test_inplace_mutation"):
            c_file = csrc_dir / f"{test_name}.c"
            if not c_file.is_file():
                raise E2EFailure(f"F29 expected C11 test `{c_file}` to exist")
            exe = td_path / test_name
            rc = run_cmd(
                [
                    gcc,
                    "-std=c11",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wpedantic",
                    "-UNDEBUG",
                    "-pthread",
                    f"-I{csrc_dir}",
                    str(c_file),
                    "-lm",
                    "-o",
                    str(exe),
                ],
                cwd=td_path,
                env=session.make_env(),
                timeout=60,
            )
            if rc.rc != 0:
                raise E2EFailure(f"F29 `{test_name}.c` build failed (rc={rc.rc}):\n{rc.stderr[:800]}")
            rr = run_cmd([str(exe)], cwd=td_path, env=session.make_env(), timeout=60)
            if rr.rc != 0:
                raise E2EFailure(f"F29 `{test_name}` run failed (rc={rr.rc}):\n{rr.stderr[:600]}")

    # ZC SwissMap 4,096-key RSS & wrap-malloc check
    smap_src = """\
import "std/vmem"

fn main() -> i32 {
    sm := switch smap_open(64u64) {
        Ok(m) => m
        Err(_) => return 1i32
    }
    for i in 1..=4096 {
        _ := switch smap_put(sm, u64(i), u64(i * 3)) {
            Ok(x) => x
            Err(_) => return 2i32
        }
    }
    acc := 0u64
    for i in 1..=4096 {
        v := smap_get(sm, u64(i)) ?? 0u64
        acc = acc +% v
    }
    smap_close(sm)
    // 3 * (4096 * 4097 / 2) = 25171968
    cold if acc != 25171968u64 => return 3i32
    0i32
}
"""
    base_rss = session.get_baseline_noio_rss_kib()
    cr = zc_compile_and_run(
        session,
        smap_src,
        strict=True,
        opt="O3",
        wrap_malloc=True,
        measure_rss=True,
        rss_runs=3,
    )
    assert_run_ok(cr, expected_rc=0, context="F29 ZC SwissMap 4096-key workload")
    assert cr.rss_kib is not None
    if cr.rss_kib > base_rss + 512:
        raise E2EFailure(
            f"F29 SwissMap 4096-key Peak RSS too high: {cr.rss_kib} KiB > baseline({base_rss}) + 512 KiB"
        )


def _t1_a6_06_benchmark_honest_memory_metrics_and_c1_fix(session: E2ESession) -> None:
    bench_path = REPO_ROOT / "benchmarks" / "zc_vs_c_vs_rust.py"
    r_py = run_cmd(
        [sys.executable, "-B", "-m", "py_compile", str(bench_path)],
        cwd=REPO_ROOT,
        env=session.make_env(),
        timeout=30,
    )
    if r_py.rc != 0:
        raise E2EFailure(f"F30 `benchmarks/zc_vs_c_vs_rust.py` failed py_compile:\n{r_py.stderr}")

    text = bench_path.read_text(encoding="utf-8")
    if "memset(a.base, 0, 2ULL * 1024ULL * 1024ULL)" in text:
        raise E2EFailure("F30 benchmark still contains C1 2 MiB over-prefault bug!")
    low = text.lower()
    missing = []
    for label, pat in (
        ("ru_maxrss", r"ru_maxrss"),
        ("VmHWM", r"vmhwm"),
        ("USS", r"\buss\b|private_dirty|smaps_rollup"),
        ("Memory-Time MiB*s", r"mib"),
        ("geometric mean", r"geomean|geometric"),
        ("SwissMap benchmark", r"swissmap"),
    ):
        if not re.search(pat, low):
            missing.append(label)
    if missing:
        raise E2EFailure(
            f"F30 `benchmarks/zc_vs_c_vs_rust.py` missing required honest memory metrics: {missing}"
        )


def _t1_a6_07_large_non_main_bss_4x256k_rss_hygiene(session: E2ESession) -> None:
    src = """\
fn work_a(seed: u8) -> u64 {
    buf := [0u8; 262144]
    for i in 0..262144 {
        buf[i] = seed ^ u8(i & 0xFF)
    }
    acc := 0u64
    for i in 0..262144 {
        acc = acc +% u64(buf[i])
    }
    acc
}

fn work_b(seed: u8) -> u64 {
    buf := [0u8; 262144]
    for i in 0..262144 {
        buf[i] = seed ^ u8((i + 1) & 0xFF)
    }
    acc := 0u64
    for i in 0..262144 {
        acc = acc +% u64(buf[i])
    }
    acc
}

fn work_c(seed: u8) -> u64 {
    buf := [0u8; 262144]
    for i in 0..262144 {
        buf[i] = seed ^ u8((i + 2) & 0xFF)
    }
    acc := 0u64
    for i in 0..262144 {
        acc = acc +% u64(buf[i])
    }
    acc
}

fn work_d(seed: u8) -> u64 {
    buf := [0u8; 262144]
    for i in 0..262144 {
        buf[i] = seed ^ u8((i + 3) & 0xFF)
    }
    acc := 0u64
    for i in 0..262144 {
        acc = acc +% u64(buf[i])
    }
    acc
}

fn main() -> i32 {
    s := work_a(1u8) +% work_b(2u8) +% work_c(3u8) +% work_d(4u8)
    // Each 262144-byte sum of (seed ^ (0..255)) repeated 1024x equals 1024 * 32640 = 33423360
    cold if s != 133693440u64 => return 1i32
    0i32
}
"""
    base_rss = session.get_baseline_noio_rss_kib()
    cr = zc_compile_and_run(
        session,
        src,
        strict=True,
        opt="O3",
        measure_rss=True,
        rss_runs=3,
    )
    assert_run_ok(cr, expected_rc=0, context="F31 4x 256 KiB sequential non-main arrays")
    assert cr.rss_kib is not None
    limit = base_rss + 640
    if cr.rss_kib > limit:
        raise E2EFailure(
            f"F31 4x 256 KiB non-main arrays accumulated physical pages: "
            f"median={cr.rss_kib} KiB (samples={cr.rss_samples}) > baseline({base_rss}) + 640 KiB = {limit} KiB "
            f"(delta=+{cr.rss_kib - base_rss} KiB)"
        )


# ---------------------------------------------------------------------------
# Area A7 — Documentation Truth, Syntax Reference & CI Parity (6 tests)
# ---------------------------------------------------------------------------


def _t1_a7_01_docs_syntax_completeness_and_line_floor(session: E2ESession) -> None:
    syntax_md = REPO_ROOT / "docs" / "syntax.md"
    if not syntax_md.is_file():
        raise E2EFailure("F32 `docs/syntax.md` missing")
    text = syntax_md.read_text(encoding="utf-8")
    lines = text.splitlines()
    if len(lines) < 900:
        raise E2EFailure(
            f"F32 `docs/syntax.md` is too short ({len(lines)} lines < 900 required for complete reference)"
        )
    low = text.lower()
    required_topics = (
        ("isize", r"\bisize\b"),
        ("defer", r"\bdefer\b"),
        ("import ... as", r'import\s+"[^"]+"\s+as\b|\bas\b.*alias'),
        ("for x in", r"\bfor\s+\w+\s+in\b"),
        ("type alias", r"\btype\s+[A-Z]\w*"),
        ("generic enum", r"\benum\s+[A-Z]\w*\["),
        ("generic impl", r"\bimpl\["),
        ("switch OR-pattern", r"\bswitch\b"),
        ("par for", r"\bpar\s+for\b"),
        ("raw block", r"\braw\s*\{"),
        ("region block", r"\bregion\s*\{"),
        ("requires/ensures", r"\brequires\s*\("),
        ("operator precedence", r"precedence"),
        ("grammar / EBNF", r"\bebnf\b|grammar"),
    )
    missing = [name for name, pat in required_topics if not re.search(pat, text if name in ("type alias", "generic enum", "generic impl") else low)]
    if missing:
        raise E2EFailure(f"F32 `docs/syntax.md` missing documented topics: {missing}")


def _t1_a7_02_docs_syntax_standalone_snippets_compile(session: E2ESession) -> None:
    syntax_md = REPO_ROOT / "docs" / "syntax.md"
    text = syntax_md.read_text(encoding="utf-8")
    blocks = extract_zc_code_blocks(text)
    standalone = [b for b in blocks if b.kind == "STANDALONE"]
    if len(standalone) < 15:
        raise E2EFailure(
            f"F32 `docs/syntax.md` has only {len(standalone)} STANDALONE ```zc blocks (need >= 15; total blocks={len(blocks)})"
        )
    def _check_one(blk):
        res, _ = zc_check(session, blk.code, filename=f"syntax_block_{blk.index}.zc", strict=True, diag="json")
        if res.rc != 0:
            return f"block#{blk.index}@L{blk.start_line} (rc={res.rc}): {res.stderr.strip()[:180]}"
        return None

    with ThreadPoolExecutor(max_workers=6) as pool:
        failures = [f for f in pool.map(_check_one, standalone) if f is not None]
    if failures:
        raise E2EFailure(
            f"F32 {len(failures)}/{len(standalone)} standalone blocks in `docs/syntax.md` failed `--check-only --strict-syntax`:\n"
            + "\n".join(failures[:8])
        )


def _t1_a7_03_new_reference_docs_present_and_substantive(session: E2ESession) -> None:
    expected_docs = (
        ("docs/cli.md", ("zc.toml", "exit")),
        ("docs/stdlib.md", ("std/math", "std/collections", "std/testing")),
        ("docs/diagnostics.md", ("E2016", "E2050", "E2051")),
        ("docs/memory_and_benchmarks.md", ("ru_maxrss", "MiB")),
    )
    missing_files: list[str] = []
    short_files: list[str] = []
    missing_terms: list[str] = []
    for rel, terms in expected_docs:
        p = REPO_ROOT / rel
        if not p.is_file():
            missing_files.append(rel)
            continue
        text = p.read_text(encoding="utf-8")
        n_lines = len(text.splitlines())
        if n_lines < 100:
            short_files.append(f"{rel} ({n_lines} lines < 100)")
        for t in terms:
            if t.lower() not in text.lower():
                missing_terms.append(f"{rel} missing `{t}`")
    if missing_files or short_files or missing_terms:
        raise E2EFailure(
            f"F33 new reference docs incomplete — missing_files={missing_files}, "
            f"short={short_files}, missing_terms={missing_terms}"
        )


def _t1_a7_04_cli_doc_covers_all_21_subcommands_and_exit_codes(session: E2ESession) -> None:
    cli_md = REPO_ROOT / "docs" / "cli.md"
    if not cli_md.is_file():
        raise E2EFailure("F33 `docs/cli.md` missing")
    text = cli_md.read_text(encoding="utf-8")
    subcommands = (
        "check",
        "doctor",
        "explain",
        "fix",
        "verify",
        "bridge",
        "holes",
        "synth",
        "agent-loop",
        "pack",
        "mem-plan",
        "audit",
        "lift",
        "selfhost",
        "init",
        "build",
        "test",
        "clean",
        "fmt",
        "lsp",
        "run",
    )
    missing = [sc for sc in subcommands if not re.search(rf"\b{re.escape(sc)}\b", text)]
    if missing:
        raise E2EFailure(f"F33 `docs/cli.md` missing subcommand(s): {missing}")
    for code in range(8):
        if not re.search(rf"\b{code}\b", text):
            raise E2EFailure(f"F33 `docs/cli.md` missing exit code `{code}`")


def _count_lean_print_axioms(lean_file: Path) -> int:
    text = lean_file.read_text(encoding="utf-8")
    return len(re.findall(r"(?m)^\s*#print\s+axioms\b", text))


def _t1_a7_05_specialized_docs_bridge_cldms_ultra_mem_synced(session: E2ESession) -> None:
    lean_dir = REPO_ROOT / "lean4"
    # Statically parse live Lean theorem counts (no `lean` binary required!)
    n_bridge_anti = _count_lean_print_axioms(lean_dir / "ZcBridgeAntiToctou.lean")
    n_bridge_v3 = _count_lean_print_axioms(lean_dir / "ZcBridgeV3Cert.lean")
    n_bridge_tot = n_bridge_anti + n_bridge_v3
    n_cldms = _count_lean_print_axioms(lean_dir / "ZcCldsmAlgebra.lean")
    n_subbit = _count_lean_print_axioms(lean_dir / "ZcSubBitCodec.lean")
    n_ai_infer = _count_lean_print_axioms(lean_dir / "ZcAiInferCert.lean")
    n_ultra_v2 = _count_lean_print_axioms(lean_dir / "ZcAiUltraMemV2Cert.lean")

    bridge_txt = (REPO_ROOT / "docs" / "bridge.md").read_text(encoding="utf-8")
    for tok in (str(n_bridge_anti), str(n_bridge_v3), str(n_bridge_tot), "--auto-plan", "v3"):
        if tok.lower() not in bridge_txt.lower():
            raise E2EFailure(f"F34 `docs/bridge.md` missing `{tok}` (live counts: {n_bridge_anti}+{n_bridge_v3}={n_bridge_tot})")

    cldms_txt = (REPO_ROOT / "docs" / "cldms.md").read_text(encoding="utf-8")
    for tok in (str(n_cldms), str(n_subbit), str(n_ai_infer)):
        if not re.search(rf"\b{re.escape(tok)}\b", cldms_txt):
            raise E2EFailure(
                f"F34 `docs/cldms.md` missing live theorem count `{tok}` "
                f"(live: cldms={n_cldms}, subbit={n_subbit}, ai_infer={n_ai_infer})"
            )

    ultra_txt = (REPO_ROOT / "docs" / "ultra_memory.md").read_text(encoding="utf-8")
    for tok in ("ZcAiUltraMemV2Cert", str(n_ultra_v2), "mem_budget"):
        if tok not in ultra_txt:
            raise E2EFailure(f"F34 `docs/ultra_memory.md` missing `{tok}` (v2 live count={n_ultra_v2})")


def _t1_a7_06_ci_verify_docs_truth_and_examples_strict_fmt(session: E2ESession) -> None:
    r_ci = run_cmd(
        [sys.executable, "-B", str(CI_VERIFY_SCRIPT), "--zero-malloc-audit", "--check-docs-truth"],
        cwd=REPO_ROOT,
        env=session.make_env(),
        timeout=60,
    )
    if r_ci.rc != 0:
        raise E2EFailure(
            f"F34 `zc_ci_verify.py --zero-malloc-audit --check-docs-truth` failed (rc={r_ci.rc}):\n"
            f"{r_ci.stdout}\n{r_ci.stderr}"
        )

    examples = sorted((REPO_ROOT / "examples").glob("*.zc"))
    if len(examples) < 12:
        raise E2EFailure(f"F34 expected >=12 examples/*.zc, found {len(examples)}")
    with session.tempdir() as td:
        for ex in examples:
            rc = zc_cli(session, [str(ex), "--check-only", "--strict-syntax"], cwd=td)
            if rc.rc != 0:
                raise E2EFailure(
                    f"F34 example `{ex.name}` failed `--check-only --strict-syntax` (rc={rc.rc}):\n{rc.stderr[:500]}"
                )
            rf = zc_cli(session, ["fmt", "--check", str(ex)], cwd=td)
            if rf.rc != 0:
                raise E2EFailure(f"F34 example `{ex.name}` failed `zc fmt --check` (rc={rf.rc})")


def get_tests() -> list[TestCase]:
    return [
        # Area A4 (7 tests)
        TestCase(
            id="T1_A4_01_emit_lib_without_main",
            tier=1,
            area="A4",
            features=("F14",),
            title="--emit-lib compiles a library without fn main() into .o and .a",
            fn=_t1_a4_01_emit_lib_without_main,
        ),
        TestCase(
            id="T1_A4_02_zc_check_single_file_and_project",
            tier=1,
            area="A4",
            features=("F21",),
            title="zc check <file.zc> and project `zc check` verify cleanly without binary output",
            fn=_t1_a4_02_zc_check_single_file_and_project,
        ),
        TestCase(
            id="T1_A4_03_zc_build_parity_flags_and_strict_test",
            tier=1,
            area="A4",
            features=("F21",),
            title="zc build parity flags (--diag/--contracts/--ram-budget/--tiny/--no-fusion) and zc test under strict_syntax",
            fn=_t1_a4_03_zc_build_parity_flags_and_strict_test,
        ),
        TestCase(
            id="T1_A4_04_zc_explain_new_codes_and_canonical_type_pretty",
            tier=1,
            area="A4",
            features=("F22",),
            title="zc explain covers E2016/E2050/E2051/E2008/E5205(LDL^T) and Type.pretty() is canonical",
            fn=_t1_a4_04_zc_explain_new_codes_and_canonical_type_pretty,
        ),
        TestCase(
            id="T1_A4_05_zc_fmt_ternary_contracts_and_m2_syntax",
            tier=1,
            area="A4",
            features=("F26",),
            title="zc fmt idempotently formats `c ? a? : b?`, multiline contracts, and M2 syntax",
            fn=_t1_a4_05_zc_fmt_ternary_contracts_and_m2_syntax,
        ),
        TestCase(
            id="T1_A4_06_zc_lsp_new_methods_and_zc_toml",
            tier=1,
            area="A4",
            features=("F26",),
            title="zc lsp supports documentSymbol/references/rename/signatureHelp with zc.toml",
            fn=_t1_a4_06_zc_lsp_new_methods_and_zc_toml,
        ),
        TestCase(
            id="T1_A4_07_diag_ai_json_sarif_schemas",
            tier=1,
            area="A4",
            features=("F22",),
            title="--diag=json, --diag=ai, and --diag=sarif emit valid schemas with exact code/exit",
            fn=_t1_a4_07_diag_ai_json_sarif_schemas,
        ),
        # Area A5 (9 tests)
        TestCase(
            id="T1_A5_01_shim_io_stderr_stdin_and_print_i64",
            tier=1,
            area="A5",
            features=("F23", "F24"),
            title="std/io + Contract §2 stderr/stdin primitives execute with 0 malloc",
            fn=_t1_a5_01_shim_io_stderr_stdin_and_print_i64,
        ),
        TestCase(
            id="T1_A5_02_shim_env_args_envvar_cwd_exit",
            tier=1,
            area="A5",
            features=("F23", "F24"),
            title="std/env + Contract §2 env_get/cwd/exit execute with 0 malloc",
            fn=_t1_a5_02_shim_env_args_envvar_cwd_exit,
        ),
        TestCase(
            id="T1_A5_03_shim_fs_lifecycle_and_file_handle",
            tier=1,
            area="A5",
            features=("F23", "F24"),
            title="std/fs + Contract §2 0-byte write, mkdir, append, rename, File handle, remove",
            fn=_t1_a5_03_shim_fs_lifecycle_and_file_handle,
        ),
        TestCase(
            id="T1_A5_04_string_fmt_sort_and_float_fmt",
            tier=1,
            area="A5",
            features=("F24",),
            title="std/string, std/fmt (incl. f64 float formatting), and std/sort with 0 malloc",
            fn=_t1_a5_04_string_fmt_sort_and_float_fmt,
        ),
        TestCase(
            id="T1_A5_05_json_parse_tape_and_object_lookup",
            tier=1,
            area="A5",
            features=("F24",),
            title="std/json FlatTape parsing, key lookup, and subtree skip with 0 malloc",
            fn=_t1_a5_05_json_parse_tape_and_object_lookup,
        ),
        TestCase(
            id="T1_A5_06_time_monotonic_sleep_wallclock",
            tier=1,
            area="A5",
            features=("F23", "F24"),
            title="std/time monotonic clock + Contract §2 sleep_ns and wall_clock_ns",
            fn=_t1_a5_06_time_monotonic_sleep_wallclock,
        ),
        TestCase(
            id="T1_A5_07_net_udp_ipv4_and_tcp_loopback",
            tier=1,
            area="A5",
            features=("F23", "F24"),
            title="std/net loopback UDP + Contract §2 IPv4 UDP & TCP echo on ephemeral port 0",
            fn=_t1_a5_07_net_udp_ipv4_and_tcp_loopback,
        ),
        TestCase(
            id="T1_A5_08_vmem_swissmap_vvec_tape_and_arena",
            tier=1,
            area="A5",
            features=("F24", "F29"),
            title="std/vmem VmemVec/SwissMap and std/arena lifecycle with 0 malloc",
            fn=_t1_a5_08_vmem_swissmap_vvec_tape_and_arena,
        ),
        TestCase(
            id="T1_A5_09_new_m4_pure_zc_modules_audit",
            tier=1,
            area="A5",
            features=("F24",),
            title="All 7 new M4 pure-ZC modules exist, pass --strict-syntax & fmt --check, 0 malloc",
            fn=_t1_a5_09_new_m4_pure_zc_modules_audit,
        ),
        # Area A6 (7 tests)
        TestCase(
            id="T1_A6_01_gcc13_ai_infer_supercore_and_no_lean_guard",
            tier=1,
            area="A6",
            features=("F15",),
            title="test_ai_infer GCC13 -Werror, test_supercore 3x deterministic, test_compiler_core without lean",
            fn=_t1_a6_01_gcc13_ai_infer_supercore_and_no_lean_guard,
        ),
        TestCase(
            id="T1_A6_02_print_i64_no_printf_peak_rss",
            tier=1,
            area="A6",
            features=("F27",),
            title="zc_std_print_i64 eliminates +128 KiB printf RSS bloat (<= zc_noio + 32 KiB) & 0 malloc",
            fn=_t1_a6_02_print_i64_no_printf_peak_rss,
        ),
        TestCase(
            id="T1_A6_03_emit_lib_selective_shim_bss_and_cc_cmd",
            tier=1,
            area="A6",
            features=("F28",),
            title="--emit-lib .a/.so .bss < 64 KiB and --print-cc-cmd emits selective shim + --as-needed",
            fn=_t1_a6_03_emit_lib_selective_shim_bss_and_cc_cmd,
        ),
        TestCase(
            id="T1_A6_04_zero_malloc_ci_audit_and_multi_stdlib_wrap_trap",
            tier=1,
            area="A6",
            features=("F15", "F27", "F28"),
            title="zc_ci_verify --zero-malloc-audit passes & multi-stdlib ZC binary passes --wrap=malloc",
            fn=_t1_a6_04_zero_malloc_ci_audit_and_multi_stdlib_wrap_trap,
        ),
        TestCase(
            id="T1_A6_05_f29_c11_runtime_tests_and_swissmap_rss",
            tier=1,
            area="A6",
            features=("F29",),
            title="F29 C11 runtime tests (vmem/boot_arena/packed/inplace), carve_aligned, and SwissMap RSS",
            fn=_t1_a6_05_f29_c11_runtime_tests_and_swissmap_rss,
        ),
        TestCase(
            id="T1_A6_06_benchmark_honest_memory_metrics_and_c1_fix",
            tier=1,
            area="A6",
            features=("F30",),
            title="benchmarks/zc_vs_c_vs_rust.py fixes C1 2 MiB prefault and reports honest memory metrics",
            fn=_t1_a6_06_benchmark_honest_memory_metrics_and_c1_fix,
        ),
        TestCase(
            id="T1_A6_07_large_non_main_bss_4x256k_rss_hygiene",
            tier=1,
            area="A6",
            features=("F31",),
            title="4x 256 KiB sequential non-main arrays stay non-cumulative (RSS <= zc_noio + 640 KiB)",
            fn=_t1_a6_07_large_non_main_bss_4x256k_rss_hygiene,
        ),
        # Area A7 (6 tests)
        TestCase(
            id="T1_A7_01_docs_syntax_completeness_and_line_floor",
            tier=1,
            area="A7",
            features=("F32",),
            title="docs/syntax.md has >= 900 lines and covers core + M2 syntax and grammar",
            fn=_t1_a7_01_docs_syntax_completeness_and_line_floor,
        ),
        TestCase(
            id="T1_A7_02_docs_syntax_standalone_snippets_compile",
            tier=1,
            area="A7",
            features=("F32",),
            title="docs/syntax.md has >= 15 standalone ```zc blocks all passing --check-only --strict-syntax",
            fn=_t1_a7_02_docs_syntax_standalone_snippets_compile,
        ),
        TestCase(
            id="T1_A7_03_new_reference_docs_present_and_substantive",
            tier=1,
            area="A7",
            features=("F33",),
            title="docs/{cli,stdlib,diagnostics,memory_and_benchmarks}.md exist and have >= 100 lines each",
            fn=_t1_a7_03_new_reference_docs_present_and_substantive,
        ),
        TestCase(
            id="T1_A7_04_cli_doc_covers_all_21_subcommands_and_exit_codes",
            tier=1,
            area="A7",
            features=("F33",),
            title="docs/cli.md documents all 21 CLI subcommands and exit codes 0-7",
            fn=_t1_a7_04_cli_doc_covers_all_21_subcommands_and_exit_codes,
        ),
        TestCase(
            id="T1_A7_05_specialized_docs_bridge_cldms_ultra_mem_synced",
            tier=1,
            area="A7",
            features=("F34",),
            title="docs/{bridge,cldms,ultra_memory}.md match live Lean theorem counts and v2/v3 features",
            fn=_t1_a7_05_specialized_docs_bridge_cldms_ultra_mem_synced,
        ),
        TestCase(
            id="T1_A7_06_ci_verify_docs_truth_and_examples_strict_fmt",
            tier=1,
            area="A7",
            features=("F34",),
            title="zc_ci_verify --check-docs-truth passes and all examples/*.zc pass strict-syntax & fmt",
            fn=_t1_a7_06_ci_verify_docs_truth_and_examples_strict_fmt,
        ),
    ]
