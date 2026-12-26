"""Tier 2 (Boundary, Corner & Negative Cases):
- Area A2: Control Flow, Pattern Matching & Module Isolation boundaries
- Area A4: CLI, Strict-Syntax, Diagnostics, Formatter & Editor boundaries
- Area A5: Standard Library error/edge/boundary paths
- Area A7: Documentation Hygiene, Anti-Drift & Cross-Reference Integrity
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re

from . import REPO_ROOT
from .harness import (
    E2EFailure,
    E2ESession,
    TestCase,
    assert_any_diag_code,
    assert_diag_code,
    assert_no_python_traceback,
    assert_run_ok,
    check_zc_block_hygiene,
    extract_zc_code_blocks,
    lsp_session_exchange,
    parse_diag_json,
    zc_check,
    zc_cli,
    zc_compile_and_run,
)


# ---------------------------------------------------------------------------
# Area A2 — Control Flow, Pattern Matching & Modules Boundaries (7 tests)
# ---------------------------------------------------------------------------


def _t2_a2_01_switch_litpat_overflow_and_malformed_pattern_e1005(session: E2ESession) -> None:
    src_ovf = """\
fn classify(b: u8) -> i32 {
    switch b {
        300 => 1i32
        _ => 0i32
    }
}

fn main() -> i32 {
    classify(1u8)
}
"""
    r1, p1 = zc_check(session, src_ovf, strict=True, diag="json")
    assert_any_diag_code(
        r1,
        p1,
        ("E2001", "E2002", "E2010"),
        expected_exits=(3,),
        context="F08 LitPat 300 on u8 rejected",
    )

    # Malformed `ident:{` pattern inside switch (parser.py:3340 copy-paste bug)
    src_bad_pat = """\
fn bad_pat(x: i64) -> i32 {
    switch x {
        foo:{ => 1i32
        _ => 0i32
    }
}

fn main() -> i32 {
    bad_pat(1)
}
"""
    r2, p2 = zc_check(session, src_bad_pat, strict=True, diag="json")
    assert_diag_code(r2, p2, "E1005", expected_exit=2, context="F08 malformed `ident:{` switch pattern -> E1005")


def _t2_a2_02_private_symbol_import_rejected_e2009(session: E2ESession) -> None:
    mod_src = """\
fn secret_val() -> i64 {
    99
}

pub fn public_val() -> i64 {
    secret_val()
}
"""
    main_src = """\
import "priv_mod.zc"

fn main() -> i32 {
    x := secret_val()
    i32(x)
}
"""
    res, parsed = zc_check(
        session,
        main_src,
        strict=True,
        diag="json",
        extra_files={"priv_mod.zc": mod_src},
    )
    assert_diag_code(res, parsed, "E2009", expected_exit=3, context="F12 private symbol access -> E2009")


def _t2_a2_03_defer_rejects_escaping_return_and_no_double_run(session: E2ESession) -> None:
    src_bad_ret = """\
fn bad() -> i32 {
    defer {
        return 1i32
    }
    0i32
}

fn main() -> i32 {
    bad()
}
"""
    r1, p1 = zc_check(session, src_bad_ret, strict=True, diag="json")
    assert_no_python_traceback(r1, context="F16 return inside defer rejected")
    if r1.rc == 0:
        raise E2EFailure("F16 `return` inside `defer { ... }` was NOT rejected at compile time!")
    if p1 is None or not p1.get("diagnostics"):
        raise E2EFailure(f"F16 expected structured diagnostic for `return` in `defer`:\n{r1.stderr[:800]}")

    # Nested scopes with `?` error propagation must run each active defer exactly once
    src_nested = """\
struct Hits {
    outer: i64
    inner: i64
}

fn always_err() -> i64 ! i32 {
    Err(-1i32)
}

fn work(h: &Hits) -> i64 ! i32 {
    defer {
        h.outer += 1
    }
    if true {
        defer {
            h.inner += 1
        }
        v := always_err()?
        return Ok(v)
    }
    Ok(0)
}

fn main() -> i32 {
    h := Hits { outer: 0, inner: 0 }
    _ := work(&h)
    cold if h.outer != 1 or h.inner != 1 => return 1i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src_nested, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F16 nested defer on ? runs each defer exactly once")


def _t2_a2_04_qualified_import_unqualified_and_private_rejected(session: E2ESession) -> None:
    mod_src = """\
fn hidden() -> i64 {
    7
}

pub fn visible() -> i64 {
    42
}
"""
    # (a) Unqualified call to symbol from aliased-only import rejected
    src_unqual = """\
import "qmod.zc" as q

fn main() -> i32 {
    x := visible()
    i32(x)
}
"""
    r1, p1 = zc_check(session, src_unqual, strict=True, diag="json", extra_files={"qmod.zc": mod_src})
    assert_any_diag_code(
        r1,
        p1,
        ("E2001", "E2009"),
        expected_exits=(3,),
        context="F17 unqualified access to aliased-only import",
    )

    # (b) Qualified call to private symbol rejected with E2009
    src_priv = """\
import "qmod.zc" as q

fn main() -> i32 {
    x := q.hidden()
    i32(x)
}
"""
    r2, p2 = zc_check(session, src_priv, strict=True, diag="json", extra_files={"qmod.zc": mod_src})
    assert_any_diag_code(
        r2,
        p2,
        ("E2009", "E2001"),
        expected_exits=(3,),
        context="F17 qualified access to private symbol `q.hidden()`",
    )


def _t2_a2_05_for_in_empty_and_open_slice_edge_bounds(session: E2ESession) -> None:
    src = """\
fn main() -> i32 {
    arr := [10, 20, 30, 40]
    empty := arr[2..2]
    count := 0
    for _x in empty {
        count += 1
    }
    cold if count != 0 => return 1i32

    s_all := arr[0..]
    s_end := arr[4..]
    s_zero := arr[..0]
    s_full := arr[..4]
    cold if s_all.len != 4 => return 2i32
    cold if s_end.len != 0 => return 3i32
    cold if s_zero.len != 0 => return 4i32
    cold if s_full.len != 4 => return 5i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, sanitize="ubasan", opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F18 empty slice iteration and edge open ranges")

    # Out-of-bounds open slice `arr[10..]` on 4-element array must fail (compile-time or clean runtime trap)
    src_oob = """\
fn main() -> i32 {
    arr := [10, 20, 30, 40]
    bad := arr[10..]
    i32(bad.len)
}
"""
    cr_oob = zc_compile_and_run(session, src_oob, strict=True, sanitize="ubasan", opt="O2")
    assert_no_python_traceback(cr_oob.compile_res, context="F18 OOB open slice arr[10..]")
    if cr_oob.compile_res.rc == 0:
        if cr_oob.run_res is None or cr_oob.run_res.rc == 0:
            raise E2EFailure(
                "F18 out-of-bounds open slice `arr[10..]` on 4-elem array compiled AND exited 0 without trapping!"
            )


def _t2_a2_06_switch_guarded_arm_non_exhaustive_e2003(session: E2ESession) -> None:
    src = """\
fn guarded_only(x: i64) -> i64 {
    switch x {
        n if n > 0 => n
    }
}

fn main() -> i32 {
    i32(guarded_only(5))
}
"""
    res, parsed = zc_check(session, src, strict=True, diag="json")
    assert_diag_code(res, parsed, "E2003", expected_exit=3, context="F20 guarded arm without fallback -> E2003")


def _t2_a2_07_circular_import_rejected_e1009(session: E2ESession) -> None:
    mod_a = 'import "mod_b.zc"\npub fn fa() -> i32 { 1i32 }\n'
    mod_b = 'import "mod_a.zc"\npub fn fb() -> i32 { 2i32 }\n'
    main_src = 'import "mod_a.zc"\nfn main() -> i32 { fa() }\n'
    res, parsed = zc_check(
        session,
        main_src,
        strict=True,
        diag="json",
        extra_files={"mod_a.zc": mod_a, "mod_b.zc": mod_b},
    )
    assert_diag_code(res, parsed, "E1009", expected_exit=2, context="A2 circular import -> E1009")


# ---------------------------------------------------------------------------
# Area A4 — CLI, Diagnostics, Formatter & Editor Boundaries (7 tests)
# ---------------------------------------------------------------------------


def _t2_a4_01_strict_syntax_enforced_on_imported_module(session: E2ESession) -> None:
    legacy_dep = """\
pub fn dep_fn() -> i64 {
    let x = 42
    x
}
"""
    main_src = """\
import "legacy_dep.zc"

fn main() -> i32 {
    cold if dep_fn() != 42 => return 1i32
    0i32
}
"""
    res, parsed = zc_check(
        session,
        main_src,
        strict=True,
        diag="json",
        extra_files={"legacy_dep.zc": legacy_dep},
    )
    assert_diag_code(
        res,
        parsed,
        "E4002",
        expected_exit=5,
        context="F12 --strict-syntax enforced on imported module",
    )


def _t2_a4_02_missing_main_clean_frontend_diagnostic(session: E2ESession) -> None:
    src = """\
fn helper() -> i32 {
    42i32
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        (td_path / "nomain.zc").write_text(src, encoding="utf-8")
        out_exe = td_path / "nomain_bin"
        res = zc_cli(
            session,
            ["nomain.zc", "--strict-syntax", "--diag", "json", "-o", str(out_exe)],
            cwd=td_path,
        )
        assert_no_python_traceback(res, context="F14 missing fn main binary compile")
        if res.rc == 0:
            raise E2EFailure("F14 compiling mainless file in binary mode unexpectedly succeeded (rc=0)!")
        parsed = parse_diag_json(res.stderr)
        if parsed is None or not parsed.get("diagnostics"):
            raise E2EFailure(f"F14 expected structured frontend diagnostic, got:\n{res.stderr[:800]}")
        codes = [d.get("code") for d in parsed["diagnostics"]]
        msgs = "\n".join(str(d.get("message", "")) for d in parsed["diagnostics"])
        # Must NOT fail via raw GNU ld backend E6003 ("undefined reference to `main'")
        if "E6003" in codes or "undefined reference to" in msgs.lower() or res.rc == 7:
            raise E2EFailure(
                f"F14 missing `fn main` fell through to raw C linker `E6003` (rc={res.rc}) instead of clean frontend error:\n{msgs[:600]}"
            )
        if "main" not in msgs.lower():
            raise E2EFailure(f"F14 frontend diagnostic should mention missing `main`:\n{msgs[:600]}")


def _t2_a4_03_zc_check_error_exit_and_unified_version_banner(session: E2ESession) -> None:
    with session.tempdir() as td:
        td_path = Path(td)
        bad = td_path / "bad.zc"
        bad.write_text("fn main() -> i32 {\n    x: i32 := true\n    x\n}\n", encoding="utf-8")
        r_chk = zc_cli(session, ["check", str(bad), "--strict-syntax", "--diag", "json"], cwd=td_path)
        assert_no_python_traceback(r_chk, context="F21 zc check error exit")
        if r_chk.rc != 3:
            raise E2EFailure(
                f"F21 `zc check` on type error expected semantic exit 3, got rc={r_chk.rc}:\n{r_chk.stderr[:800]}"
            )

        # Compare version across `zc --version`, `zc doctor --json`, and `zc lsp` initialize
        r_ver = zc_cli(session, ["--version"], cwd=td_path)
        m_ver = re.search(r"\b(\d+\.\d+\.\d+)\b", r_ver.stdout)
        if r_ver.rc != 0 or not m_ver:
            raise E2EFailure(f"F21 `zc --version` failed or unparseable: {r_ver.stdout!r}")
        cli_ver = m_ver.group(1)

        r_doc = zc_cli(session, ["doctor", "--json"], cwd=td_path)
        doc_obj = parse_diag_json(r_doc.stdout)
        if r_doc.rc != 0 or not doc_obj:
            raise E2EFailure(f"F21 `zc doctor --json` failed: {r_doc.stdout[:400]}")
        doc_ver_raw = str(doc_obj.get("zc_version") or doc_obj.get("version") or "")
        m_doc = re.search(r"\b(\d+\.\d+\.\d+)\b", doc_ver_raw)
        if not m_doc or m_doc.group(1) != cli_ver:
            raise E2EFailure(
                f"F21 version mismatch: `zc --version`={cli_ver!r} vs `zc doctor --json`={doc_ver_raw!r}"
            )

        _, lsp_msgs, _ = lsp_session_exchange(
            session,
            [
                {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": None, "capabilities": {}}},
                {"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None},
                {"jsonrpc": "2.0", "method": "exit", "params": None},
            ],
            cwd=td_path,
        )
        init_resp = next((m for m in lsp_msgs if m.get("id") == 1), None)
        lsp_ver = (((init_resp or {}).get("result") or {}).get("serverInfo") or {}).get("version", "")
        if lsp_ver != cli_ver:
            raise E2EFailure(
                f"F21 unified version mismatch: `zc --version`={cli_ver!r} vs `zc lsp` serverInfo.version={lsp_ver!r}"
            )


def _t2_a4_04_raw_deref_emits_e2016_not_e2008_and_mono_e2008(session: E2ESession) -> None:
    # 1. raw_read outside `raw {}` MUST emit E2016 (NOT E2008!)
    src_raw = """\
fn main() -> i32 {
    arr := [10u32, 20u32]
    p := raw { as_ptr(arr) }
    v := raw_read(p)
    i32(v)
}
"""
    r_raw, p_raw = zc_check(session, src_raw, strict=True, diag="json")
    assert_diag_code(r_raw, p_raw, "E2016", expected_exit=3, context="F22 raw_read outside raw {} -> E2016")

    # 2. Infinite generic recursion STILL emits E2008 (monomorphization recursion limit ONLY)
    src_mono = """\
struct Wrap[T] {
    val: T
}

fn dive[T](n: i64, x: T) -> i64 {
    if n <= 0 {
        0
    } else {
        dive[Wrap[T]](n - 1, Wrap[T] { val: x })
    }
}

fn main() -> i32 {
    i32(dive[i64](5, 1))
}
"""
    r_mono, p_mono = zc_check(session, src_mono, strict=True, diag="json")
    assert_diag_code(r_mono, p_mono, "E2008", expected_exit=3, context="F22 mono recursion limit -> E2008")


def _t2_a4_05_diag_explain_zero_phantom_and_legacy_syntax(session: E2ESession) -> None:
    with session.tempdir() as td:
        # Unknown code must exit 1
        r_unk = zc_cli(session, ["explain", "E9999"], cwd=td)
        if r_unk.rc != 1:
            raise E2EFailure(f"F22 `zc explain E9999` expected rc=1, got rc={r_unk.rc}")

        r_list = zc_cli(session, ["explain", "--list"], cwd=td)
        if r_list.rc != 0:
            raise E2EFailure(f"F22 `zc explain --list` failed (rc={r_list.rc})")
        codes = sorted(set(re.findall(r"\b[EWN]\d{4}\b", r_list.stdout)))
        if len(codes) < 50:
            raise E2EFailure(f"F22 `zc explain --list` returned too few codes ({len(codes)})")

        # Batch check all codes for phantom/legacy syntax in `diag_explain`
        # Note: E4002 specifically explains legacy->canonical migration so its "bad" section
        # intentionally shows legacy tokens; inspect all OTHER codes strictly for phantom/legacy.
        phantom_pats = (
            ("phantom `#[fast_math]`", re.compile(r"#\[fast_math\]")),
            ("phantom `@virtual`", re.compile(r"@virtual\b")),
            ("phantom `bitpacked struct`", re.compile(r"\bbitpacked\s+struct\b")),
        )
        legacy_pats = (
            ("legacy `mut ` in slice/param", re.compile(r"\bmut\s+[A-Za-z_][A-Za-z0-9_]*\s*(?:\[|:)")),
            ("legacy `<T>` generic", re.compile(r"\b(?:Box|Wrap|Vec|Pair|Slice|MutSlice|Result|Option|VarArray|ptr)<")),
        )
        def _audit_code(code: str) -> list[str]:
            r_one = zc_cli(session, ["explain", code], cwd=td)
            if r_one.rc != 0:
                return [f"{code}: exit rc={r_one.rc}"]
            txt = r_one.stdout
            found: list[str] = []
            for label, pat in phantom_pats:
                if pat.search(txt):
                    found.append(f"{code}: {label}")
            if code != "E4002":
                for label, pat in legacy_pats:
                    if pat.search(txt):
                        found.append(f"{code}: {label}")
            return found

        violations: list[str] = []
        with ThreadPoolExecutor(max_workers=8) as pool:
            for item_list in pool.map(_audit_code, codes):
                violations.extend(item_list)
        if violations:
            raise E2EFailure(
                f"F22 `zc explain` contains {len(violations)} phantom/legacy explanation defect(s):\n"
                + "\n".join(violations[:15])
            )


def _t2_a4_06_strict_syntax_no_duplicate_overlapping_e4002_spans(session: E2ESession) -> None:
    legacy_src = """\
fn bad(x: Option<Slice<i64>>, y: Result<MutSlice<u8>, i32>) -> i32 {
    let mut k = 1
    k
}
"""
    res, parsed = zc_check(session, legacy_src, strict=True, diag="json")
    diags = assert_diag_code(
        res,
        parsed,
        "E4002",
        expected_exit=5,
        context="F26 nested legacy types E4002",
    )
    e4002_spans: list[tuple[int, int, int, int, str]] = []
    for d in diags:
        if d.get("code") != "E4002":
            continue
        sp = d.get("span") or {}
        sl = int(sp.get("start_line", 0))
        sc = int(sp.get("start_col", 0))
        el = int(sp.get("end_line", sl))
        ec = int(sp.get("end_col", sc))
        e4002_spans.append((sl, sc, el, ec, str(d.get("message", ""))))

    # Check for duplicate or overlapping spans on the same line
    e4002_spans.sort()
    overlaps: list[str] = []
    for i in range(len(e4002_spans)):
        sl1, sc1, el1, ec1, msg1 = e4002_spans[i]
        for j in range(i + 1, len(e4002_spans)):
            sl2, sc2, el2, ec2, msg2 = e4002_spans[j]
            if (sl1, sc1, el1, ec1) == (sl2, sc2, el2, ec2):
                overlaps.append(f"duplicate span L{sl1}:{sc1}-{ec1} ({msg1!r} vs {msg2!r})")
            elif sl1 == el1 == sl2 == el2 and sc2 < ec1:
                overlaps.append(
                    f"overlapping spans L{sl1}:{sc1}-{ec1} ({msg1!r}) and L{sl2}:{sc2}-{ec2} ({msg2!r})"
                )
    if overlaps:
        raise E2EFailure(
            f"F26 `--strict-syntax` emitted duplicate/overlapping `E4002` spans:\n" + "\n".join(overlaps)
        )


def _t2_a4_07_vscode_extension_zero_zcmath_and_modern_grammar(session: E2ESession) -> None:
    ext_dir = REPO_ROOT / "editors" / "vscode-zc"
    pkg_txt = (ext_dir / "package.json").read_text(encoding="utf-8")
    readme_txt = (ext_dir / "README.md").read_text(encoding="utf-8")
    if "zcmath" in pkg_txt.lower():
        raise E2EFailure("F26 `editors/vscode-zc/package.json` still contains stale `zcmath` reference")
    if "zcmath" in readme_txt.lower():
        raise E2EFailure("F26 `editors/vscode-zc/README.md` still contains stale `zcmath` reference")

    tm_path = ext_dir / "syntaxes" / "zc.tmLanguage.json"
    tm_txt = tm_path.read_text(encoding="utf-8")
    try:
        json.loads(tm_txt)
    except json.JSONDecodeError as exc:
        raise E2EFailure(f"F26 `zc.tmLanguage.json` is invalid JSON: {exc}") from exc

    missing_tokens = [tok for tok in ("defer", "isize", "flags", "linear") if not re.search(rf"\b{tok}\b", tm_txt)]
    if missing_tokens:
        raise E2EFailure(f"F26 `zc.tmLanguage.json` missing modern canonical token(s): {missing_tokens}")


# ---------------------------------------------------------------------------
# Area A5 — Standard Library Error & Boundary Paths (7 tests)
# ---------------------------------------------------------------------------


def _t2_a5_01_fs_zero_byte_undersized_buf_and_embedded_nul(session: E2ESession) -> None:
    src = """\
import "std/fs"

extern "C" {
    fn zc_std_fs_remove(path: const *u8, path_len: i64) -> i32
    fn zc_std_fs_write_file_bytes(path: const *u8, path_len: i64, data: const *u8, data_len: i64) -> i64
}

fn main() -> i32 {
    // 1. 0-byte file creation via std/fs `fs_write_file`
    empty_path := b"empty_e2e.bin"
    dummy := [0u8; 1]
    w0 := switch fs_write_file(empty_path, dummy[0..0]) {
        Ok(n) => n
        Err(_) => return 1i32
    }
    cold if w0 != 0 => return 2i32
    sz0 := switch fs_file_size(empty_path) {
        Ok(s) => s
        Err(_) => return 3i32
    }
    cold if sz0 != 0u64 => return 4i32
    rb0 := [0u8; 4]
    r0 := switch fs_read_file_into(empty_path, rb0[0..4]) {
        Ok(n) => n
        Err(_) => return 5i32
    }
    cold if r0 != 0 => return 6i32

    // 2. Undersized read buffer -> Err(FS_ERR_RANGE)
    big_path := b"six_bytes.bin"
    _ := switch fs_write_file(big_path, b"123456") {
        Ok(n) => n
        Err(_) => return 7i32
    }
    small := [0u8; 2]
    got_range := switch fs_read_file_into(big_path, small[0..2]) {
        Ok(_) => false
        Err(e) => e == FS_ERR_RANGE
    }
    cold if !got_range => return 8i32

    // 3. Removing nonexistent path -> negative error
    missing := b"definitely_missing_file_xyz.bin"
    cold if zc_std_fs_remove(as_bytes_ptr(missing), missing.len) >= 0i32 => return 9i32

    // 4. Embedded NUL in path rejected with -22 (-EINVAL)
    nul_path := [97u8, 0u8, 98u8]
    rc_nul := zc_std_fs_write_file_bytes(as_bytes_ptr(nul_path[0..3]), 3, as_bytes_ptr(dummy[0..1]), 1)
    cold if rc_nul != -22 => return 10i32

    _ := zc_std_fs_remove(as_bytes_ptr(empty_path), empty_path.len)
    _ := zc_std_fs_remove(as_bytes_ptr(big_path), big_path.len)
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, sanitize="ubasan", opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F23/F24 std/fs 0-byte, undersized buf, missing, embedded NUL")


def _t2_a5_02_json_invalid_unicode_escapes_depth_and_trailing(session: E2ESession) -> None:
    src = r"""import "std/json"

fn expect_err(src: const u8[], expected: i32) -> bool {
    tape := json_tape_new()
    switch json_parse_tape(src, &tape) {
        Ok(_) => false
        Err(e) => e == expected
    }
}

fn main() -> i32 {
    // 1. Invalid \uXXXX hex escapes MUST return JSON_ERR_SYNTAX
    cold if !expect_err(b"\"\\u123G\"", JSON_ERR_SYNTAX) => return 1i32
    cold if !expect_err(b"\"\\uZZZZ\"", JSON_ERR_SYNTAX) => return 2i32
    cold if !expect_err(b"\"\\u12\"", JSON_ERR_SYNTAX) => return 3i32
    cold if !expect_err(b"\"\\u\"", JSON_ERR_SYNTAX) => return 4i32

    // 2. Trailing garbage -> JSON_ERR_TRAILING
    cold if !expect_err(b"123 456", JSON_ERR_TRAILING) => return 5i32

    // 3. Depth 33 (> JSON_MAX_DEPTH=32) -> JSON_ERR_DEPTH
    deep := b"[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]"
    cold if !expect_err(deep, JSON_ERR_DEPTH) => return 6i32

    // 4. Raw unescaped control char (0x07) inside string -> JSON_ERR_SYNTAX
    ctrl := [34u8, 7u8, 34u8]
    cold if !expect_err(ctrl[0..3], JSON_ERR_SYNTAX) => return 7i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, sanitize="ubasan", opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F24 std/json invalid \\uXXXX, depth, trailing, control char")


def _t2_a5_03_string_parse_i64_extremes_and_fmtbuf_overflow(session: E2ESession) -> None:
    src = """\
import "std/string"
import "std/fmt"

fn expect_parse_err(s: const u8[], code: i32) -> bool {
    switch str_parse_i64(s) {
        Ok(_) => false
        Err(e) => e == code
    }
}

fn main() -> i32 {
    cold if !expect_parse_err(b"", STR_ERR_EMPTY) => return 1i32
    cold if !expect_parse_err(b"   ", STR_ERR_EMPTY) => return 2i32
    cold if !expect_parse_err(b"+", STR_ERR_INVALID) => return 3i32
    cold if !expect_parse_err(b"-", STR_ERR_INVALID) => return 4i32
    cold if !expect_parse_err(b"9223372036854775808", STR_ERR_OVERFLOW) => return 5i32
    cold if !expect_parse_err(b"-9223372036854775809", STR_ERR_OVERFLOW) => return 6i32

    vmax := switch str_parse_i64(b"9223372036854775807") {
        Ok(v) => v
        Err(_) => return 7i32
    }
    vmin := switch str_parse_i64(b"-9223372036854775808") {
        Ok(v) => v
        Err(_) => return 8i32
    }
    cold if vmax != 9223372036854775807 => return 9i32
    cold if vmin != (-9223372036854775807 - 1) => return 10i32

    // FmtBuf exact capacity 4096 -> overflow on 4097th byte -> reset clears sticky flag
    fb := fmt_new()
    for _i in 0..4096 {
        cold if !fmt_push_byte(&fb, 'x') => return 11i32
    }
    cold if fmt_len(&fb) != 4096 or fmt_is_overflow(&fb) => return 12i32
    cold if fmt_push_byte(&fb, 'y') => return 13i32
    cold if !fmt_is_overflow(&fb) => return 14i32
    fmt_reset(&fb)
    cold if fmt_len(&fb) != 0 or fmt_is_overflow(&fb) => return 15i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, sanitize="ubasan", opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F24 str_parse_i64 extremes and FmtBuf overflow boundary")


def _t2_a5_04_env_missing_var_and_small_buffers(session: E2ESession) -> None:
    src = """\
import "std/env"

extern "C" {
    fn zc_std_env_get(name: const *u8, name_len: i64, out: *u8, out_cap: i64) -> i64
    fn zc_std_cwd(out: *u8, out_cap: i64) -> i64
}

fn main() -> i32 {
    buf := [0u8; 32]
    // OOB arg indices -> Err(-2)
    e_neg := switch arg_copy(-1i32, buf[0..32]) {
        Ok(_) => 0i32
        Err(e) => e
    }
    e_hi := switch arg_copy(999i32, buf[0..32]) {
        Ok(_) => 0i32
        Err(e) => e
    }
    cold if e_neg != -2i32 or e_hi != -2i32 => return 1i32

    // Undersized arg buffer -> Err(-34)
    tiny := [0u8; 2]
    e_sm := switch arg_copy(1i32, tiny[0..2]) {
        Ok(_) => 0i32
        Err(e) => e
    }
    cold if e_sm != -34i32 => return 2i32

    // Missing env var -> -1
    miss := b"ZC_E2E_DEFINITELY_UNSET_999"
    cold if zc_std_env_get(as_bytes_ptr(miss), miss.len, as_mut_bytes_ptr(buf), 32) != -1 => return 3i32

    // Existing env var with too-small buffer -> -2
    present := b"ZC_E2E_LONG"
    cold if zc_std_env_get(as_bytes_ptr(present), present.len, as_mut_bytes_ptr(tiny), 2) != -2 => return 4i32

    // cwd with 1-byte buffer -> negative error, no overflow
    one := [0u8; 1]
    cold if zc_std_cwd(as_mut_bytes_ptr(one), 1) >= 0 => return 5i32
    0i32
}
"""
    cr = zc_compile_and_run(
        session,
        src,
        strict=True,
        sanitize="ubasan",
        opt="O2",
        run_args=("long_argument_value",),
        env_extra={"ZC_E2E_LONG": "a_very_long_env_value"},
    )
    assert_run_ok(cr, expected_rc=0, context="F23/F24 env missing var & undersized buffers under UBSan+ASan")


def _t2_a5_05_stdin_eof_and_line_buffer_full_ubasan(session: E2ESession) -> None:
    src_eof = """\
extern "C" {
    fn zc_std_stdin_read(buf: *u8, cap: i64) -> i64
    fn zc_std_stdin_read_line(buf: *u8, cap: i64) -> i64
}

fn main() -> i32 {
    buf := [0u8; 16]
    cold if zc_std_stdin_read(as_mut_bytes_ptr(buf), 16) != 0 => return 1i32
    cold if zc_std_stdin_read_line(as_mut_bytes_ptr(buf), 16) != 0 => return 2i32
    0i32
}
"""
    cr1 = zc_compile_and_run(session, src_eof, strict=True, sanitize="ubasan", stdin_bytes=b"")
    assert_run_ok(cr1, expected_rc=0, context="F23 stdin immediate EOF returns 0")

    src_full = """\
extern "C" {
    fn zc_std_stdin_read_line(buf: *u8, cap: i64) -> i64
}

fn main() -> i32 {
    small := [0u8; 8]
    rc := zc_std_stdin_read_line(as_mut_bytes_ptr(small), 8)
    cold if rc != -2 => return 1i32
    0i32
}
"""
    cr2 = zc_compile_and_run(
        session,
        src_full,
        strict=True,
        sanitize="ubasan",
        stdin_bytes=b"0123456789abcdefghijklmnopqrstuvwxyz0123456789\n",
    )
    assert_run_ok(cr2, expected_rc=0, context="F23 stdin_read_line overlong line -> -2 under UBSan+ASan")


def _t2_a5_06_net_timeout_and_invalid_handles(session: E2ESession) -> None:
    src = """\
import "std/net"

extern "C" {
    fn zc_std_tcp_listen_ipv4(ipv4_host_order: u32, port: u16, out_port: *u16) -> i64
    fn zc_std_tcp_accept(listener_handle: i64, timeout_ms: i32) -> i64
    fn zc_std_tcp_read(stream_handle: i64, buf: *u8, cap: i64) -> i64
    fn zc_std_tcp_close(handle: i64) -> i32
    fn zc_std_file_read(handle: i64, buf: *u8, cap: i64) -> i64
    fn zc_std_file_close(handle: i64) -> i32
}

fn main() -> i32 {
    // 1. UDP recv timeout on idle ephemeral socket
    s := switch udp_bind_loopback(0u16) {
        Ok(sock) => sock
        Err(_) => return 1i32
    }
    _ := udp_set_recv_timeout_ms(s, 20u32)
    buf := [0u8; 16]
    timed_out := switch udp_recv(s, buf[0..16]) {
        Ok(_) => false
        Err(e) => e < 0i32
    }
    udp_close(s)
    cold if !timed_out => return 2i32

    // 2. TCP accept timeout on idle listener
    port := [0u16; 1]
    lst := zc_std_tcp_listen_ipv4(0x7F000001u32, 0u16, as_ptr(port))
    cold if lst < 0 => return 3i32
    acc := zc_std_tcp_accept(lst, 20i32)
    _ := zc_std_tcp_close(lst)
    cold if acc >= 0 => return 4i32

    // 3. Invalid handles return negative errors cleanly without crash
    cold if zc_std_tcp_read(-1, as_mut_bytes_ptr(buf), 16) >= 0 => return 5i32
    cold if zc_std_file_read(-1, as_mut_bytes_ptr(buf), 16) >= 0 => return 6i32
    cold if zc_std_file_close(99999) >= 0i32 => return 7i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, sanitize="ubasan", run_timeout=15.0)
    assert_run_ok(cr, expected_rc=0, context="F23/F24 net timeouts & invalid handle boundaries")


def _t2_a5_07_arena_seal_vvec_oob_and_smap_missing(session: E2ESession) -> None:
    src = """\
import "std/arena"
import "std/vmem"

fn main() -> i32 {
    ar := switch arena_reserve(65536u64) {
        Ok(a) => a
        Err(_) => return 1i32
    }
    _ := switch arena_seal(ar) {
        Ok(x) => x
        Err(_) => return 2i32
    }
    // Sealed arena MUST reject further carve_offset & carve_ptr
    rejected_off := switch arena_carve_offset(ar, 64u64, 64u64) {
        Ok(_) => false
        Err(_) => true
    }
    rejected_ptr := switch arena_carve_ptr(ar, 64u64, 64u64) {
        Ok(_) => false
        Err(_) => true
    }
    arena_release(ar)
    cold if !rejected_off or !rejected_ptr => return 3i32

    vv := switch vvec_open(65536u64, 4096u64) {
        Ok(v) => v
        Err(_) => return 4i32
    }
    oob := switch vvec_get_u64(vv, 5u64) {
        Ok(_) => false
        Err(e) => e == -34i32
    }
    vvec_close(vv)
    cold if !oob => return 5i32

    sm := switch smap_open(32u64) {
        Ok(m) => m
        Err(_) => return 6i32
    }
    cold if smap_del(sm, 12345u64) => return 7i32
    smap_close(sm)
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, sanitize="ubasan")
    assert_run_ok(cr, expected_rc=0, context="F24/F29 sealed arena, vvec OOB, smap missing key")


# ---------------------------------------------------------------------------
# Area A7 — Documentation Hygiene, Anti-Drift & Cross-Ref Integrity (6 tests)
# ---------------------------------------------------------------------------


def _t2_a7_01_docs_syntax_and_readme_zero_legacy_or_phantom_tokens(session: E2ESession) -> None:
    violations: list[str] = []
    for rel in ("README.md", "docs/syntax.md"):
        p = REPO_ROOT / rel
        if not p.is_file():
            violations.append(f"{rel}: file missing")
            continue
        blocks = extract_zc_code_blocks(p.read_text(encoding="utf-8"))
        for blk in blocks:
            for v in check_zc_block_hygiene(blk):
                violations.append(f"{rel} {v}")
    if violations:
        raise E2EFailure(
            f"F32/F34 legacy or phantom tokens found in ```zc blocks:\n" + "\n".join(violations[:15])
        )


def _t2_a7_02_docs_syntax_zero_failing_standalone_blocks(session: E2ESession) -> None:
    failures: list[str] = []
    tasks: list[tuple[str, object]] = []
    for rel in ("README.md", "docs/syntax.md"):
        p = REPO_ROOT / rel
        blocks = extract_zc_code_blocks(p.read_text(encoding="utf-8"))
        standalone = [b for b in blocks if b.kind == "STANDALONE"]
        if rel == "README.md" and len(standalone) < 1:
            failures.append("README.md has 0 standalone ```zc blocks")
        for blk in standalone:
            tasks.append((rel, blk))

    def _run_blk(item: tuple[str, object]) -> str | None:
        rel, blk = item
        res, _ = zc_check(
            session,
            blk.code,  # type: ignore[attr-defined]
            filename=f"{Path(rel).stem}_{blk.index}.zc",  # type: ignore[attr-defined]
            strict=True,
            diag="json",
        )
        if res.rc != 0:
            return (
                f"{rel} block#{blk.index}@L{blk.start_line} failed (rc={res.rc}): "  # type: ignore[attr-defined]
                f"{res.stderr.strip()[:160]}"
            )
        return None

    with ThreadPoolExecutor(max_workers=6) as pool:
        for msg in pool.map(_run_blk, tasks):
            if msg is not None:
                failures.append(msg)
    if failures:
        raise E2EFailure(
            f"F32/F34 standalone ```zc doc blocks failed `--check-only --strict-syntax`:\n"
            + "\n".join(failures[:12])
        )


def _t2_a7_03_docs_diagnostics_synced_with_zc_explain_list(session: E2ESession) -> None:
    diag_md = REPO_ROOT / "docs" / "diagnostics.md"
    if not diag_md.is_file():
        raise E2EFailure("F33 `docs/diagnostics.md` missing")
    doc_txt = diag_md.read_text(encoding="utf-8")
    with session.tempdir() as td:
        r_list = zc_cli(session, ["explain", "--list"], cwd=td)
    if r_list.rc != 0:
        raise E2EFailure(f"`zc explain --list` failed (rc={r_list.rc})")
    codes = sorted(set(re.findall(r"\b[EWN]\d{4}\b", r_list.stdout)))
    missing = [c for c in codes if not re.search(rf"\b{c}\b", doc_txt)]
    if missing:
        raise E2EFailure(
            f"F33 `docs/diagnostics.md` missing {len(missing)} code(s) from `zc explain --list`: {missing[:15]}"
        )


def _t2_a7_04_docs_stdlib_lists_all_stdlib_modules(session: E2ESession) -> None:
    stdlib_md = REPO_ROOT / "docs" / "stdlib.md"
    if not stdlib_md.is_file():
        raise E2EFailure("F33 `docs/stdlib.md` missing")
    doc_txt = stdlib_md.read_text(encoding="utf-8")
    on_disk = sorted(p.stem for p in (REPO_ROOT / "stdlib" / "std").glob("*.zc"))
    expected_new = {"math", "mem", "collections", "path", "rand", "hash", "testing"}
    all_required = sorted(set(on_disk) | expected_new)
    missing = [
        m
        for m in all_required
        if not re.search(rf"\b(?:std/)?{re.escape(m)}\b", doc_txt)
    ]
    if missing:
        raise E2EFailure(
            f"F33 `docs/stdlib.md` missing stdlib module(s): {missing}"
        )


def _t2_a7_05_docs_memory_benchmarks_critiques_peak_ram_alone(session: E2ESession) -> None:
    mem_md = REPO_ROOT / "docs" / "memory_and_benchmarks.md"
    if not mem_md.is_file():
        raise E2EFailure("F33 `docs/memory_and_benchmarks.md` missing")
    txt = mem_md.read_text(encoding="utf-8")
    low = txt.lower()
    required = (
        ("ru_maxrss", r"ru_maxrss"),
        ("VmHWM", r"vmhwm"),
        ("USS", r"\buss\b"),
        ("MiB·s / memory-time", r"mib[·*\s\-\.]*s|memory[-\s]+time"),
        ("printf root cause", r"printf"),
        (".bss shim root cause", r"\.bss"),
        ("SwissMap optimization", r"swissmap"),
        ("standalone peak-RAM metric critique", r"alone|misleading|insufficient|single metric"),
    )
    missing = [lbl for lbl, pat in required if not re.search(pat, low)]
    if missing:
        raise E2EFailure(
            f"F33 `docs/memory_and_benchmarks.md` missing required forensic/critique elements: {missing}"
        )


def _t2_a7_06_specialized_docs_zero_stale_claims_and_clean_examples(session: E2ESession) -> None:
    issues: list[str] = []

    bridge_txt = (REPO_ROOT / "docs" / "bridge.md").read_text(encoding="utf-8")
    if "17/17" in bridge_txt or re.search(r"\b17\s+theorems\b", bridge_txt, re.I):
        issues.append("docs/bridge.md still contains stale `17/17` theorem count")

    cldms_txt = (REPO_ROOT / "docs" / "cldms.md").read_text(encoding="utf-8")
    if re.search(r"\baosoa\b", cldms_txt, re.I):
        issues.append("docs/cldms.md still references nonexistent `aosoa`")
    if re.search(r"ZcCldsmAlgebra\.lean[^\n]*\b16\b", cldms_txt):
        issues.append("docs/cldms.md still cites stale `16` theorems for ZcCldsmAlgebra.lean")
    if re.search(r"ZcSubBitCodec\.lean[^\n]*\b13\b", cldms_txt):
        issues.append("docs/cldms.md still cites stale `13` theorems for ZcSubBitCodec.lean")
    if re.search(r"ZcAiInferCert\.lean[^\n]*\b6\b", cldms_txt):
        issues.append("docs/cldms.md still cites stale `6` theorems for ZcAiInferCert.lean")

    ultra_txt = (REPO_ROOT / "docs" / "ultra_memory.md").read_text(encoding="utf-8")
    # Check ultra_memory.md does not show `@virtual` or `bitpacked struct` inside ```zc blocks
    for blk in extract_zc_code_blocks(ultra_txt):
        for v in check_zc_block_hygiene(blk):
            issues.append(f"docs/ultra_memory.md {v}")
    if "mem_budget.py" not in ultra_txt and "mem_budget" not in ultra_txt:
        issues.append("docs/ultra_memory.md does not separate `mem_budget.py` planner from ZC parser syntax")

    # Check examples/*.zc have no legacy `let ` statements or `Slice<` comments
    for ex in sorted((REPO_ROOT / "examples").glob("*.zc")):
        ex_txt = ex.read_text(encoding="utf-8")
        if re.search(r"(?m)^\s*let\s+", ex_txt):
            issues.append(f"examples/{ex.name} still contains legacy `let` statement")
        if "Slice<" in ex_txt or "MutSlice<" in ex_txt:
            issues.append(f"examples/{ex.name} still contains legacy `Slice<`/`MutSlice<` text")

    # Check zero broken relative Markdown file links in README.md and docs/*.md
    md_files = [REPO_ROOT / "README.md", *sorted((REPO_ROOT / "docs").glob("*.md"))]
    link_re = re.compile(r"\[[^\]]+\]\(([^)#\s]+)(?:#[^)]*)?\)")
    for md in md_files:
        txt = md.read_text(encoding="utf-8")
        for m in link_re.finditer(txt):
            target = m.group(1)
            if target.startswith(("http://", "https://", "mailto:", "file://")):
                continue
            resolved = (md.parent / target).resolve()
            if not resolved.exists():
                issues.append(f"{md.relative_to(REPO_ROOT)}: broken relative link `{target}`")

    if issues:
        raise E2EFailure(
            f"F34 documentation/examples anti-drift audit found {len(issues)} issue(s):\n"
            + "\n".join(issues[:15])
        )


def get_tests() -> list[TestCase]:
    return [
        # Area A2 (7 tests)
        TestCase(
            id="T2_A2_01_switch_litpat_overflow_and_malformed_pattern_e1005",
            tier=2,
            area="A2",
            features=("F08",),
            title="switch LitPat overflow (300 on u8) rejected; malformed `ident:{` returns E1005",
            fn=_t2_a2_01_switch_litpat_overflow_and_malformed_pattern_e1005,
        ),
        TestCase(
            id="T2_A2_02_private_symbol_import_rejected_e2009",
            tier=2,
            area="A2",
            features=("F12",),
            title="Accessing private non-pub symbol from imported module rejected with E2009",
            fn=_t2_a2_02_private_symbol_import_rejected_e2009,
        ),
        TestCase(
            id="T2_A2_03_defer_rejects_escaping_return_and_no_double_run",
            tier=2,
            area="A2",
            features=("F16",),
            title="`return` inside defer rejected at compile time; nested ? error runs defers once",
            fn=_t2_a2_03_defer_rejects_escaping_return_and_no_double_run,
        ),
        TestCase(
            id="T2_A2_04_qualified_import_unqualified_and_private_rejected",
            tier=2,
            area="A2",
            features=("F17",),
            title="Unqualified call on aliased-only import and `alias.private()` rejected cleanly",
            fn=_t2_a2_04_qualified_import_unqualified_and_private_rejected,
        ),
        TestCase(
            id="T2_A2_05_for_in_empty_and_open_slice_edge_bounds",
            tier=2,
            area="A2",
            features=("F18",),
            title="Empty slice iteration (0 iters), edge open slices [0..]/[N..]/[..0], and OOB trap",
            fn=_t2_a2_05_for_in_empty_and_open_slice_edge_bounds,
        ),
        TestCase(
            id="T2_A2_06_switch_guarded_arm_non_exhaustive_e2003",
            tier=2,
            area="A2",
            features=("F20",),
            title="Guarded switch arm without unguarded fallback fails exhaustiveness with E2003",
            fn=_t2_a2_06_switch_guarded_arm_non_exhaustive_e2003,
        ),
        TestCase(
            id="T2_A2_07_circular_import_rejected_e1009",
            tier=2,
            area="A2",
            features=("F12",),
            title="Circular module imports rejected cleanly with E1009",
            fn=_t2_a2_07_circular_import_rejected_e1009,
        ),
        # Area A4 (7 tests)
        TestCase(
            id="T2_A4_01_strict_syntax_enforced_on_imported_module",
            tier=2,
            area="A4",
            features=("F12",),
            title="--strict-syntax rejects legacy `let` inside an imported `.zc` dependency (E4002)",
            fn=_t2_a4_01_strict_syntax_enforced_on_imported_module,
        ),
        TestCase(
            id="T2_A4_02_missing_main_clean_frontend_diagnostic",
            tier=2,
            area="A4",
            features=("F14",),
            title="Missing `fn main` in binary mode emits clean frontend diagnostic (not raw GNU ld E6003)",
            fn=_t2_a4_02_missing_main_clean_frontend_diagnostic,
        ),
        TestCase(
            id="T2_A4_03_zc_check_error_exit_and_unified_version_banner",
            tier=2,
            area="A4",
            features=("F21",),
            title="`zc check` preserves semantic exit code & version matches across --version, doctor, lsp",
            fn=_t2_a4_03_zc_check_error_exit_and_unified_version_banner,
        ),
        TestCase(
            id="T2_A4_04_raw_deref_emits_e2016_not_e2008_and_mono_e2008",
            tier=2,
            area="A4",
            features=("F22",),
            title="Raw pointer read outside `raw {}` emits E2016 (not E2008); mono overflow emits E2008",
            fn=_t2_a4_04_raw_deref_emits_e2016_not_e2008_and_mono_e2008,
        ),
        TestCase(
            id="T2_A4_05_diag_explain_zero_phantom_and_legacy_syntax",
            tier=2,
            area="A4",
            features=("F22",),
            title="`zc explain` scan has 0 phantom (#[fast_math]/@virtual) or legacy (<T>/mut) examples; unknown exits 1",
            fn=_t2_a4_05_diag_explain_zero_phantom_and_legacy_syntax,
        ),
        TestCase(
            id="T2_A4_06_strict_syntax_no_duplicate_overlapping_e4002_spans",
            tier=2,
            area="A4",
            features=("F26",),
            title="--strict-syntax on nested legacy types emits zero duplicate/overlapping E4002 spans",
            fn=_t2_a4_06_strict_syntax_no_duplicate_overlapping_e4002_spans,
        ),
        TestCase(
            id="T2_A4_07_vscode_extension_zero_zcmath_and_modern_grammar",
            tier=2,
            area="A4",
            features=("F26",),
            title="editors/vscode-zc has 0 stale `zcmath` refs and grammar includes defer/isize/flags/linear",
            fn=_t2_a4_07_vscode_extension_zero_zcmath_and_modern_grammar,
        ),
        # Area A5 (7 tests)
        TestCase(
            id="T2_A5_01_fs_zero_byte_undersized_buf_and_embedded_nul",
            tier=2,
            area="A5",
            features=("F23", "F24"),
            title="std/fs 0-byte write, undersized read FS_ERR_RANGE, missing remove, embedded NUL -EINVAL",
            fn=_t2_a5_01_fs_zero_byte_undersized_buf_and_embedded_nul,
        ),
        TestCase(
            id="T2_A5_02_json_invalid_unicode_escapes_depth_and_trailing",
            tier=2,
            area="A5",
            features=("F24",),
            title="std/json rejects invalid \\uXXXX escapes, depth > 32, trailing tokens, and raw control chars",
            fn=_t2_a5_02_json_invalid_unicode_escapes_depth_and_trailing,
        ),
        TestCase(
            id="T2_A5_03_string_parse_i64_extremes_and_fmtbuf_overflow",
            tier=2,
            area="A5",
            features=("F24",),
            title="str_parse_i64 INT64_MIN/MAX/overflow/empty and FmtBuf 4096-byte sticky overflow & reset",
            fn=_t2_a5_03_string_parse_i64_extremes_and_fmtbuf_overflow,
        ),
        TestCase(
            id="T2_A5_04_env_missing_var_and_small_buffers",
            tier=2,
            area="A5",
            features=("F23", "F24"),
            title="arg_copy OOB/small buf, env_get missing(-1)/small(-2), and cwd 1-byte cap under UBSan+ASan",
            fn=_t2_a5_04_env_missing_var_and_small_buffers,
        ),
        TestCase(
            id="T2_A5_05_stdin_eof_and_line_buffer_full_ubasan",
            tier=2,
            area="A5",
            features=("F23",),
            title="stdin immediate EOF returns 0 and overlong line returns -2 without overrun under UBSan+ASan",
            fn=_t2_a5_05_stdin_eof_and_line_buffer_full_ubasan,
        ),
        TestCase(
            id="T2_A5_06_net_timeout_and_invalid_handles",
            tier=2,
            area="A5",
            features=("F23", "F24"),
            title="UDP recv timeout, TCP accept timeout, and invalid file/socket handles return negative errors",
            fn=_t2_a5_06_net_timeout_and_invalid_handles,
        ),
        TestCase(
            id="T2_A5_07_arena_seal_vvec_oob_and_smap_missing",
            tier=2,
            area="A5",
            features=("F24", "F29"),
            title="Sealed BootArena rejects carving, VmemVec OOB returns -34, SwissMap del missing returns false",
            fn=_t2_a5_07_arena_seal_vvec_oob_and_smap_missing,
        ),
        # Area A7 (6 tests)
        TestCase(
            id="T2_A7_01_docs_syntax_and_readme_zero_legacy_or_phantom_tokens",
            tier=2,
            area="A7",
            features=("F32", "F34"),
            title="Zero legacy tokens or phantom syntax (@virtual/bitpacked/aosoa/#[fast_math]) in README & syntax.md",
            fn=_t2_a7_01_docs_syntax_and_readme_zero_legacy_or_phantom_tokens,
        ),
        TestCase(
            id="T2_A7_02_docs_syntax_zero_failing_standalone_blocks",
            tier=2,
            area="A7",
            features=("F32",),
            title="Zero failing standalone ```zc blocks in docs/syntax.md and README.md",
            fn=_t2_a7_02_docs_syntax_zero_failing_standalone_blocks,
        ),
        TestCase(
            id="T2_A7_03_docs_diagnostics_synced_with_zc_explain_list",
            tier=2,
            area="A7",
            features=("F33",),
            title="Every diagnostic code in `zc explain --list` is documented in docs/diagnostics.md",
            fn=_t2_a7_03_docs_diagnostics_synced_with_zc_explain_list,
        ),
        TestCase(
            id="T2_A7_04_docs_stdlib_lists_all_stdlib_modules",
            tier=2,
            area="A7",
            features=("F33",),
            title="Every stdlib/std/*.zc module (incl. 7 new M4 modules) is documented in docs/stdlib.md",
            fn=_t2_a7_04_docs_stdlib_lists_all_stdlib_modules,
        ),
        TestCase(
            id="T2_A7_05_docs_memory_benchmarks_critiques_peak_ram_alone",
            tier=2,
            area="A7",
            features=("F33",),
            title="docs/memory_and_benchmarks.md documents root causes, MiB·s, and critiques standalone peak-RAM",
            fn=_t2_a7_05_docs_memory_benchmarks_critiques_peak_ram_alone,
        ),
        TestCase(
            id="T2_A7_06_specialized_docs_zero_stale_claims_and_clean_examples",
            tier=2,
            area="A7",
            features=("F34",),
            title="Zero stale 17/17, aosoa, 16/13/6, legacy example let/Slice<, or broken relative Markdown links",
            fn=_t2_a7_06_specialized_docs_zero_stale_claims_and_clean_examples,
        ),
    ]
