"""End-to-end test suite for `zclang.formatter`, `zclang.lsp_server`, and `editors/vscode-zc`.

Runs:
  1. Canonical formatter tests across ALL `examples/01..11*.zc`, ALL `stdlib/std/*.zc`,
     synthetic messy ZC 1.0/2.0 edge cases (comments, strings, chars, operators, layouts),
     and `format_files(paths, check=...)`.
  2. VS Code extension schema & grammar validation (`editors/vscode-zc/*`).
  3. Real subprocess stdio JSON-RPC 2.0 LSP server tests (`python3 -B -m zclang.lsp_server`):
     - `initialize` / `initialized` / `shutdown` / `exit` (`rc == 0`)
     - `didOpen` / `didChange` / `didSave` / `didClose` -> live `publishDiagnostics`
     - `inlayHint` ("Rayons X": AARA optimality & byte bound, BCE checks, VarArray storage classes)
     - `hover` (`AutoCompact` 16B, `WireHdr` 6B/48b, `CAbiLayout` 24B, `soa struct`, `fn`, locals)
     - `definition` (same-file UFCS `push_slot`, struct def, and cross-file `import` def)
     - `completion` (UFCS dot completion `ring.` -> fields + `(UFCS fn)`, mid-edit fallback, general)
     - `formatting` (full-document LSP `TextEdit`)
     - Live `E5001` AARA error with fix hint, `W4001` `PackedCompact` warning, and broken-syntax recovery.
"""

from __future__ import annotations

import ast as py_ast
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.buildsys import build_project, load_manifest
from zclang.driver import build_cc_command, compile_source
from zclang.errors import ZcError
from zclang.formatter import format_files, format_source
from zclang.lsp_server import (
    ZcLspServer,
    analyze_document,
    compute_code_actions,
    compute_completion,
    compute_definition,
    compute_formatting,
    compute_hover,
    compute_inlay_hints,
    path_to_uri,
    read_message,
    write_message,
)
from zclang.parser import parse_source
from zclang.strict_syntax import StrictFix, check_strict_syntax, find_legacy_syntax


# ---------------------------------------------------------------------------
# 1. Formatter Tests
# ---------------------------------------------------------------------------


def _extract_comments(src: str) -> List[str]:
    """Extract all `// ...` and `/* ... */` comments outside strings/chars."""
    comments: List[str] = []
    n = len(src)
    i = 0
    while i < n:
        ch = src[i]
        if ch == '"':
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                i += 1
            continue
        if (ch == "b" and i + 1 < n and src[i + 1] == "'") or ch == "'":
            if ch == "b":
                i += 1
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if src[i] == "'":
                    i += 1
                    break
                i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            start = i
            while i < n and src[i] != "\n":
                i += 1
            comments.append(src[start:i].rstrip())
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            start = i
            i += 2
            depth = 1
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "*":
                    depth += 1
                    i += 2
                elif src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            comments.append(src[start:i])
            continue
        i += 1
    return comments


def test_formatter_all_examples_and_stdlib() -> None:
    examples = sorted((REPO_ROOT / "examples").glob("*.zc"))
    stdlib_files = sorted((REPO_ROOT / "stdlib" / "std").glob("*.zc"))
    assert len(examples) >= 11, f"expected >= 11 example files, found {len(examples)}"
    assert len(stdlib_files) >= 5, f"expected >= 5 stdlib files, found {len(stdlib_files)}"

    for path in examples + stdlib_files:
        original = path.read_text(encoding="utf-8")
        fmt1 = format_source(original, filename=str(path))
        fmt2 = format_source(fmt1, filename=str(path))

        # 1. Strict idempotence
        assert fmt1 == fmt2, f"formatter is not idempotent on {path.name}"

        # 2. Single trailing newline and zero trailing spaces on any line
        assert fmt1.endswith("\n") and not fmt1.endswith("\n\n"), (
            f"bad trailing newline on {path.name}"
        )
        for lineno, line in enumerate(fmt1.splitlines(), start=1):
            assert line == line.rstrip(" \t"), (
                f"trailing whitespace in formatted {path.name}:{lineno}"
            )
        assert "\n\n\n" not in fmt1, f"excessive blank lines remain in {path.name}"

        # 3. Comment preservation
        orig_comments = _extract_comments(original)
        fmt_comments = _extract_comments(fmt1)
        assert orig_comments == fmt_comments, (
            f"comment mismatch in {path.name}: {len(orig_comments)} vs {len(fmt_comments)}"
        )

        # 4. Formatted output still parses cleanly via `zclang.parser.parse_source`
        parse_source(fmt1, filename=str(path))

    print(f"[PASS] formatter idempotence + parse + comment preservation on {len(examples) + len(stdlib_files)} repo .zc files")


def test_formatter_messy_zc_edge_cases() -> None:
    messy = (
        "\r\n\r\n"
        "// Leading comment   \r\n"
        "/* outer /* nested */ block comment */\r\n"
        "packed struct WireHdr{version:u2\r\n"
        "flags:u6\r\n"
        "seq:u32}\r\n"
        "\r\n\r\n\r\n\r\n"
        "soa struct Body{\r\n"
        "x:f32\r\n"
        "y:f32\r\n"
        "}\r\n"
        "extern struct CAbi{a:u8\r\nb:u64}\r\n"
        "fn messy_fn(p:*u8,q:const *u8,wire:const u8[])->WireHdr!i32{\r\n"
        "    cold if wire.len<6=>return Err(-22)  // inline comment   \r\n"
        "    hot if wire[0]!=0u8 and wire[1]<=255u8{\r\n"
        "        s:=\"keep // /* := { } intact\"\r\n"
        "        ch:=b'\\n'\r\n"
        "        c2:='a'\r\n"
        "        x:=-42i7\r\n"
        "        y:=10u8+%1u8+|2u8\r\n"
        "        opt:?u32:=none\r\n"
        "        val:=opt??999u32\r\n"
        "        picked:=(val>10u32)?100u32:200u32\r\n"
        "        ch_p:=pipe i64[32]\r\n"
        "        for i in 0..8{\r\n"
        "            if i==2=>next\r\n"
        "        }\r\n"
        "        rv:=raw{as_ptr(wire)}\r\n"
        "        return Ok(WireHdr{version:3u2,flags:0u6,seq:picked})\r\n"
        "    }\r\n"
        "    Err(-74)\r\n"
        "}\r\n\r\n\r\n"
    )
    fmt1 = format_source(messy, filename="<messy>")
    fmt2 = format_source(fmt1, filename="<messy>")
    assert fmt1 == fmt2, "messy edge-case formatter not idempotent"
    assert "\r" not in fmt1
    assert "\n\n\n" not in fmt1
    assert "// Leading comment" in fmt1
    assert "/* outer /* nested */ block comment */" in fmt1
    assert '"keep // /* := { } intact"' in fmt1
    assert "b'\\n'" in fmt1
    assert "'a'" in fmt1
    assert "Err(-22)" in fmt1
    assert "x := -42i7" in fmt1
    assert "y := 10u8 +% 1u8 +| 2u8" in fmt1
    assert "opt: ?u32 := none" in fmt1
    assert "val := opt ?? 999u32" in fmt1
    assert "picked := (val > 10u32) ? 100u32 : 200u32" in fmt1
    assert "-> WireHdr ! i32 {" in fmt1
    assert "p: *u8, q: const *u8" in fmt1
    assert "for i in 0..8 {" in fmt1
    assert "cold if wire.len < 6 => return Err(-22) // inline comment" in fmt1
    assert "pipe i64[32]" in fmt1
    assert "raw { as_ptr(wire) }" in fmt1
    parse_source(fmt1, filename="<messy>")

    # Test inline block comments before unary/type operators, user-defined generics,
    # comparisons vs generics, and multi-opener indentation (`Ok(FrameHeader { ... })`).
    adv_cases = [
        (
            "fn f() -> i64 {\n    return /* neg */ -1\n}\n",
            "fn f() -> i64 {\n    return /* neg */ -1\n}\n",
        ),
        (
            "fn f(p: /* ptr */ *u8, x: /* opt */ ?i32) -> i64 {\n    0\n}\n",
            "fn f(p: /* ptr */ *u8, x: /* opt */ ?i32) -> i64 {\n    0\n}\n",
        ),
        (
            "fn unwrap(b: Box<Pair<i32, u8>>) -> Box<u8> {\n    Box { val: 0u8 }\n}\n",
            "fn unwrap(b: Box<Pair<i32, u8>>) -> Box<u8> {\n    Box { val: 0u8 }\n}\n",
        ),
        (
            "fn cmp(H: i64, W: i64, A: i64, B: i64) -> i64 {\n    _ := foo(H < W, A > B)\n    _ := foo(Width < Height, Area > Limit)\n    0\n}\n",
            "fn cmp(H: i64, W: i64, A: i64, B: i64) -> i64 {\n    _ := foo(H < W, A > B)\n    _ := foo(Width < Height, Area > Limit)\n    0\n}\n",
        ),
        (
            "fn multi_open() -> i32 {\n    Ok(FrameHeader {\n        magic: 1,\n        seq: 2,\n    })\n    0i32\n}\n",
            "fn multi_open() -> i32 {\n    Ok(FrameHeader {\n        magic: 1,\n        seq: 2,\n    })\n    0i32\n}\n",
        ),
    ]
    for src, expected_out in adv_cases:
        out1 = format_source(src)
        assert out1 == expected_out, f"unexpected formatting:\nGOT:\n{out1!r}\nEXP:\n{expected_out!r}"
        assert format_source(out1) == out1

    # Verify `examples/08_v45_ergonomics_udp_fbip.zc` preserves 4-space indent inside `Ok(FrameHeader {`
    ex08 = (REPO_ROOT / "examples" / "08_v45_ergonomics_udp_fbip.zc").read_text(encoding="utf-8")
    assert format_source(ex08) == ex08, "examples/08 should stay canonically formatted without double-indent"

    # Test empty / whitespace-only inputs
    assert format_source("") == ""
    assert format_source("   \n\t\r\n  ") == ""

    # Test `format_files(paths, check=True/False)`
    with tempfile.TemporaryDirectory(prefix="zc_fmt_test_") as td:
        f = Path(td) / "sample.zc"
        f.write_text("fn main()->i32{\n    x:=1+2\n    0i32\n}\n", encoding="utf-8")
        assert format_files([f], check=True) == 1
        assert format_files([f], check=False) == 0
        assert format_files([f], check=True) == 0
        expected = "fn main() -> i32 {\n    x := 1 + 2\n    0i32\n}\n"
        assert f.read_text(encoding="utf-8") == expected

    print("[PASS] formatter synthetic edge cases + format_files(--check / write)")


# ---------------------------------------------------------------------------
# 2. VS Code Extension Validation
# ---------------------------------------------------------------------------


def test_vscode_extension_files() -> None:
    ext_dir = REPO_ROOT / "editors" / "vscode-zc"
    pkg = json.loads((ext_dir / "package.json").read_text(encoding="utf-8"))
    lang_cfg = json.loads((ext_dir / "language-configuration.json").read_text(encoding="utf-8"))
    grammar = json.loads((ext_dir / "syntaxes" / "zc.tmLanguage.json").read_text(encoding="utf-8"))
    ext_js = (ext_dir / "extension.js").read_text(encoding="utf-8")
    readme = (ext_dir / "README.md").read_text(encoding="utf-8")

    assert "onLanguage:zc" in pkg["activationEvents"]
    assert pkg["contributes"]["languages"][0]["id"] == "zc"
    assert ".zc" in pkg["contributes"]["languages"][0]["extensions"]
    props = pkg["contributes"]["configuration"]["properties"]
    assert "zc.serverPath" in props and "zc.pythonPath" in props

    assert lang_cfg["comments"]["lineComment"] == "//"
    assert lang_cfg["comments"]["blockComment"] == ["/*", "*/"]

    assert grammar["scopeName"] == "source.zc"
    gram_text = json.dumps(grammar)
    for kw in ("packed", "soa", "extern", "cold", "hot", "switch", "comptime", "cimport", "pipe", "raw", "u8x32", "f32x8"):
        assert kw in gram_text, f"missing keyword `{kw}` in TextMate grammar"

    # Verify TextMate rule ordering & nested block-comment isolation
    top_includes = [p.get("include") for p in grammar["patterns"]]
    assert top_includes.index("#function_defs") < top_includes.index("#keywords"), (
        f"#function_defs must precede #keywords in TextMate grammar: {top_includes}"
    )
    assert top_includes.index("#constants") < top_includes.index("#types"), (
        f"#constants must precede #types so Some/None/Ok/Err/MAX_SLOTS aren't shadowed: {top_includes}"
    )
    bc_includes = [p.get("include") for p in grammar["repository"]["block_comment"]["patterns"]]
    assert bc_includes == ["#block_comment"], (
        f"block_comment must only recurse into #block_comment (not #comments with //): {bc_includes}"
    )
    fn_call_re = re.compile(grammar["repository"]["function_calls"]["patterns"][0]["match"])
    assert fn_call_re.search("foo(1)") is not None
    assert fn_call_re.search("copy_bytes[16](dst, src)") is not None
    assert fn_call_re.search("slots[idx]") is None, "array indexing `slots[idx]` must not match function_calls"

    assert "zclang.lsp_server" in ext_js
    assert "textDocument/inlayHint" in ext_js
    assert "textDocument/formatting" in ext_js
    assert "this.pending" in ext_js and "entry.reject(err)" in ext_js
    assert "zc.serverPath" in readme

    print("[PASS] editors/vscode-zc manifest, language config, TextMate grammar, extension.js, README.md")


# ---------------------------------------------------------------------------
# 3. Real Subprocess Stdio JSON-RPC 2.0 LSP Server E2E Suite
# ---------------------------------------------------------------------------


class _LspTestClient:
    """Drives a real `python3 -B -m zclang.lsp_server` subprocess over stdio pipes."""

    def __init__(self) -> None:
        self.proc = subprocess.Popen(
            [sys.executable, "-B", "-m", "zclang.lsp_server"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            cwd=str(REPO_ROOT),
        )
        self._next_id = 1
        self.notifications: List[Dict[str, Any]] = []

    def send_request(self, method: str, params: Any) -> Dict[str, Any]:
        assert self.proc.stdin is not None and self.proc.stdout is not None
        req_id = self._next_id
        self._next_id += 1
        write_message(
            self.proc.stdin,
            {"jsonrpc": "2.0", "id": req_id, "method": method, "params": params},
        )
        while True:
            msg = read_message(self.proc.stdout)
            assert msg is not None, f"LSP server closed stdout unexpectedly while waiting for `{method}`"
            if "id" in msg and msg["id"] == req_id:
                return msg
            self.notifications.append(msg)

    def send_notification(self, method: str, params: Any) -> None:
        assert self.proc.stdin is not None
        write_message(
            self.proc.stdin,
            {"jsonrpc": "2.0", "method": method, "params": params},
        )

    def wait_for_diagnostics(self, uri: str) -> List[Dict[str, Any]]:
        assert self.proc.stdout is not None
        for idx, n in enumerate(self.notifications):
            if n.get("method") == "textDocument/publishDiagnostics" and (n.get("params") or {}).get("uri") == uri:
                self.notifications.pop(idx)
                return n["params"]["diagnostics"]
        while True:
            msg = read_message(self.proc.stdout)
            assert msg is not None, f"LSP server closed stdout before publishDiagnostics for {uri}"
            if msg.get("method") == "textDocument/publishDiagnostics" and (msg.get("params") or {}).get("uri") == uri:
                return msg["params"]["diagnostics"]
            self.notifications.append(msg)

    def shutdown_and_exit(self) -> int:
        resp = self.send_request("shutdown", None)
        assert resp.get("result") is None, f"expected null shutdown result, got {resp}"
        self.send_notification("exit", None)
        rc = self.proc.wait(timeout=10)
        stderr_out = self.proc.stderr.read().decode("utf-8", errors="replace") if self.proc.stderr else ""
        assert rc == 0, f"LSP server exited with rc={rc}, stderr={stderr_out}"
        return rc


_SAMPLE_VALID_ZC = """\
struct AutoCompact {
    tag: u8
    ts_ns: u64
    flags: u8
}

extern struct CAbiLayout {
    tag: u8
    ts_ns: u64
    flags: u8
}

packed struct WireHdr {
    version: u2
    flags: u6
    channel: u4
    prio: u4
    seq: u32
}

soa struct Body {
    x: f32
    y: f32
}

struct RingArq {
    slots: u32[64]
    head: u6
    count: u32
}

fn push_slot(mut r: RingArq, seq: u32) {
    r.slots[r.head] = seq
    r.head = r.head +% 1u6
    r.count = r.count +| 1u32
}

fn demo_storage() -> i64 {
    buf := u8[..64]
    buf.push(7u8)

    #[storage(ring)]
    q := u32[..8]
    q.push(10u32)

    a := u64[..16]
    b := u64[..16]
    a.push(1u64)
    b.push(2u64)
    s_a := i64(a[0])
    b.push(3u64)
    s_b := i64(b[0] + b[1])
    i64(buf[0]) + i64(q[0]) + s_a + s_b
}

fn main() -> i32 {
    ring := RingArq { slots: [0u32; 64], head: 0u6, count: 0u32 }
    ring.push_slot(42u32)
    cold if sizeof(AutoCompact) != 16u64 => return 1i32
    cold if sizeof(CAbiLayout) != 24u64 => return 2i32
    cold if sizeof(WireHdr) != 6u64 => return 3i32
    _ := demo_storage()
    0i32
}
"""


def _find_pos(text: str, needle: str, occurrence: int = 0) -> Tuple[int, int]:
    """Return 0-based `(line, col)` of the start of `needle` in `text`."""
    idx = -1
    start = 0
    for _ in range(occurrence + 1):
        idx = text.find(needle, start)
        assert idx != -1, f"needle {needle!r} (occ={occurrence}) not found"
        start = idx + 1
    prefix = text[:idx]
    line = prefix.count("\n")
    col = len(prefix) - (prefix.rfind("\n") + 1)
    return line, col


def test_lsp_server_e2e() -> None:
    client = _LspTestClient()
    with tempfile.TemporaryDirectory(prefix="zc_lsp_e2e_") as td:
        tmp_dir = Path(td)
        main_file = tmp_dir / "main_sample.zc"
        main_file.write_text(_SAMPLE_VALID_ZC, encoding="utf-8")
        uri = main_file.resolve().as_uri()

        # 1. initialize + initialized
        init_resp = client.send_request(
            "initialize",
            {"processId": 1, "rootUri": tmp_dir.resolve().as_uri(), "capabilities": {}},
        )
        caps = init_resp["result"]["capabilities"]
        assert caps["inlayHintProvider"] is True
        assert caps["hoverProvider"] is True
        assert caps["definitionProvider"] is True
        assert caps["documentFormattingProvider"] is True
        assert "." in caps["completionProvider"]["triggerCharacters"]
        client.send_notification("initialized", {})

        # 2. didOpen valid ZC 1.0 document -> 0 error diagnostics
        client.send_notification(
            "textDocument/didOpen",
            {
                "textDocument": {
                    "uri": uri,
                    "languageId": "zc",
                    "version": 1,
                    "text": _SAMPLE_VALID_ZC,
                }
            },
        )
        diags = client.wait_for_diagnostics(uri)
        errors = [d for d in diags if d["severity"] == 1]
        assert errors == [], f"expected 0 error diagnostics on valid ZC doc, got {errors}"

        # 3. textDocument/inlayHint ("Rayons X": AARA + BCE + storage)
        hint_resp = client.send_request(
            "textDocument/inlayHint",
            {
                "textDocument": {"uri": uri},
                "range": {
                    "start": {"line": 0, "character": 0},
                    "end": {"line": len(_SAMPLE_VALID_ZC.splitlines()), "character": 0},
                },
            },
        )
        hints = hint_resp["result"]
        labels = [h["label"] for h in hints]
        assert any("AARA: OPTIMAL" in lb and "BCE:" in lb for lb in labels), (
            f"missing AARA/BCE inlay hint in {labels}"
        )
        assert any("storage: LIFO" in lb for lb in labels), (
            f"missing LIFO storage hint in {labels}"
        )
        assert any("storage: Ring" in lb for lb in labels), (
            f"missing Ring storage hint in {labels}"
        )
        assert any("storage: Bipolar" in lb for lb in labels), (
            f"missing Bipolar storage hint in {labels}"
        )

        # 4. textDocument/hover on structs, fn, and local variables
        for struct_name, expected_tokens in (
            ("AutoCompact", ("16", "auto")),
            ("WireHdr", ("6", "48", "packed")),
            ("CAbiLayout", ("24", "C-ABI")),
            ("Body", ("soa", "128")),
        ):
            ln, col = _find_pos(_SAMPLE_VALID_ZC, struct_name)
            hresp = client.send_request(
                "textDocument/hover",
                {"textDocument": {"uri": uri}, "position": {"line": ln, "character": col + 1}},
            )
            val = hresp["result"]["contents"]["value"]
            for tok in expected_tokens:
                assert tok in val, f"hover on {struct_name} missing {tok!r}: {val}"

        # Hover on `push_slot` fn
        ln, col = _find_pos(_SAMPLE_VALID_ZC, "push_slot", occurrence=0)
        h_fn = client.send_request(
            "textDocument/hover",
            {"textDocument": {"uri": uri}, "position": {"line": ln, "character": col + 2}},
        )
        fn_md = h_fn["result"]["contents"]["value"]
        assert "fn push_slot" in fn_md and "AARA:" in fn_md, f"unexpected fn hover: {fn_md}"

        # Hover on local `ring` and VarArray local `buf`
        ln_r, col_r = _find_pos(_SAMPLE_VALID_ZC, "ring.push_slot")
        h_ring = client.send_request(
            "textDocument/hover",
            {"textDocument": {"uri": uri}, "position": {"line": ln_r, "character": col_r + 1}},
        )
        assert "RingArq" in h_ring["result"]["contents"]["value"]

        ln_b, col_b = _find_pos(_SAMPLE_VALID_ZC, "buf.push")
        h_buf = client.send_request(
            "textDocument/hover",
            {"textDocument": {"uri": uri}, "position": {"line": ln_b, "character": col_b + 1}},
        )
        buf_md = h_buf["result"]["contents"]["value"]
        assert "VarArray<u8>" in buf_md and "storage: LIFO" in buf_md, f"unexpected buf hover: {buf_md}"

        # 5. textDocument/definition (UFCS call `ring.push_slot` -> `fn push_slot`)
        fn_def_line, _ = _find_pos(_SAMPLE_VALID_ZC, "fn push_slot")
        call_line, call_col = _find_pos(_SAMPLE_VALID_ZC, "ring.push_slot")
        def_resp = client.send_request(
            "textDocument/definition",
            {
                "textDocument": {"uri": uri},
                "position": {"line": call_line, "character": call_col + len("ring.") + 2},
            },
        )
        def_loc = def_resp["result"]
        assert def_loc is not None and def_loc["uri"] == uri
        assert def_loc["range"]["start"]["line"] == fn_def_line, (
            f"expected push_slot def at line {fn_def_line}, got {def_loc}"
        )

        # Cross-file definition across `import`
        helper_file = tmp_dir / "helper_mod.zc"
        helper_file.write_text(
            "pub fn imported_helper(x: i64) -> i64 {\n    x + 1\n}\n",
            encoding="utf-8",
        )
        importer_src = 'import "helper_mod.zc"\n\nfn main() -> i32 {\n    v := imported_helper(41)\n    cold if v != 42 => return 1i32\n    0i32\n}\n'
        importer_file = tmp_dir / "importer.zc"
        importer_file.write_text(importer_src, encoding="utf-8")
        importer_uri = importer_file.resolve().as_uri()
        client.send_notification(
            "textDocument/didOpen",
            {
                "textDocument": {
                    "uri": importer_uri,
                    "languageId": "zc",
                    "version": 1,
                    "text": importer_src,
                }
            },
        )
        imp_diags = client.wait_for_diagnostics(importer_uri)
        assert [d for d in imp_diags if d["severity"] == 1] == [], f"unexpected import diags: {imp_diags}"
        imp_ln, imp_col = _find_pos(importer_src, "imported_helper")
        imp_def = client.send_request(
            "textDocument/definition",
            {"textDocument": {"uri": importer_uri}, "position": {"line": imp_ln, "character": imp_col + 2}},
        )["result"]
        assert imp_def is not None and imp_def["uri"] == helper_file.resolve().as_uri()
        assert imp_def["range"]["start"]["line"] == 0
        client.send_notification("textDocument/didClose", {"textDocument": {"uri": importer_uri}})
        assert client.wait_for_diagnostics(importer_uri) == []

        # 6. textDocument/completion: UFCS dot completion right after `ring.`
        comp_resp = client.send_request(
            "textDocument/completion",
            {
                "textDocument": {"uri": uri},
                "position": {"line": call_line, "character": call_col + len("ring.")},
            },
        )
        comp_items = comp_resp["result"]["items"]
        by_label = {it["label"]: it for it in comp_items}
        assert "slots" in by_label and "head" in by_label and "count" in by_label, (
            f"missing RingArq fields in completion: {list(by_label)}"
        )
        assert "push_slot" in by_label, f"missing UFCS `push_slot` in completion: {list(by_label)}"
        assert "(UFCS fn)" in by_label["push_slot"]["detail"], (
            f"UFCS item missing `(UFCS fn)` detail: {by_label['push_slot']}"
        )

        # General completion (keywords + built-in types + symbols)
        gen_resp = client.send_request(
            "textDocument/completion",
            {"textDocument": {"uri": uri}, "position": {"line": call_line, "character": 0}},
        )
        gen_labels = {it["label"] for it in gen_resp["result"]["items"]}
        for expected_item in ("packed", "soa", "comptime", "u6", "i7", "u8x32", "f32x8", "AutoCompact", "push_slot"):
            assert expected_item in gen_labels, f"missing {expected_item!r} in general completion"

        # 7. textDocument/formatting
        messy_doc = "fn main()->i32{\n  x:=1+2\n  0i32\n}\n"
        client.send_notification(
            "textDocument/didChange",
            {"textDocument": {"uri": uri, "version": 2}, "contentChanges": [{"text": messy_doc}]},
        )
        _ = client.wait_for_diagnostics(uri)
        fmt_edits = client.send_request(
            "textDocument/formatting",
            {"textDocument": {"uri": uri}, "options": {"tabSize": 4, "insertSpaces": True}},
        )["result"]
        assert len(fmt_edits) == 1
        assert fmt_edits[0]["newText"] == "fn main() -> i32 {\n    x := 1 + 2\n    0i32\n}\n"

        # 8. didChange with unbounded AARA loop (`E5001`) -> verify live diagnostic + fix hint
        bad_aara_src = """\
fn unbounded_alloc(flag: bool) -> i64 {
    let mut k: i64 = 0;
    while flag {
        let mut a: VarArray<i64> = vararray<i64>(8);
        push(a, k);
        k = k + 1;
    }
    k
}
"""
        client.send_notification(
            "textDocument/didChange",
            {"textDocument": {"uri": uri, "version": 3}, "contentChanges": [{"text": bad_aara_src}]},
        )
        aara_diags = client.wait_for_diagnostics(uri)
        e5001 = [d for d in aara_diags if d.get("code") == "E5001" and d["severity"] == 1]
        assert len(e5001) >= 1, f"expected E5001 diagnostic, got {aara_diags}"
        assert "hint:" in e5001[0]["message"].lower() or "region" in e5001[0]["message"].lower(), (
            f"expected AARA fix hint in E5001 diagnostic: {e5001[0]}"
        )

        # 9. didChange with W4001 (`PackedCompact` fallback when chi(O(I)) > 16)
        # 17 mutually crossing VarArrays -> K_17 exceeds 16 multi-bipolar colors -> W4001!
        w4001_lines = ["fn packed_fallback() -> i64 {"]
        for idx in range(17):
            w4001_lines.append(f"    v{idx} := u64[..8]")
        for idx in range(17):
            w4001_lines.append(f"    v{idx}.push({idx + 1}u64)")
        w4001_lines.append("    acc := 0u64")
        for idx in range(17):
            w4001_lines.append(f"    acc += v{idx}[0]")
        w4001_lines.append("    i64(acc)")
        w4001_lines.append("}")
        w4001_src = "\n".join(w4001_lines) + "\n"
        client.send_notification(
            "textDocument/didChange",
            {"textDocument": {"uri": uri, "version": 4}, "contentChanges": [{"text": w4001_src}]},
        )
        w4001_diags = client.wait_for_diagnostics(uri)
        w4001 = [d for d in w4001_diags if d.get("code") == "W4001" and d["severity"] == 2]
        assert len(w4001) >= 1, f"expected W4001 warning diagnostic, got {w4001_diags}"
        w4001_hints = client.send_request(
            "textDocument/inlayHint",
            {
                "textDocument": {"uri": uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 60, "character": 0}},
            },
        )["result"]
        assert any("PackedCompact [W4001]" in h["label"] for h in w4001_hints), (
            f"expected `PackedCompact [W4001]` inlay hint in {w4001_hints}"
        )

        # 10. Restore valid doc, then test mid-typing broken syntax + UFCS fallback completion
        client.send_notification(
            "textDocument/didChange",
            {"textDocument": {"uri": uri, "version": 5}, "contentChanges": [{"text": _SAMPLE_VALID_ZC}]},
        )
        _ = client.wait_for_diagnostics(uri)

        broken_typing = _SAMPLE_VALID_ZC.replace("ring.push_slot(42u32)", "ring.")
        client.send_notification(
            "textDocument/didChange",
            {"textDocument": {"uri": uri, "version": 6}, "contentChanges": [{"text": broken_typing}]},
        )
        broken_diags = client.wait_for_diagnostics(uri)
        assert any(d["severity"] == 1 and str(d.get("code", "")).startswith("E1") for d in broken_diags), (
            f"expected E1xxx syntax diagnostic on broken typing, got {broken_diags}"
        )

        # Server stays alive AND still provides UFCS completions after `ring.` via last-good snapshot!
        mid_ln, mid_col = _find_pos(broken_typing, "ring.")
        mid_comp = client.send_request(
            "textDocument/completion",
            {"textDocument": {"uri": uri}, "position": {"line": mid_ln, "character": mid_col + len("ring.")}},
        )["result"]["items"]
        mid_labels = {it["label"]: it for it in mid_comp}
        assert "push_slot" in mid_labels and "(UFCS fn)" in mid_labels["push_slot"]["detail"], (
            f"mid-typing UFCS completion failed: {list(mid_labels)}"
        )

        # 11. E3006 (region escape) & E3007 (slice shrink violation) live diagnostics + UTF-8 Content-Length
        e3006_src = (
            "// Rayons X — vérifier échappement de région λ ≤ 1024\n"
            "fn bad_escape() -> VarArray<i64> {\n"
            "    region {\n"
            "        a := i64[..8]\n"
            "        a.push(1)\n"
            "        a\n"
            "    }\n"
            "}\n"
        )
        client.send_notification(
            "textDocument/didChange",
            {"textDocument": {"uri": uri, "version": 7}, "contentChanges": [{"text": e3006_src}]},
        )
        e3006_diags = client.wait_for_diagnostics(uri)
        assert any(d.get("code") == "E3006" and d["severity"] == 1 for d in e3006_diags), (
            f"expected E3006 region escape diagnostic, got {e3006_diags}"
        )

        e3007_src = (
            "fn bad_outlives() -> i64 {\n"
            "    outer := [0i64; 4]\n"
            "    s := outer[0..2]\n"
            "    region {\n"
            "        inner := [1i64; 4]\n"
            "        s = inner[0..2]\n"
            "    }\n"
            "    s[0]\n"
            "}\n"
        )
        client.send_notification(
            "textDocument/didSave",
            {"textDocument": {"uri": uri}, "text": e3007_src},
        )
        e3007_diags = client.wait_for_diagnostics(uri)
        assert any(d.get("code") == "E3007" and d["severity"] == 1 for d in e3007_diags), (
            f"expected E3007 slice shrink diagnostic via didSave, got {e3007_diags}"
        )

        # 12. Real example 11 (`K_4` Multi-Bipolar `BipolarLane[k:L/R]` + Farkas certs + `soa struct Body`)
        ex11_path = REPO_ROOT / "examples" / "11_zc_beyond_c_breakthroughs.zc"
        ex11_src = ex11_path.read_text(encoding="utf-8")
        ex11_uri = ex11_path.resolve().as_uri()
        client.send_notification(
            "textDocument/didOpen",
            {
                "textDocument": {
                    "uri": ex11_uri,
                    "languageId": "zc",
                    "version": 1,
                    "text": ex11_src,
                }
            },
        )
        ex11_diags = client.wait_for_diagnostics(ex11_uri)
        assert [d for d in ex11_diags if d["severity"] == 1] == [], (
            f"unexpected errors on example 11: {ex11_diags}"
        )
        ex11_hints = client.send_request(
            "textDocument/inlayHint",
            {
                "textDocument": {"uri": ex11_uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 300, "character": 0}},
            },
        )["result"]
        ex11_labels = [h["label"] for h in ex11_hints]
        assert any("BipolarLane[0:L]" in lb for lb in ex11_labels), f"missing BipolarLane[0:L]: {ex11_labels}"
        assert any("BipolarLane[0:R]" in lb for lb in ex11_labels), f"missing BipolarLane[0:R]: {ex11_labels}"
        assert any("BipolarLane[1:L]" in lb for lb in ex11_labels), f"missing BipolarLane[1:L]: {ex11_labels}"
        assert any("BipolarLane[1:R]" in lb for lb in ex11_labels), f"missing BipolarLane[1:R]: {ex11_labels}"
        assert any("Farkas" in lb for lb in ex11_labels), f"missing Farkas BCE summary in example 11: {ex11_labels}"
        client.send_notification("textDocument/didClose", {"textDocument": {"uri": ex11_uri}})
        assert client.wait_for_diagnostics(ex11_uri) == []

        # 13. Unknown request returns JSON-RPC MethodNotFound (-32601) without crashing server
        unk_resp = client.send_request("zc/nonexistentMethod", {})
        assert "error" in unk_resp and unk_resp["error"]["code"] == -32601

        # 14. didClose clears diagnostics, shutdown -> exit cleanly (rc == 0)
        client.send_notification("textDocument/didClose", {"textDocument": {"uri": uri}})
        assert client.wait_for_diagnostics(uri) == []

    rc = client.shutdown_and_exit()
    assert rc == 0
    print("[PASS] real stdio JSON-RPC 2.0 LSP E2E suite (inlayHint, hover, definition, UFCS completion, formatting, E5001, W4001, syntax recovery, clean exit)")


def test_lsp_regressions_and_edge_cases() -> None:
    """Regression suite for generics dedup, subslice BCE, impl/::, shadowing, UTF-16, and bad JSON-RPC."""
    # 1. Zero duplicate inlay hints on ANY repo example or stdlib file
    for p in sorted((REPO_ROOT / "examples").glob("*.zc")) + sorted((REPO_ROOT / "stdlib" / "std").glob("*.zc")):
        an = analyze_document(path_to_uri(p), p.read_text(encoding="utf-8"))
        hints = compute_inlay_hints(an)
        fn_hint_lines = [h["position"]["line"] for h in hints if "AARA:" in h["label"]]
        assert len(fn_hint_lines) == len(set(fn_hint_lines)), (
            f"duplicate function inlay hints in {p.name}: {hints}"
        )

    # 2. Multi-monomorphized generic fn -> single inlay hint showing worst-case HWM + `2 insts`
    mono2_src = (
        "fn use_buf[const N: usize]() -> i64 {\n"
        "    b := u8[..N]\n"
        "    b.push(1u8)\n"
        "    i64(b[0])\n"
        "}\n"
        "fn main() -> i32 {\n"
        "    x := use_buf[16]() + use_buf[256]()\n"
        "    i32(x)\n"
        "}\n"
    )
    an_m2 = analyze_document("file:///tmp/mono2_reg.zc", mono2_src)
    m2_hints = compute_inlay_hints(an_m2)
    l0_hints = [h["label"] for h in m2_hints if h["position"]["line"] == 0]
    assert len(l0_hints) == 1, f"expected 1 aggregated hint on generic fn, got {l0_hints}"
    assert "288 B" in l0_hints[0] and "2 insts" in l0_hints[0], f"unexpected worst-case hint: {l0_hints}"

    # 3. Runtime bounds checks detect BOTH `zc_rt_check_idx` AND `zc_rt_check_subslice`
    sub_src = (
        "fn unchecked_sub(arr: const i64[], a: i64, b: i64) -> i64 {\n"
        "    s := arr[a..b]\n"
        "    s.len\n"
        "}\n"
    )
    an_sub = analyze_document("file:///tmp/sub_bce.zc", sub_src)
    assert an_sub.bce_checks_by_fn.get("unchecked_sub", 0) >= 1, (
        f"expected >= 1 runtime subslice check, got {an_sub.bce_checks_by_fn}"
    )

    # 4. `impl` methods & associated `Type.member` / legacy `Type::member` hover, definition, and unmangled completion
    p8 = REPO_ROOT / "examples" / "08_v45_ergonomics_udp_fbip.zc"
    s8 = p8.read_text(encoding="utf-8")
    an8 = analyze_document(path_to_uri(p8), s8)
    ln_b, col_b = _find_pos(s8, "hdr.bump_seq")
    h_bump = compute_hover(an8, ln_b, col_b + len("hdr.") + 2)
    assert h_bump is not None and "AARA:" in h_bump["contents"]["value"]
    comp_hdr = [it["label"] for it in compute_completion(an8, None, ln_b, col_b + len("hdr."))["items"]]
    assert "bump_seq" in comp_hdr and "header_checksum" in comp_hdr and "encode_framed_packet" in comp_hdr, (
        f"expected unmangled method/UFCS names in hdr. completion, got {comp_hdr}"
    )
    assert not any("__" in lb for lb in comp_hdr), f"compiler-mangled names leaked into completion: {comp_hdr}"

    ln_n, col_n = _find_pos(s8, "FrameHeader.new")
    h_new = compute_hover(an8, ln_n, col_n + len("FrameHeader.") + 1)
    assert h_new is not None and "AARA:" in h_new["contents"]["value"]
    d_new = compute_definition(an8, ln_n, col_n + len("FrameHeader.") + 1)
    assert d_new is not None and d_new["range"]["start"]["line"] == _find_pos(s8, "fn new(")[0]
    comp_dot_assoc = [it["label"] for it in compute_completion(an8, None, ln_n, col_n + len("FrameHeader."))["items"]]
    assert "new" in comp_dot_assoc and "bump_seq" in comp_dot_assoc, f"unexpected FrameHeader. completions: {comp_dot_assoc}"

    # Also verify legacy `Type::member` hover/definition/completion stays supported
    legacy_cc_src = (
        "struct LegacyHdr {\n    seq: u32\n}\n"
        "impl LegacyHdr {\n    fn new(seq: u32) -> LegacyHdr { LegacyHdr { seq: seq } }\n"
        "    fn bump(mut self) { self.seq += 1u32 }\n}\n"
        "fn main() -> i32 {\n    h := LegacyHdr::new(1u32)\n    h.bump()\n    0i32\n}\n"
    )
    an_cc = analyze_document("file:///tmp/legacy_cc_reg.zc", legacy_cc_src)
    ln_cc, col_cc = _find_pos(legacy_cc_src, "LegacyHdr::new")
    h_cc = compute_hover(an_cc, ln_cc, col_cc + len("LegacyHdr::") + 1)
    assert h_cc is not None and "AARA:" in h_cc["contents"]["value"]
    d_cc = compute_definition(an_cc, ln_cc, col_cc + len("LegacyHdr::") + 1)
    assert d_cc is not None and d_cc["range"]["start"]["line"] == _find_pos(legacy_cc_src, "fn new(")[0]
    comp_cc = [it["label"] for it in compute_completion(an_cc, None, ln_cc, col_cc + len("LegacyHdr::"))["items"]]
    assert "new" in comp_cc and "bump" in comp_cc, f"unexpected LegacyHdr:: completions: {comp_cc}"

    # 5. Shadowed local variable wins over top-level function on hover
    shadow_src = (
        "fn helper() -> i64 { 1 }\n"
        "fn main() -> i32 {\n"
        "    helper := 42i64\n"
        "    _ := helper + 1\n"
        "    0i32\n"
        "}\n"
    )
    an_sh = analyze_document("file:///tmp/shadow_reg.zc", shadow_src)
    ln_s, col_s = _find_pos(shadow_src, "helper + 1")
    h_sh = compute_hover(an_sh, ln_s, col_s + 1)
    assert h_sh is not None and "helper: i64" in h_sh["contents"]["value"], f"unexpected shadowed hover: {h_sh}"

    # 6. Chained field-then-UFCS dot completion (`o.inner.`)
    chained_src = (
        "struct Inner {\n    val: u32\n}\n"
        "struct Outer {\n    inner: Inner\n}\n"
        "fn double_inner(x: Inner) -> u32 {\n    x.val * 2u32\n}\n"
        "fn main() -> i32 {\n    o := Outer { inner: Inner { val: 5u32 } }\n    _ := o.inner.double_inner()\n    0i32\n}\n"
    )
    an_ch = analyze_document("file:///tmp/chained_reg.zc", chained_src)
    ln_c, col_c = _find_pos(chained_src, "o.inner.double_inner")
    ch_items = {it["label"]: it for it in compute_completion(an_ch, None, ln_c, col_c + len("o.inner."))["items"]}
    assert "val" in ch_items and "double_inner" in ch_items and "(UFCS fn)" in ch_items["double_inner"]["detail"]

    # 7. Non-BMP UTF-16 character offsets (emoji before identifier)
    emoji_src = "fn main() -> i32 {\n    /* 🚀 */ foo := 42i64\n    _ := foo\n    0i32\n}\n"
    an_em = analyze_document("file:///tmp/emoji_reg.zc", emoji_src)
    em_line = emoji_src.splitlines()[1]
    u16_start = len(em_line[: em_line.index("foo")].encode("utf-16-le")) // 2
    h_em = compute_hover(an_em, 1, u16_start + 2)
    assert h_em is not None and "foo: i64" in h_em["contents"]["value"], f"UTF-16 hover failed: {h_em}"
    assert h_em["range"]["start"]["character"] == u16_start
    assert h_em["range"]["end"]["character"] == u16_start + 3
    fmt_em = compute_formatting("fn main() -> i32 {\n    /* 🚀 */ foo:=42i64\n    0i32\n}\n", "<emoji>")
    assert len(fmt_em) == 1

    # 8. Budget below LP minimum (E5001 + Farkas witness + fix hint) + non-existent cimport header
    budget_src = "#[aara(budget = 16)]\nfn over_budget() -> i64 {\n    a := u64[..64]\n    a.push(1u64)\n    i64(a[0])\n}\n"
    an_b = analyze_document("file:///tmp/budget_reg.zc", budget_src)
    assert any(
        d.code == "E5001" and d.severity == "error" and "budget 16 B" in d.message and d.hint
        for d in an_b.diagnostics
    ), f"expected E5001 budget/Farkas diagnostic with hint, got {an_b.diagnostics}"
    an_ci = analyze_document("file:///tmp/bad_cimp.zc", 'cimport "nonexistent_hdr_98765.h"\nfn main() -> i32 { 0i32 }\n')
    assert any(d.severity == "error" for d in an_ci.diagnostics)

    # 9. Malformed JSON-RPC payloads (`[]`, `null`, bad JSON, missing Content-Length) do NOT crash or exit
    shutdown_payload = b'{"jsonrpc":"2.0","id":7,"method":"shutdown","params":null}'
    exit_payload = b'{"jsonrpc":"2.0","method":"exit","params":null}'
    stream_bytes = (
        b"X-Bogus: 1\r\n\r\n"
        b"Content-Length: 2\r\n\r\n[]"
        b"Content-Length: 4\r\n\r\nnull"
        b"Content-Length: 5\r\n\r\n{bad!"
        + f"Content-Length: {len(shutdown_payload)}\r\n\r\n".encode("ascii")
        + shutdown_payload
        + f"Content-Length: {len(exit_payload)}\r\n\r\n".encode("ascii")
        + exit_payload
    )
    out_stream = io.BytesIO()
    srv = ZcLspServer(io.BytesIO(stream_bytes), out_stream)
    rc = srv.run()
    assert rc == 0 and srv.shutdown_requested, f"server failed to survive malformed frames: rc={rc}"
    out_stream.seek(0)
    resp = read_message(out_stream)
    assert resp == {"jsonrpc": "2.0", "id": 7, "result": None}, f"unexpected response after bad frames: {resp}"

    print("[PASS] LSP regression suite (generics dedup, subslice BCE, impl/::, shadowing, chained UFCS, UTF-16, budget E5001, malformed JSON-RPC)")


def test_cli_zc_fmt_and_lsp() -> None:
    """Verify `bin/zc --help`, `bin/zc fmt [--check|--stdout]`, and `bin/zc lsp` subprocesses."""
    zc_bin = str(REPO_ROOT / "bin" / "zc")

    # 1. `bin/zc --help` documents `fmt` and `lsp` alongside buildsys & compiler commands
    help_proc = subprocess.run(
        [sys.executable, "-B", zc_bin, "--help"],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        cwd=str(REPO_ROOT),
    )
    assert help_proc.returncode == 0, f"bin/zc --help failed: {help_proc.stderr}"
    help_flat = " ".join(help_proc.stdout.split())
    for token in ("zc init", "zc build", "zc run", "zc test", "zc clean", "zc fmt", "zc lsp", "--check-only", "--emit-c"):
        assert token in help_flat, f"bin/zc --help missing `{token}`:\n{help_proc.stdout}"

    # 2. `bin/zc fmt --check examples/*.zc stdlib/std/*.zc` exits 0
    ex_files = sorted(str(p) for p in (REPO_ROOT / "examples").glob("*.zc"))
    std_files = sorted(str(p) for p in (REPO_ROOT / "stdlib" / "std").glob("*.zc"))
    chk_proc = subprocess.run(
        [sys.executable, "-B", zc_bin, "fmt", "--check", *ex_files, *std_files],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        cwd=str(REPO_ROOT),
    )
    assert chk_proc.returncode == 0, (
        f"bin/zc fmt --check failed on repo files: {chk_proc.stderr}"
    )

    # 3. `bin/zc fmt --stdout` formats to stdout without mutating disk; `--check` & in-place write work
    with tempfile.TemporaryDirectory(prefix="zc_cli_fmt_") as td:
        f = Path(td) / "messy.zc"
        orig = "fn main()->i32{\n  x:=1+2\n  0i32\n}\n"
        expected = "fn main() -> i32 {\n    x := 1 + 2\n    0i32\n}\n"
        f.write_text(orig, encoding="utf-8")

        out_proc = subprocess.run(
            [sys.executable, "-B", zc_bin, "fmt", "--stdout", str(f)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        assert out_proc.returncode == 0, f"zc fmt --stdout failed: {out_proc.stderr}"
        assert out_proc.stdout == expected, f"unexpected --stdout output: {out_proc.stdout!r}"
        assert f.read_text(encoding="utf-8") == orig, "--stdout must not modify file in-place"

        chk1 = subprocess.run(
            [sys.executable, "-B", zc_bin, "fmt", "--check", str(f)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        assert chk1.returncode == 1

        wr = subprocess.run(
            [sys.executable, "-B", zc_bin, "fmt", str(f)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        assert wr.returncode == 0
        assert f.read_text(encoding="utf-8") == expected

        chk2 = subprocess.run(
            [sys.executable, "-B", zc_bin, "fmt", "--check", str(f)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        assert chk2.returncode == 0

        # Recursive directory formatting (`format_files` + CLI)
        sub_dir = Path(td) / "nested" / "deep"
        sub_dir.mkdir(parents=True)
        nested_f = sub_dir / "nested_sample.zc"
        nested_f.write_text("fn add(a:i64,b:i64)->i64{\n  a+b\n}\n", encoding="utf-8")
        dir_chk1 = subprocess.run(
            [sys.executable, "-B", zc_bin, "fmt", "--check", str(Path(td) / "nested")],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        assert dir_chk1.returncode == 1, f"expected unformatted nested dir to fail --check: {dir_chk1.stderr}"
        dir_wr = subprocess.run(
            [sys.executable, "-B", zc_bin, "fmt", str(Path(td) / "nested")],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        assert dir_wr.returncode == 0, f"recursive dir fmt failed: {dir_wr.stderr}"
        assert nested_f.read_text(encoding="utf-8") == "fn add(a: i64, b: i64) -> i64 {\n    a + b\n}\n"
        dir_chk2 = subprocess.run(
            [sys.executable, "-B", zc_bin, "fmt", "--check", str(Path(td) / "nested")],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        assert dir_chk2.returncode == 0, f"recursive dir fmt --check failed after write: {dir_chk2.stderr}"

    # 3b. Recursive `bin/zc fmt --check` on `projects/zcrudp_node/src` and `projects/zcrudp_node/tests`
    node_chk = subprocess.run(
        [
            sys.executable,
            "-B",
            zc_bin,
            "fmt",
            "--check",
            "projects/zcrudp_node/src",
            "projects/zcrudp_node/tests",
        ],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        cwd=str(REPO_ROOT),
    )
    assert node_chk.returncode == 0, (
        f"`bin/zc fmt --check projects/zcrudp_node/src projects/zcrudp_node/tests` failed:\n"
        f"{node_chk.stdout}\n{node_chk.stderr}"
    )

    # 4. `python3 -B bin/zc lsp` subprocess performs full initialize/initialized/shutdown/exit handshake
    proc = subprocess.Popen(
        [sys.executable, "-B", zc_bin, "lsp"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        cwd=str(REPO_ROOT),
    )
    assert proc.stdin is not None and proc.stdout is not None
    write_message(
        proc.stdin,
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": 1, "capabilities": {}}},
    )
    init_msg = read_message(proc.stdout)
    assert init_msg is not None and init_msg.get("id") == 1
    assert init_msg["result"]["capabilities"]["hoverProvider"] is True
    write_message(proc.stdin, {"jsonrpc": "2.0", "method": "initialized", "params": {}})
    write_message(proc.stdin, {"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
    shut_msg = read_message(proc.stdout)
    assert shut_msg is not None and shut_msg.get("id") == 2 and shut_msg.get("result") is None
    write_message(proc.stdin, {"jsonrpc": "2.0", "method": "exit", "params": None})
    rc = proc.wait(timeout=10)
    err_txt = proc.stderr.read().decode("utf-8", errors="replace") if proc.stderr else ""
    assert rc == 0, f"`bin/zc lsp` exited with rc={rc}, stderr={err_txt}"

    print("[PASS] CLI dispatch (`bin/zc --help`, `bin/zc fmt [--check|--stdout]`, `bin/zc lsp` handshake)")


def test_contracts_compiler_fmt_and_lsp() -> None:
    """End-to-end tests for ZC 3.0 zero-cost `contract` interfaces across compiler, C11, fmt, and LSP."""
    # 1. Full end-to-end compile & execute with UFCS free fns (2 concrete types!), impl method,
    #    multi-bounds (`A: PacketSource, B: PacketSink` and `T: PacketSource + PacketSink`),
    #    generic struct `Pipe[T: PacketSink]`, and optional `;` inside contract body.
    contract_e2e_src = """\
contract PacketSink[T] {
    fn send_pkt(mut s: T, const data: u8[]) -> u32 ! i32
}

pub contract PacketSource[T] {
    fn recv_pkt(mut s: T, out: u8[]) -> u32 ! i32;
}

struct UdpSink {
    port: u16
    sent: u32
}

fn send_pkt(mut s: UdpSink, const data: u8[]) -> u32 ! i32 {
    s.sent = s.sent + u32(data.len)
    Ok(u32(data.len))
}

struct MockSink {
    total: u32
}

fn send_pkt(mut s: MockSink, const data: u8[]) -> u32 ! i32 {
    s.total = s.total + u32(data.len) * 2u32
    Ok(u32(data.len) * 2u32)
}

struct LoopbackDev {
    tx_bytes: u32
    rx_bytes: u32
}

impl LoopbackDev {
    fn send_pkt(mut self, const data: u8[]) -> u32 ! i32 {
        self.tx_bytes = self.tx_bytes + u32(data.len)
        Ok(u32(data.len))
    }

    fn recv_pkt(mut self, out: u8[]) -> u32 ! i32 {
        cold if out.len < 2 => return Err(-22i32)
        out[0] = 0xAAu8
        out[1] = 0x55u8
        self.rx_bytes = self.rx_bytes + 2u32
        Ok(2u32)
    }
}

struct Pipe[T: PacketSink] {
    sink: T
    packets: u32
}

fn forward[T: PacketSink](mut sink: T, const pkt: u8[]) -> u32 ! i32 {
    sink.send_pkt(pkt)
}

fn relay[A: PacketSource, B: PacketSink](mut src: A, mut dst: B, buf: u8[]) -> u32 ! i32 {
    n := src.recv_pkt(buf)?
    cold if i64(n) > buf.len => return Err(-74i32)
    dst.send_pkt(buf[0..i64(n)])
}

fn echo_duplex[T: PacketSource + PacketSink](mut dev: T, buf: u8[]) -> u32 ! i32 {
    n := dev.recv_pkt(buf)?
    cold if i64(n) > buf.len => return Err(-74i32)
    dev.send_pkt(buf[0..i64(n)])
}

fn send_via_pipe[T: PacketSink](mut p: Pipe[T], const pkt: u8[]) -> u32 ! i32 {
    p.packets = p.packets + 1u32
    p.sink.send_pkt(pkt)
}

fn run_all() -> i32 ! i32 {
    pkt := [10u8, 20u8, 30u8, 40u8]
    udp := UdpSink { port: 9000u16, sent: 0u32 }
    mock := MockSink { total: 0u32 }
    lb := LoopbackDev { tx_bytes: 0u32, rx_bytes: 0u32 }

    n1 := forward(udp, pkt)?
    cold if n1 != 4u32 => return Ok(1i32)

    n2 := forward(mock, pkt)?
    cold if n2 != 8u32 => return Ok(2i32)

    n3 := forward(lb, pkt)?
    cold if n3 != 4u32 => return Ok(3i32)

    scratch := [0u8; 8]
    n4 := relay(lb, mock, scratch)?
    cold if n4 != 4u32 => return Ok(4i32)

    n5 := echo_duplex(lb, scratch)?
    cold if n5 != 2u32 => return Ok(5i32)

    p := Pipe[UdpSink] { sink: udp, packets: 0u32 }
    n6 := send_via_pipe(p, pkt)?
    cold if n6 != 4u32 => return Ok(6i32)

    p_inf := Pipe { sink: mock, packets: 0u32 }
    n7 := send_via_pipe(p_inf, pkt)?
    cold if n7 != 8u32 => return Ok(7i32)

    Ok(0i32)
}

fn main() -> i32 {
    match run_all() {
        Ok(rc) => rc
        Err(_) => 99i32
    }
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_contract_e2e_") as td:
        bin_path = Path(td) / "contract_e2e"
        rc, c_code, _, _ = compile_source(
            contract_e2e_src,
            filename=str(Path(td) / "contract_e2e.zc"),
            out_bin=str(bin_path),
            opt="O3",
        )
        assert rc == 0 and c_code is not None
        # Zero runtime overhead: contracts emit ZERO C code (no vtable, no contract struct/decl)
        assert "PacketSink" not in c_code, "ContractDecl leaked into emitted C11!"
        assert "PacketSource" not in c_code, "ContractDecl leaked into emitted C11!"
        run_p = subprocess.run([str(bin_path)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert run_p.returncode == 0, f"contract E2E binary returned rc={run_p.returncode}"

    # 2. Cross-module `pub contract` import + private `contract` rejection (`E2011`)
    with tempfile.TemporaryDirectory(prefix="zc_contract_mod_") as td:
        mod_dir = Path(td)
        (mod_dir / "sinks.zc").write_text(
            "pub contract ByteSink[T] {\n"
            "    fn write_byte(mut s: T, b: u8) -> u32\n"
            "}\n\n"
            "contract SecretSink[T] {\n"
            "    fn secret_op(mut s: T) -> u32\n"
            "}\n",
            encoding="utf-8",
        )
        ok_importer = (
            'import "sinks.zc"\n\n'
            "struct Acc {\n    sum: u32\n}\n\n"
            "fn write_byte(mut s: Acc, b: u8) -> u32 {\n"
            "    s.sum = s.sum + u32(b)\n"
            "    s.sum\n"
            "}\n\n"
            "fn push_one[T: ByteSink](mut sink: T, b: u8) -> u32 {\n"
            "    sink.write_byte(b)\n"
            "}\n\n"
            "fn main() -> i32 {\n"
            "    a := Acc { sum: 10u32 }\n"
            "    v := push_one(a, 32u8)\n"
            "    cold if v != 42u32 => return 1i32\n"
            "    0i32\n"
            "}\n"
        )
        imp_path = mod_dir / "use_sink.zc"
        imp_path.write_text(ok_importer, encoding="utf-8")
        rc_m, _, _, _ = compile_source(ok_importer, filename=str(imp_path), check_only=True)
        assert rc_m == 0

        priv_importer = (
            'import "sinks.zc"\n\n'
            "fn use_secret[T: SecretSink](mut s: T) -> u32 {\n"
            "    s.secret_op()\n"
            "}\n"
            "fn main() -> i32 { 0i32 }\n"
        )
        try:
            compile_source(priv_importer, filename=str(mod_dir / "bad_priv.zc"), check_only=True)
            raise AssertionError("expected E2011 for private contract across modules")
        except ZcError as err:
            assert any(d.code == "E2011" and "SecretSink" in d.message for d in err.diagnostics), (
                f"expected E2011 for private contract, got {err.diagnostics}"
            )

    # 3. Negative E2011 contract error tests (all failure modes)
    e2011_cases = [
        (
            "unknown contract",
            "fn f[T: NoSuchContract](x: T) -> i32 { 0i32 }\nfn main() -> i32 { 0i32 }\n",
            ("NoSuchContract",),
        ),
        (
            "missing required function",
            "contract PacketSink[T] {\n    fn send_pkt(mut s: T, const data: u8[]) -> u32 ! i32\n}\n"
            "struct BrokenSink { id: u32 }\n"
            "fn forward[T: PacketSink](mut sink: T, const pkt: u8[]) -> u32 ! i32 { sink.send_pkt(pkt) }\n"
            "fn main() -> i32 {\n    b := BrokenSink { id: 1u32 }\n    _ := forward(b, [1u8, 2u8])\n    0i32\n}\n",
            ("PacketSink", "BrokenSink", "send_pkt"),
        ),
        (
            "mutability mismatch",
            "contract PacketSink[T] {\n    fn send_pkt(mut s: T, const data: u8[]) -> u32 ! i32\n}\n"
            "struct BadMut { id: u32 }\n"
            "fn send_pkt(s: BadMut, const data: u8[]) -> u32 ! i32 { Ok(u32(data.len)) }\n"
            "fn forward[T: PacketSink](mut sink: T, const pkt: u8[]) -> u32 ! i32 { sink.send_pkt(pkt) }\n"
            "fn main() -> i32 {\n    b := BadMut { id: 1u32 }\n    _ := forward(b, [1u8])\n    0i32\n}\n",
            ("PacketSink", "BadMut", "send_pkt", "mutability"),
        ),
        (
            "slice mutability / param type mismatch",
            "contract PacketSink[T] {\n    fn send_pkt(mut s: T, const data: u8[]) -> u32 ! i32\n}\n"
            "struct BadParam { id: u32 }\n"
            "fn send_pkt(mut s: BadParam, data: u8[]) -> u32 ! i32 { Ok(u32(data.len)) }\n"
            "fn forward[T: PacketSink](mut sink: T, const pkt: u8[]) -> u32 ! i32 { sink.send_pkt(pkt) }\n"
            "fn main() -> i32 {\n    b := BadParam { id: 1u32 }\n    _ := forward(b, [1u8])\n    0i32\n}\n",
            ("PacketSink", "BadParam", "send_pkt", "type mismatch"),
        ),
        (
            "return type mismatch",
            "contract PacketSink[T] {\n    fn send_pkt(mut s: T, const data: u8[]) -> u32 ! i32\n}\n"
            "struct BadRet { id: u32 }\n"
            "fn send_pkt(mut s: BadRet, const data: u8[]) -> u32 { u32(data.len) }\n"
            "fn forward[T: PacketSink](mut sink: T, const pkt: u8[]) -> u32 ! i32 { sink.send_pkt(pkt) }\n"
            "fn main() -> i32 {\n    b := BadRet { id: 1u32 }\n    _ := forward(b, [1u8])\n    0i32\n}\n",
            ("PacketSink", "BadRet", "send_pkt", "return type"),
        ),
        (
            "parameter count mismatch",
            "contract PacketSink[T] {\n    fn send_pkt(mut s: T, const data: u8[]) -> u32 ! i32\n}\n"
            "struct BadArity { id: u32 }\n"
            "fn send_pkt(mut s: BadArity) -> u32 ! i32 { Ok(0u32) }\n"
            "fn forward[T: PacketSink](mut sink: T, const pkt: u8[]) -> u32 ! i32 { sink.send_pkt(pkt) }\n"
            "fn main() -> i32 {\n    b := BadArity { id: 1u32 }\n    _ := forward(b, [1u8])\n    0i32\n}\n",
            ("PacketSink", "BadArity", "send_pkt", "parameter count"),
        ),
        (
            "generic struct bound violation",
            "contract PacketSink[T] {\n    fn send_pkt(mut s: T, const data: u8[]) -> u32 ! i32\n}\n"
            "struct NotASink { x: u32 }\n"
            "struct Pipe[T: PacketSink] { sink: T }\n"
            "fn main() -> i32 {\n    _ := Pipe[NotASink] { sink: NotASink { x: 0u32 } }\n    0i32\n}\n",
            ("PacketSink", "NotASink", "send_pkt"),
        ),
    ]
    for label, src, expected_substrings in e2011_cases:
        try:
            compile_source(src, filename=f"<{label}>", check_only=True)
            raise AssertionError(f"expected E2011 for case `{label}`")
        except ZcError as err:
            e2011 = [d for d in err.diagnostics if d.code == "E2011"]
            assert e2011, f"expected E2011 for `{label}`, got {err.diagnostics}"
            msg = e2011[0].message
            for sub in expected_substrings:
                assert sub in msg, f"case `{label}` E2011 missing {sub!r}: {msg}"

    # 4. Formatter idempotence & canonical spacing for `contract` and `[T: Bound]` / `<T: Bound>`
    messy_contract = (
        "pub contract PacketSink[T]{\n"
        "fn send_pkt(mut s:T,const data:u8[])->u32!i32\n"
        "}\n"
        "contract AngleC<T>{\n"
        "fn ping(x:T)->bool;\n"
        "}\n"
        "struct Pipe[T:PacketSink]{\n"
        "sink:T\n"
        "}\n"
        "fn relay[A:PacketSink+AngleC,B:PacketSink](mut a:A,mut b:B,const pkt:u8[])->u32!i32{\n"
        "a.send_pkt(pkt)\n"
        "}\n"
    )
    fmt_c1 = format_source(messy_contract)
    fmt_c2 = format_source(fmt_c1)
    assert fmt_c1 == fmt_c2, "contract formatter is not idempotent"
    assert "pub contract PacketSink[T] {" in fmt_c1
    assert "    fn send_pkt(mut s: T, const data: u8[]) -> u32 ! i32" in fmt_c1
    assert "contract AngleC<T> {" in fmt_c1
    assert "struct Pipe[T: PacketSink] {" in fmt_c1
    assert "fn relay[A: PacketSink + AngleC, B: PacketSink](mut a: A, mut b: B, const pkt: u8[]) -> u32 ! i32 {" in fmt_c1
    parse_source(fmt_c1, filename="<fmt_contract>")

    # 5. LSP hover, go-to-definition, completion, and live E2011 diagnostic on `contract`
    an_ok = analyze_document("file:///tmp/contract_lsp_ok.zc", contract_e2e_src)
    assert [d for d in an_ok.diagnostics if d.severity == "error"] == [], (
        f"unexpected LSP errors on valid contract doc: {an_ok.diagnostics}"
    )

    # Hover on `PacketSink` inside `fn forward[T: PacketSink]`
    ln_fwd, col_fwd = _find_pos(contract_e2e_src, "T: PacketSink")
    h_con = compute_hover(an_ok, ln_fwd, col_fwd + len("T: ") + 2)
    assert h_con is not None
    h_val = h_con["contents"]["value"]
    assert "contract PacketSink[T]" in h_val and "send_pkt" in h_val, f"unexpected contract hover: {h_val}"

    # Go-to-definition from `[T: PacketSink]` -> `contract PacketSink[T]`
    c_def_line, _ = _find_pos(contract_e2e_src, "contract PacketSink[T]")
    d_con = compute_definition(an_ok, ln_fwd, col_fwd + len("T: ") + 2)
    assert d_con is not None and d_con["range"]["start"]["line"] == c_def_line, (
        f"expected contract definition at line {c_def_line}, got {d_con}"
    )

    # Hover on generic fn `forward` shows bound `[T: PacketSink]`
    ln_fn, col_fn = _find_pos(contract_e2e_src, "fn forward[")
    h_fwd = compute_hover(an_ok, ln_fn, col_fn + len("fn ") + 2)
    assert h_fwd is not None and "T: PacketSink" in h_fwd["contents"]["value"]

    # General completion includes `contract` keyword and `PacketSink` / `PacketSource` symbols
    comp_gen = compute_completion(an_ok, None, ln_fwd, 0)["items"]
    comp_labels = {it["label"]: it for it in comp_gen}
    assert "contract" in comp_labels, "missing `contract` keyword in LSP completion"
    assert "PacketSink" in comp_labels and comp_labels["PacketSink"]["kind"] == 8
    assert "PacketSource" in comp_labels and comp_labels["PacketSource"]["kind"] == 8

    # Live E2011 diagnostic in LSP analysis when a type fails contract check
    bad_lsp_src = e2011_cases[1][1]
    an_bad = analyze_document("file:///tmp/contract_lsp_bad.zc", bad_lsp_src)
    assert any(d.code == "E2011" and d.severity == "error" for d in an_bad.diagnostics), (
        f"expected E2011 diagnostic in LSP analysis, got {an_bad.diagnostics}"
    )
    # Even when E2011 failed monomorphization, hovering on `PacketSink` still works!
    ln_b, col_b = _find_pos(bad_lsp_src, "T: PacketSink")
    h_bad = compute_hover(an_bad, ln_b, col_b + len("T: ") + 2)
    assert h_bad is not None and "contract PacketSink[T]" in h_bad["contents"]["value"]

    print("[PASS] ZC 3.0 static zero-cost `contract` suite (E2E C11 -O3, UFCS overloads, impl, multi-bounds, generic structs, pub import, E2011, fmt, LSP)")


def test_zc40_debug_lines_and_dwarf() -> None:
    """Verify `#line` source directives (`--debug-lines` / `-g`, `zc.toml`, `zc build --debug`) and real DWARF debug info."""
    sample_src = (
        "fn add_scaled(a: i64, b: i64) -> i64 {\n"
        "    let prod: i64 = a * 2;\n"
        "    let sum: i64 = prod + b;\n"
        "    sum\n"
        "}\n"
        "\n"
        "fn main() -> i32 {\n"
        "    let res: i64 = add_scaled(15, 12);\n"
        "    cold if res != 42 => return 1i32\n"
        "    0i32\n"
        "}\n"
    )
    zc_bin = str(REPO_ROOT / "bin" / "zc")

    with tempfile.TemporaryDirectory(prefix="zc40_debug_lines_") as td:
        tmp = Path(td)
        zc_file = tmp / "debug_sample.zc"
        zc_file.write_text(sample_src, encoding="utf-8")

        # 1. Default `--emit-c` (without `-g`/`--debug-lines`) emits ZERO `#line` directives
        c_plain = tmp / "plain.c"
        rc0, c_text_plain, _, _ = compile_source(
            sample_src,
            filename=str(zc_file),
            emit_c_path=str(c_plain),
        )
        assert rc0 == 0 and c_text_plain is not None
        assert "\n#line " not in c_text_plain and not c_text_plain.startswith("#line "), (
            "plain emit_c11 without debug_lines must not emit `#line` directives"
        )

        # 2. `debug_lines=True` emits exact `#line <N> "<escaped_path.zc>"` before functions and statements
        c_dbg = tmp / "debug_sample.c"
        bin_dbg = tmp / "debug_sample_bin"
        rc1, c_text_dbg, _, _ = compile_source(
            sample_src,
            filename=str(zc_file),
            emit_c_path=str(c_dbg),
            out_bin=str(bin_dbg),
            opt="O3",
            debug_lines=True,
        )
        assert rc1 == 0 and c_text_dbg is not None
        assert '#line 1 "' in c_text_dbg and "debug_sample.zc" in c_text_dbg, (
            f"missing `#line 1` for add_scaled in debug C11:\n{c_text_dbg}"
        )
        assert '#line 2 "' in c_text_dbg and '#line 3 "' in c_text_dbg, (
            "missing statement-level `#line` directives in debug C11"
        )
        assert '#line 7 "' in c_text_dbg and '#line 8 "' in c_text_dbg, (
            "missing `#line` directives for `main` in debug C11"
        )
        assert "#line 0 " not in c_text_dbg and "<unknown>" not in c_text_dbg, (
            "synthetic or zero `#line` directive leaked into emitted C11"
        )

        # 3. Compile emitted C11 with strict `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -g`
        strict_bin = tmp / "debug_sample_strict"
        gcc_proc = subprocess.run(
            [
                "gcc",
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-g",
                "-UNDEBUG",
                f"-I{REPO_ROOT / 'csrc'}",
                str(c_dbg),
                "-o",
                str(strict_bin),
                "-lpthread",
                "-lm",
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert gcc_proc.returncode == 0 and not gcc_proc.stderr.strip(), (
            f"strict gcc -Wpedantic -g failed on `#line` C11:\n{gcc_proc.stderr}"
        )
        run_p = subprocess.run([str(strict_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert run_p.returncode == 0, f"debug binary exited with rc={run_p.returncode}"

        # 4. Verify DWARF debug info contains `.zc` source filename portably across Linux/macOS/Windows
        import shutil

        actual_bin = strict_bin if strict_bin.exists() else strict_bin.with_suffix(".exe")
        assert actual_bin.exists(), f"compiled debug binary missing: {strict_bin}"
        dwarf_text = ""
        if sys.platform == "darwin" and shutil.which("dwarfdump"):
            # On macOS Mach-O, DWARF `.debug_line` lives in the `.o` / `.dSYM` bundle rather than the linked binary.
            strict_obj = tmp / "debug_sample_strict.o"
            obj_p = subprocess.run(
                [
                    shutil.which("cc") or "gcc",
                    "-std=c11",
                    "-O0",
                    "-g",
                    "-c",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wpedantic",
                    "-UNDEBUG",
                    f"-I{REPO_ROOT / 'csrc'}",
                    str(c_dbg),
                    "-o",
                    str(strict_obj),
                ],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            assert obj_p.returncode == 0, f"macOS -c -g failed: {obj_p.stderr}"
            dp = subprocess.run(
                ["dwarfdump", "--debug-line", str(strict_obj)],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            assert dp.returncode == 0, f"dwarfdump failed: {dp.stderr}"
            dwarf_text = dp.stdout
        elif sys.platform == "win32" and shutil.which("objdump"):
            dp = subprocess.run(
                ["objdump", "-Wl", str(actual_bin)],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            assert dp.returncode == 0, f"objdump -Wl failed: {dp.stderr}"
            dwarf_text = dp.stdout
        elif shutil.which("readelf"):
            dp = subprocess.run(
                ["readelf", "--debug-dump=decodedline", str(actual_bin)],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            assert dp.returncode == 0, f"readelf failed: {dp.stderr}"
            dwarf_text = dp.stdout
        else:
            dwarf_text = actual_bin.read_bytes().decode("latin1")
        assert "debug_sample.zc" in dwarf_text, (
            f"DWARF debug info missing `debug_sample.zc`:\n{dwarf_text[:1000]}"
        )

        # 5. CLI `bin/zc -g` and `bin/zc --debug-lines` both work end-to-end
        cli_c = tmp / "cli_dbg.c"
        cli_bin = tmp / "cli_dbg_bin"
        cli_p = subprocess.run(
            [sys.executable, "-B", zc_bin, "-g", "--emit-c", str(cli_c), "-o", str(cli_bin), str(zc_file)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        assert cli_p.returncode == 0, f"bin/zc -g failed: {cli_p.stderr}"
        assert '#line 1 "' in cli_c.read_text(encoding="utf-8")
        actual_cli = cli_bin if cli_bin.exists() else cli_bin.with_suffix(".exe")
        assert subprocess.run([str(actual_cli)]).returncode == 0

        # 6. `zc.toml` (`debug_lines = true`) & `zc build --debug` emit `#line` + DWARF
        proj_dir = tmp / "dbg_proj"
        (proj_dir / "src").mkdir(parents=True)
        (proj_dir / "src" / "main.zc").write_text(sample_src, encoding="utf-8")
        (proj_dir / "zc.toml").write_text(
            '[package]\nname = "dbg_proj"\nversion = "0.1.0"\nkind = "bin"\nentry = "src/main.zc"\n\n'
            '[build]\nopt = "O0"\ndebug_lines = true\n',
            encoding="utf-8",
        )
        manifest = load_manifest(proj_dir / "zc.toml")
        assert manifest.debug_lines is True
        bres = build_project(manifest, quiet=True)
        assert bres.output_path.is_file()
        assert subprocess.run([str(bres.output_path)]).returncode == 0
        proj_bin = bres.output_path
        if sys.platform == "darwin" and shutil.which("dwarfdump"):
            # Inspect cached Mach-O `.o` units (or `.dSYM` via dsymutil) where macOS stores DWARF `.debug_line`.
            objs = sorted((proj_dir / ".zc-cache").rglob("*.o"))
            assert objs, f"expected cached .o files in {proj_dir / '.zc-cache'}"
            proj_dwarf_chunks = []
            for o_path in objs:
                dp_o = subprocess.run(
                    ["dwarfdump", "--debug-line", str(o_path)],
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                )
                assert dp_o.returncode == 0, f"dwarfdump on {o_path} failed: {dp_o.stderr}"
                proj_dwarf_chunks.append(dp_o.stdout)
            re_proj = subprocess.CompletedProcess([], 0, "", "")
            proj_dwarf = "\n".join(proj_dwarf_chunks)
        elif sys.platform == "win32" and shutil.which("objdump"):
            re_proj = subprocess.run(
                ["objdump", "-Wl", str(proj_bin)],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            proj_dwarf = re_proj.stdout
        elif shutil.which("readelf"):
            re_proj = subprocess.run(
                ["readelf", "--debug-dump=decodedline", str(proj_bin)],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            proj_dwarf = re_proj.stdout
        else:
            re_proj = subprocess.CompletedProcess([], 0, "", "")
            proj_dwarf = proj_bin.read_bytes().decode("latin1")
        assert re_proj.returncode == 0 and "main.zc" in proj_dwarf, (
            f"zc.toml debug_lines=true binary missing `main.zc` in DWARF:\n{proj_dwarf[:800]}"
        )

    print("[PASS] ZC 4.0 `#line` debug directives (`-g` / `--debug-lines`, `zc.toml`, `-Wpedantic -g`, DWARF `readelf`)")


def test_zc40_backends_zig_clang_compcert_and_manifest() -> None:
    """Exhaustively verify `build_cc_command`, `--cc zig`, `--target`, `--backend compcert`, `--print-cc-cmd`, and `zc.toml`."""
    csrc = REPO_ROOT / "csrc"

    # 1. `gcc` native
    cmd_gcc = build_cc_command(
        ["out.c"],
        "app",
        cc="gcc",
        opt="O3",
        march="native",
        debug_lines=True,
        csrc_dir=csrc,
        resolve_in_path=False,
    )
    assert cmd_gcc[0] == "gcc"
    assert "-std=c11" in cmd_gcc and "-O3" in cmd_gcc and "-Werror" in cmd_gcc
    assert "-g" in cmd_gcc and "-march=native" in cmd_gcc
    assert "-lpthread" in cmd_gcc and "-lm" in cmd_gcc

    # 2. `clang` cross-compilation (`--target=...` + strips `-march=native`)
    cmd_clang = build_cc_command(
        ["out.c"],
        "app_arm64",
        cc="clang",
        target="aarch64-linux-gnu",
        opt="O3",
        march="native",
        csrc_dir=csrc,
        resolve_in_path=False,
    )
    assert cmd_clang[:2] == ["clang", "--target=aarch64-linux-gnu"]
    assert "-march=native" not in cmd_clang, f"clang cross-compile kept -march=native: {cmd_clang}"

    # 3. `zig` AND `"zig cc"` cross-compilation (`["zig", "cc", "-target", triple]`, strips `-march=native`)
    for zig_spec in ("zig", "zig cc"):
        cmd_zig = build_cc_command(
            ["out.c"],
            "app.exe",
            cc=zig_spec,
            target="x86_64-windows-gnu",
            opt="O3",
            march="native",
            csrc_dir=csrc,
            resolve_in_path=False,
        )
        assert cmd_zig[:4] == ["zig", "cc", "-target", "x86_64-windows-gnu"], f"bad zig argv: {cmd_zig}"
        assert "-march=native" not in cmd_zig, f"zig cross-compile kept -march=native: {cmd_zig}"
        assert "-std=c11" in cmd_zig and "-lm" in cmd_zig and "-lpthread" not in cmd_zig

    # 4. CompCert (`--backend compcert` and `--cc ccomp`) strips GCC-only flags & uses `-O2 -Wall -fstruct-passing`
    for cc_v, be_v in (("auto", "compcert"), ("ccomp", "auto"), ("ccomp", "compcert")):
        cmd_cc = build_cc_command(
            ["out.c"],
            "verified_bin",
            cc=cc_v,
            backend=be_v,
            opt="O3",
            flto=True,
            march="native",
            sanitize="ubsan",
            csrc_dir=csrc,
            resolve_in_path=False,
        )
        assert cmd_cc[0] == "ccomp", f"expected ccomp prefix, got {cmd_cc}"
        assert "-O2" in cmd_cc and "-Wall" in cmd_cc and "-fstruct-passing" in cmd_cc
        for forbidden in ("-std=c11", "-Wextra", "-Werror", "-Wpedantic", "-flto", "-march=native", "-fsanitize=undefined"):
            assert forbidden not in cmd_cc, f"CompCert argv unexpectedly contained `{forbidden}`: {cmd_cc}"

    # 5. Diagnostic errors: `gcc` + `--target`, `compcert` + `--cc gcc`, `compcert` + `--target`
    for bad_kwargs, expected_tok in (
        ({"cc": "gcc", "target": "x86_64-windows-gnu"}, "--cc zig"),
        ({"cc": "gcc", "backend": "compcert"}, "compcert"),
        ({"backend": "compcert", "target": "x86_64-linux-musl"}, "compcert"),
    ):
        try:
            build_cc_command(["out.c"], "out", csrc_dir=csrc, resolve_in_path=False, **bad_kwargs)
            raise AssertionError(f"expected ZcError for {bad_kwargs}")
        except ZcError as err:
            assert any(d.code == "E0001" and expected_tok in d.message for d in err.diagnostics), (
                f"unexpected diagnostic for {bad_kwargs}: {err.diagnostics}"
            )

    # 6. CompCert backend emits `#define ZC_BACKEND_COMPCERT 1` in C11 & CLI `--print-cc-cmd` works without zig/ccomp installed
    tiny_src = "fn main() -> i32 { 0i32 }\n"
    rc_cc, c_compcert, _, _ = compile_source(tiny_src, filename="<cc>", backend="compcert")
    assert rc_cc == 0 and c_compcert is not None
    assert "#define ZC_BACKEND_COMPCERT 1" in c_compcert

    zc_bin = str(REPO_ROOT / "bin" / "zc")
    with tempfile.TemporaryDirectory(prefix="zc40_backends_") as td:
        tmp = Path(td)
        tiny_zc = tmp / "tiny.zc"
        tiny_zc.write_text(tiny_src, encoding="utf-8")

        p_zig = subprocess.run(
            [
                sys.executable,
                "-B",
                zc_bin,
                "--cc",
                "zig",
                "--target",
                "x86_64-windows-gnu",
                "--march",
                "native",
                "--print-cc-cmd",
                "-o",
                str(tmp / "tiny.exe"),
                str(tiny_zc),
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        assert p_zig.returncode == 0, f"--print-cc-cmd zig failed: {p_zig.stderr}"
        assert "zig cc -target x86_64-windows-gnu" in p_zig.stdout
        assert "-march=native" not in p_zig.stdout

        p_ccomp = subprocess.run(
            [
                sys.executable,
                "-B",
                zc_bin,
                "--backend",
                "compcert",
                "--opt",
                "O3",
                "--flto",
                "--print-cc-cmd",
                "-o",
                str(tmp / "tiny_ccomp"),
                str(tiny_zc),
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        assert p_ccomp.returncode == 0, f"--print-cc-cmd compcert failed: {p_ccomp.stderr}"
        assert p_ccomp.stdout.startswith("ccomp ")
        assert "-O2" in p_ccomp.stdout and "-fstruct-passing" in p_ccomp.stdout
        assert "-flto" not in p_ccomp.stdout and "-Wpedantic" not in p_ccomp.stdout

        # 7. `zc.toml` manifest parsing for `cc = "zig"`, `target`, `backend = "compcert"`
        m_zig_path = tmp / "zc_zig.toml"
        m_zig_path.write_text(
            '[package]\nname = "xzig"\n\n'
            '[build]\ncc = "zig"\ntarget = "x86_64-windows-gnu"\nbackend = "c11"\ndebug_lines = true\n',
            encoding="utf-8",
        )
        m_zig = load_manifest(m_zig_path)
        assert m_zig.cc == "zig" and m_zig.target == "x86_64-windows-gnu"
        assert m_zig.backend == "c11" and m_zig.debug_lines is True

        m_cc_path = tmp / "zc_compcert.toml"
        m_cc_path.write_text(
            '[package]\nname = "xcc"\n\n[build]\ncc = "ccomp"\nbackend = "compcert"\n',
            encoding="utf-8",
        )
        m_cc = load_manifest(m_cc_path)
        assert m_cc.cc == "ccomp" and m_cc.backend == "compcert"

    print("[PASS] ZC 4.0 `zig cc`, `--target`, CompCert (`ccomp`), `--print-cc-cmd`, and `zc.toml` backend wiring")


def test_zc40_safe_restrict_and_exclusivity_e2012() -> None:
    """Verify portable `ZC_RESTRICT` emission, aliasing soundness, and Law of Exclusivity `E2012`."""
    valid_src = """\
struct Point {
    x: i64
    y: i64
}

struct Pair {
    left: Point
    right: Point
}

struct Outer {
    tag: i64
    buf: u8[16]
}

fn swap_pts(mut a: Point, mut b: Point) {
    tx := a.x
    ty := a.y
    a.x = b.x
    a.y = b.y
    b.x = tx
    b.y = ty
}

fn add_into(mut dst: Point, src: Point) {
    dst.x = dst.x + src.x
    dst.y = dst.y + src.y
}

fn read_both_aliased(a: const u8[], b: const u8[]) -> i64 {
    i64(a[0]) + i64(b[0])
}

fn touch_outer_and_buf(mut o: Outer, b: u8[]) -> i64 {
    o.tag = o.tag + i64(b[0])
    b[0] = b[0] + 1u8
    o.tag
}

pub extern "C" fn exported_sum_slices(a: const u8[], b: const u8[]) -> i64 {
    if a.len == 0 or b.len == 0 { 0 } else { i64(a[0]) + i64(b[0]) }
}

fn main() -> i32 {
    p1 := Point { x: 10, y: 20 }
    p2 := Point { x: 30, y: 40 }
    swap_pts(p1, p2)
    cold if p1.x != 30 or p2.x != 10 => return 1i32

    pair := Pair { left: Point { x: 1, y: 2 }, right: Point { x: 3, y: 4 } }
    swap_pts(pair.left, pair.right)
    cold if pair.left.x != 3 or pair.right.x != 1 => return 2i32

    pts := [Point { x: 5, y: 6 }, Point { x: 7, y: 8 }]
    swap_pts(pts[0], pts[1])
    cold if pts[0].x != 7 or pts[1].x != 5 => return 3i32

    // By-value second param (`src: Point`) is allowed to alias `dst`
    add_into(p1, p1)
    cold if p1.x != 60 or p1.y != 80 => return 4i32

    // Aliased const read-only slices: must NOT emit restrict!
    raw_b := [9u8; 8]
    rb := read_both_aliased(raw_b[0..4], raw_b[0..4])
    cold if rb != 18 => return 5i32

    // Aliased parent struct + child array field: must NOT emit restrict!
    outer := Outer { tag: 100, buf: [5u8; 16] }
    ov := touch_outer_and_buf(outer, outer.buf)
    cold if ov != 105 or outer.buf[0] != 6u8 => return 6i32

    0i32
}
"""
    with tempfile.TemporaryDirectory(prefix="zc40_restrict_") as td:
        tmp = Path(td)
        c_path = tmp / "restrict_ok.c"
        bin_path = tmp / "restrict_ok"
        rc, c_code, _, _ = compile_source(
            valid_src,
            filename=str(tmp / "restrict_ok.zc"),
            emit_c_path=str(c_path),
            out_bin=str(bin_path),
            opt="O3",
        )
        assert rc == 0 and c_code is not None
        assert "#  define ZC_RESTRICT restrict" in c_code

        # Exclusive `mut` struct pointer params in `swap_pts` MUST carry `ZC_RESTRICT`
        swap_sig = next(
            (ln for ln in c_code.splitlines() if "zc_fn_swap_pts(" in ln and ln.endswith("{")),
            "",
        )
        assert "ZcStruct_Point * ZC_RESTRICT zv_a" in swap_sig and "ZcStruct_Point * ZC_RESTRICT zv_b" in swap_sig, (
            f"expected ZC_RESTRICT on exclusive `mut` params of swap_pts, got:\n{swap_sig}"
        )

        # Aliased `read_both_aliased` MUST NOT receive `Zc_SLRO_R_` / `ZC_RESTRICT`
        read_sig = next(
            (ln for ln in c_code.splitlines() if "zc_fn_read_both_aliased(" in ln and ln.endswith("{")),
            "",
        )
        assert "Zc_SLRO_R_" not in read_sig and "ZC_RESTRICT" not in read_sig, (
            f"soundness bug: aliased const slices falsely marked restrict:\n{read_sig}"
        )

        # Aliased parent struct + child field `touch_outer_and_buf` MUST NOT receive `ZC_RESTRICT`
        outer_sig = next(
            (ln for ln in c_code.splitlines() if "zc_fn_touch_outer_and_buf(" in ln and ln.endswith("{")),
            "",
        )
        assert "ZC_RESTRICT" not in outer_sig and "Zc_SLRW_R_" not in outer_sig, (
            f"soundness bug: overlapping outer/outer.buf falsely marked restrict:\n{outer_sig}"
        )

        # Exported `extern "C"` function MUST NOT receive `ZC_RESTRICT`
        exp_sig = next(
            (ln for ln in c_code.splitlines() if "zc_fn_exported_sum_slices(" in ln and ln.endswith("{")),
            "",
        )
        assert "ZC_RESTRICT" not in exp_sig and "Zc_SLRO_R_" not in exp_sig, (
            f"exported C-ABI function unexpectedly marked restrict:\n{exp_sig}"
        )

        # Strict `-Wpedantic` compilation + execution check
        strict_bin = tmp / "restrict_strict"
        gcc_p = subprocess.run(
            [
                "gcc",
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-UNDEBUG",
                f"-I{REPO_ROOT / 'csrc'}",
                str(c_path),
                "-o",
                str(strict_bin),
                "-lpthread",
                "-lm",
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert gcc_p.returncode == 0 and not gcc_p.stderr.strip(), (
            f"strict -Wpedantic build failed:\n{gcc_p.stderr}"
        )
        assert subprocess.run([str(strict_bin)]).returncode == 0

    # Law of Exclusivity `E2012` negative tests
    e2012_cases = [
        (
            "same variable swap(a, a)",
            "struct Point { x: i64, y: i64 }\n"
            "fn swap(mut a: Point, mut b: Point) { t := a.x; a.x = b.x; b.x = t }\n"
            "fn main() -> i32 { p := Point { x: 1, y: 2 }; swap(p, p); 0i32 }\n",
        ),
        (
            "same field swap(pair.left, pair.left)",
            "struct Point { x: i64, y: i64 }\n"
            "struct Pair { left: Point, right: Point }\n"
            "fn swap(mut a: Point, mut b: Point) { t := a.x; a.x = b.x; b.x = t }\n"
            "fn main() -> i32 { pr := Pair { left: Point { x: 1, y: 2 }, right: Point { x: 3, y: 4 } }; swap(pr.left, pr.left); 0i32 }\n",
        ),
        (
            "overlapping parent and field (pair, pair.left)",
            "struct Point { x: i64, y: i64 }\n"
            "struct Pair { left: Point, right: Point }\n"
            "fn touch(mut pr: Pair, mut pt: Point) { pr.left.x = pt.x + 1 }\n"
            "fn main() -> i32 { pr := Pair { left: Point { x: 1, y: 2 }, right: Point { x: 3, y: 4 } }; touch(pr, pr.left); 0i32 }\n",
        ),
        (
            "dynamic array index alias swap(pts[i], pts[j])",
            "struct Point { x: i64, y: i64 }\n"
            "fn swap(mut a: Point, mut b: Point) { t := a.x; a.x = b.x; b.x = t }\n"
            "fn run(i: i64, j: i64) -> i32 { pts := [Point { x: 1, y: 2 }; 4]; cold if i < 0 or i >= 4 or j < 0 or j >= 4 => return 1i32; swap(pts[i], pts[j]); 0i32 }\n"
            "fn main() -> i32 { run(0, 0) }\n",
        ),
        (
            "method mut self aliasing p.swap_with(p)",
            "struct Point { x: i64, y: i64 }\n"
            "impl Point { fn swap_with(mut self, mut other: Point) { t := self.x; self.x = other.x; other.x = t } }\n"
            "fn main() -> i32 { p := Point { x: 1, y: 2 }; p.swap_with(p); 0i32 }\n",
        ),
    ]
    for label, bad_src in e2012_cases:
        try:
            compile_source(bad_src, filename=f"<{label}>", check_only=True)
            raise AssertionError(f"expected E2012 Law of Exclusivity error for `{label}`")
        except ZcError as err:
            assert any(d.code == "E2012" for d in err.diagnostics), (
                f"expected E2012 for `{label}`, got {err.diagnostics}"
            )

    print("[PASS] ZC 4.0 safe `ZC_RESTRICT` emission + aliasing soundness + Law of Exclusivity `E2012`")


def _apply_lsp_text_edits(text: str, edits: List[Dict[str, Any]]) -> str:
    """Apply one or more non-overlapping LSP `TextEdit`s (0-based UTF-16 ranges) to `text`."""
    raw_lines = text.splitlines(keepends=True)
    if not raw_lines:
        raw_lines = [""]
    line_starts: List[int] = []
    pos = 0
    for ln in raw_lines:
        line_starts.append(pos)
        pos += len(ln)
    line_starts.append(pos)

    def _to_offset(line0: int, char0: int) -> int:
        if line0 < 0:
            return 0
        if line0 >= len(raw_lines):
            return len(text)
        line_body = raw_lines[line0].rstrip("\r\n")
        u16 = 0
        py_col = 0
        for idx, ch in enumerate(line_body):
            if u16 >= char0:
                py_col = idx
                break
            u16 += 2 if ord(ch) > 0xFFFF else 1
        else:
            py_col = len(line_body)
        return line_starts[line0] + py_col

    spans: List[Tuple[int, int, str]] = []
    for ed in edits:
        s = ed["range"]["start"]
        e = ed["range"]["end"]
        spans.append((_to_offset(s["line"], s["character"]), _to_offset(e["line"], e["character"]), ed["newText"]))
    # Apply from end to start so earlier offsets remain valid
    spans.sort(key=lambda t: (t[0], t[1]), reverse=True)
    out = text
    for s_off, e_off, new_text in spans:
        out = out[:s_off] + new_text + out[e_off:]
    return out


def test_strict_syntax_checker() -> None:
    """Verify `find_legacy_syntax` & `check_strict_syntax` (`E4002`), comment/string immunity, and repo cleanliness."""
    # 1. Zero false positives inside comments, nested block comments, strings, and char literals
    clean_with_comments = (
        "// let mut x = 1; Slice<u8> MutSlice<u8> Result<u32, i32> Option<u8> ptr<u8> match break continue Foo::Bar\n"
        "/* outer /* let y = 2; match Foo::Bar */ Slice<u8> break continue */\n"
        "fn clean() -> i32 {\n"
        '    msg := "let mut x = 1; Slice<u8> MutSlice<u8> Result<u32, i32> Option<u8> ptr<u8> match break continue Foo::Bar"\n'
        "    ch := b'x'\n"
        "    _ := msg\n"
        "    _ := ch\n"
        "    0i32\n"
        "}\n"
    )
    assert find_legacy_syntax(clean_with_comments, "<clean>") == []
    assert check_strict_syntax(clean_with_comments, "<clean>") == []

    # 2. Detect all 10 legacy syntax constructs with exact `StrictFix` replacements & `E4002` `ZcError`s
    legacy_src = (
        "enum Kind { A, B }\n"
        "fn legacy_fn(\n"
        "    a: Slice<u8>,\n"
        "    b: MutSlice<u8>,\n"
        "    mut c: MutSlice<u16>,\n"
        "    p: ptr<u8>,\n"
        "    q: ptr<const u32>,\n"
        ") -> Result<Option<u32>, i32> {\n"
        "    let mut x: i64 = 0\n"
        "    let mut arr: [u8; 16] = [0u8; 16]\n"
        "    let y = 1\n"
        "    let own k = Kind::A\n"
        "    match k {\n"
        "        Kind::A => {\n"
        "            for i in 0..4 {\n"
        "                if i == 1 { continue }\n"
        "                if i == 2 { break }\n"
        "            }\n"
        "        }\n"
        "        Kind::B => {}\n"
        "    }\n"
        "    _ := a\n"
        "    _ := b\n"
        "    _ := c\n"
        "    _ := p\n"
        "    _ := q\n"
        "    _ := x + y\n"
        "    Ok(none)\n"
        "}\n"
    )
    fixes = find_legacy_syntax(legacy_src, "<legacy>")
    assert all(isinstance(fx, StrictFix) and fx.code == "E4002" for fx in fixes)
    repls = [fx.replacement for fx in fixes]
    for expected_repl in (
        "const u8[]",
        "mut b: u8[]",
        "u16[]",
        "*u8",
        "const *u32",
        "?u32 ! i32",
        "?u32",
        "x: i64 :=",
        "arr: [u8; 16] :=",
        "y :=",
        "own k :=",
        "switch",
        "next",
        "stop",
        ".",
    ):
        assert expected_repl in repls, f"missing replacement {expected_repl!r} in {repls}"

    errs = check_strict_syntax(legacy_src, "<legacy>")
    assert len(errs) == len(fixes)
    for err in errs:
        assert isinstance(err, ZcError)
        assert err.primary.code == "E4002"
        assert err.primary.span is not None and err.primary.span.start_line >= 1
        assert err.primary.hint

    # 3. 0 findings across ALL `stdlib/std/*.zc`, `projects/zcrudp_node/**/*.zc`, and `examples/*.zc`!
    std_files = sorted((REPO_ROOT / "stdlib" / "std").glob("*.zc"))
    proj_files = sorted((REPO_ROOT / "projects" / "zcrudp_node").rglob("*.zc"))
    ex_files = sorted((REPO_ROOT / "examples").glob("*.zc"))
    assert len(std_files) >= 11, f"expected >= 11 stdlib files, found {len(std_files)}"
    assert len(proj_files) >= 3, f"expected >= 3 zcrudp_node files, found {len(proj_files)}"
    assert len(ex_files) >= 11, f"expected >= 11 example files, found {len(ex_files)}"
    for path in std_files + proj_files + ex_files:
        found = find_legacy_syntax(path.read_text(encoding="utf-8"), filename=str(path))
        assert found == [], f"legacy syntax detected in {path.relative_to(REPO_ROOT)}: {found}"

    print(
        f"[PASS] strict syntax checker (E4002, all 10 legacy patterns, comment/string immunity, "
        f"0 findings across {len(std_files)} stdlib + {len(proj_files)} zcrudp_node + {len(ex_files)} examples)"
    )


def test_lsp_code_actions_e2e() -> None:
    """Real stdio JSON-RPC 2.0 E2E suite for `textDocument/codeAction` Quick-Fixes (E4002/W4002, W4001, E5001, E2011)."""
    client = _LspTestClient()
    with tempfile.TemporaryDirectory(prefix="zc_lsp_ca_") as td:
        tmp_dir = Path(td)
        doc_path = tmp_dir / "quickfix_demo.zc"
        uri = doc_path.resolve().as_uri()

        # 1. Verify `codeActionProvider` capability in `initialize`
        init_resp = client.send_request(
            "initialize",
            {"processId": 1, "rootUri": tmp_dir.resolve().as_uri(), "capabilities": {}},
        )
        ca_cap = init_resp["result"]["capabilities"].get("codeActionProvider")
        assert isinstance(ca_cap, dict) and "quickfix" in ca_cap.get("codeActionKinds", []), (
            f"missing codeActionProvider quickfix capability: {ca_cap}"
        )
        client.send_notification("initialized", {})

        # 2. `E4002`/`W4002` legacy syntax Quick-Fixes (Slice, MutSlice, Result, Option, ptr, match, break, continue, let, ::)
        legacy_doc = (
            "enum Mode { Fast, Slow }\n"
            "fn work(a: Slice<u8>, b: MutSlice<u8>, p: ptr<u8>) -> Result<u32, i32> {\n"
            "    let mut total: i64 = 0\n"
            "    let m = Mode::Fast\n"
            "    match m {\n"
            "        Mode::Fast => {\n"
            "            for i in 0..4 {\n"
            "                if i == 1 { continue }\n"
            "                if i == 3 { break }\n"
            "                total += i\n"
            "            }\n"
            "        }\n"
            "        Mode::Slow => {}\n"
            "    }\n"
            "    _ := a\n"
            "    _ := b\n"
            "    _ := p\n"
            "    Ok(u32(total))\n"
            "}\n"
        )
        client.send_notification(
            "textDocument/didOpen",
            {"textDocument": {"uri": uri, "languageId": "zc", "version": 1, "text": legacy_doc}},
        )
        diags = client.wait_for_diagnostics(uri)
        w4002_diags = [d for d in diags if d.get("code") == "W4002"]
        assert len(w4002_diags) >= 10, f"expected >= 10 W4002 diagnostics, got {w4002_diags}"
        assert all(d["severity"] == 4 for d in w4002_diags), f"expected Hint severity (4) on W4002: {w4002_diags}"

        ca_resp = client.send_request(
            "textDocument/codeAction",
            {
                "textDocument": {"uri": uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 30, "character": 0}},
                "context": {"diagnostics": w4002_diags, "only": ["quickfix"]},
            },
        )
        ca_list = ca_resp["result"]
        assert all(a["kind"] == "quickfix" for a in ca_list)
        all_new_texts = [a["edit"]["changes"][uri][0]["newText"] for a in ca_list]
        for expected_txt in ("const u8[]", "mut b: u8[]", "*u8", "u32 ! i32", "total: i64 :=", "m :=", "switch", "next", "stop", "."):
            assert expected_txt in all_new_texts, f"missing quickfix replacement {expected_txt!r} in {all_new_texts}"

        # Apply all non-overlapping legacy quickfixes -> valid canonical ZC with 0 legacy findings!
        all_edits = [a["edit"]["changes"][uri][0] for a in ca_list]
        migrated = _apply_lsp_text_edits(legacy_doc, all_edits)
        parse_source(migrated, filename="<migrated_quickfix>")
        assert find_legacy_syntax(migrated, filename="<migrated_quickfix>") == [], (
            f"legacy syntax remained after applying quickfixes:\n{migrated}"
        )

        # 3. `W4001` (`PackedCompact` spillover) Quick-Fix -> inserts `#[storage(packed)]\n`
        w4001_lines = ["fn packed_qf() -> i64 {"]
        for idx in range(17):
            w4001_lines.append(f"    v{idx} := u64[..8]")
        for idx in range(17):
            w4001_lines.append(f"    v{idx}.push({idx + 1}u64)")
        w4001_lines.append("    acc := 0u64")
        for idx in range(17):
            w4001_lines.append(f"    acc += v{idx}[0]")
        w4001_lines.append("    i64(acc)")
        w4001_lines.append("}")
        w4001_src = "\n".join(w4001_lines) + "\n"
        client.send_notification(
            "textDocument/didChange",
            {"textDocument": {"uri": uri, "version": 2}, "contentChanges": [{"text": w4001_src}]},
        )
        w4001_diags = client.wait_for_diagnostics(uri)
        w4001_only = [d for d in w4001_diags if d.get("code") == "W4001"]
        assert len(w4001_only) == 17, f"expected 17 W4001 diagnostics, got {len(w4001_only)}"

        w4001_cas = client.send_request(
            "textDocument/codeAction",
            {
                "textDocument": {"uri": uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 30, "character": 0}},
                "context": {"diagnostics": w4001_only},
            },
        )["result"]
        packed_cas = [a for a in w4001_cas if "#[storage(packed)]\n" in a["edit"]["changes"][uri][0]["newText"]]
        assert len(packed_cas) == 17, f"expected 17 #[storage(packed)] quickfixes, got {len(packed_cas)}"
        fixed_w4001 = _apply_lsp_text_edits(
            w4001_src, [a["edit"]["changes"][uri][0] for a in packed_cas]
        )
        an_w4001_fixed = analyze_document(uri, fixed_w4001)
        assert [d for d in an_w4001_fixed.diagnostics if d.code == "W4001"] == [], (
            f"W4001 remained after applying quickfix: {an_w4001_fixed.diagnostics}"
        )

        # 4. `E5001` (Unbounded AARA loop) Quick-Fix on BOTH `while` and `for 0..n`
        e5001_while_src = (
            "fn unbounded_while(flag: bool) -> i64 {\n"
            "    k := 0\n"
            "    while flag {\n"
            "        a := i64[..8]\n"
            "        a.push(k)\n"
            "        k = k + 1\n"
            "    }\n"
            "    k\n"
            "}\n"
        )
        client.send_notification(
            "textDocument/didChange",
            {"textDocument": {"uri": uri, "version": 3}, "contentChanges": [{"text": e5001_while_src}]},
        )
        e5001_diags = client.wait_for_diagnostics(uri)
        e5001_only = [d for d in e5001_diags if d.get("code") == "E5001"]
        assert len(e5001_only) >= 1, f"expected E5001 diagnostic, got {e5001_diags}"
        e5001_cas = client.send_request(
            "textDocument/codeAction",
            {
                "textDocument": {"uri": uri},
                "range": e5001_only[0]["range"],
                "context": {"diagnostics": e5001_only},
            },
        )["result"]
        assert len(e5001_cas) >= 1 and e5001_cas[0]["kind"] == "quickfix"
        fixed_while = _apply_lsp_text_edits(e5001_while_src, e5001_cas[0]["edit"]["changes"][uri])
        assert "0..1024" in fixed_while
        an_while_fixed = analyze_document(uri, fixed_while)
        assert [d for d in an_while_fixed.diagnostics if d.severity == "error"] == [], (
            f"E5001 while quickfix still had errors: {an_while_fixed.diagnostics}\n{fixed_while}"
        )

        e5001_for_src = (
            "fn unbounded_for(n: i64) -> i64 {\n"
            "    acc := 0\n"
            "    for i in 0..n {\n"
            "        a := i64[..8]\n"
            "        a.push(i)\n"
            "        acc += a[0]\n"
            "    }\n"
            "    acc\n"
            "}\n"
        )
        # Verify synthetic/live E5001 `for 0..n` quickfix directly via `compute_code_actions`
        an_for = analyze_document(uri, e5001_for_src)
        for_ln, _ = _find_pos(e5001_for_src, "for i in 0..n")
        syn_e5001 = {
            "range": {"start": {"line": for_ln, "character": 4}, "end": {"line": for_ln, "character": 17}},
            "severity": 1,
            "code": "E5001",
            "source": "zc",
            "message": "AARA verification failed: unbounded loop `0..n`",
        }
        for_cas = compute_code_actions(an_for, syn_e5001["range"], context={"diagnostics": [syn_e5001]})
        assert len(for_cas) == 1 and for_cas[0]["edit"]["changes"][uri][0]["newText"] == "min(n, 1024)"
        fixed_for = _apply_lsp_text_edits(e5001_for_src, for_cas[0]["edit"]["changes"][uri])
        assert "for i in 0..min(n, 1024) {" in fixed_for
        assert [d for d in analyze_document(uri, fixed_for).diagnostics if d.severity == "error"] == []

        # 5. `E2011` (Missing `contract` method) Quick-Fix -> inserts exact UFCS function skeleton
        e2011_src = (
            "contract PacketSink[T] {\n"
            "    fn send_pkt(mut s: T, const data: u8[]) -> u32 ! i32\n"
            "}\n\n"
            "struct BrokenSink {\n"
            "    id: u32\n"
            "}\n\n"
            "fn forward[T: PacketSink](mut sink: T, const pkt: u8[]) -> u32 ! i32 {\n"
            "    sink.send_pkt(pkt)\n"
            "}\n\n"
            "fn main() -> i32 {\n"
            "    b := BrokenSink { id: 1u32 }\n"
            "    _ := forward(b, [1u8, 2u8])\n"
            "    0i32\n"
            "}\n"
        )
        client.send_notification(
            "textDocument/didChange",
            {"textDocument": {"uri": uri, "version": 4}, "contentChanges": [{"text": e2011_src}]},
        )
        e2011_diags = client.wait_for_diagnostics(uri)
        e2011_only = [d for d in e2011_diags if d.get("code") == "E2011"]
        assert len(e2011_only) >= 1, f"expected E2011 diagnostic, got {e2011_diags}"
        e2011_cas = client.send_request(
            "textDocument/codeAction",
            {
                "textDocument": {"uri": uri},
                "range": e2011_only[0]["range"],
                "context": {"diagnostics": e2011_only},
            },
        )["result"]
        assert len(e2011_cas) == 1 and e2011_cas[0]["kind"] == "quickfix"
        skel_txt = e2011_cas[0]["edit"]["changes"][uri][0]["newText"]
        assert "fn send_pkt(mut s: BrokenSink, data: const u8[]) -> u32 ! i32 {" in skel_txt, (
            f"unexpected E2011 contract skeleton:\n{skel_txt}"
        )
        patched_e2011 = _apply_lsp_text_edits(e2011_src, e2011_cas[0]["edit"]["changes"][uri])
        parse_source(patched_e2011, filename="<patched_e2011>")

        client.send_notification("textDocument/didClose", {"textDocument": {"uri": uri}})
        assert client.wait_for_diagnostics(uri) == []

    assert client.shutdown_and_exit() == 0
    print("[PASS] real stdio JSON-RPC 2.0 `textDocument/codeAction` Quick-Fixes (E4002/W4002, W4001, E5001, E2011)")


def test_zc50_par_for_and_par_reduce() -> None:
    """ZC 5.0 E2E: Farkas-certified `par for`, bit-exact `par reduce`, E5101/E5102, formatter, and LSP."""
    par_program = """\
const N := 4096
const SMALL_N := 16

fn main() -> i32 {
    // Contextual identifiers `par` and `reduce` must remain valid variable names
    par := 7
    reduce := 5
    cold if par + reduce != 12 => return 1i32

    a := [0i64; 4096]
    b := [0i64; 4096]
    out_par := [0i64; 8192]
    out_seq := [0i64; 8192]

    for i in 0..N {
        a[i] = (i * 37 + 11) % 97 - 48
        b[i] = (i * 19 + 5) % 89 - 44
    }

    // 1. Farkas-certified disjoint-stride `par for` (N=4096 multi-thread path)
    par for i in 0..N {
        out_par[2 * i] = a[i] + b[i]
        out_par[2 * i + 1] = a[i] - b[i]
    }
    for i in 0..N {
        out_seq[2 * i] = a[i] + b[i]
        out_seq[2 * i + 1] = a[i] - b[i]
    }
    for j in 0..8192 {
        cold if out_par[j] != out_seq[j] => return 2i32
    }

    // 2. Small `par for` (N=16 sequential fast-path)
    small_par := [0i64; 32]
    small_seq := [0i64; 32]
    par for i in 0..SMALL_N {
        small_par[2 * i] = a[i] * 2
        small_par[2 * i + 1] = b[i] * 3
    }
    for i in 0..SMALL_N {
        small_seq[2 * i] = a[i] * 2
        small_seq[2 * i + 1] = b[i] * 3
    }
    for j in 0..32 {
        cold if small_par[j] != small_seq[j] => return 3i32
    }

    // 3. Bit-exact `par reduce` across all 5 monoids (+, *, ^, min, max), N=4096 & N=16
    p_sum := par reduce(+) i in 0..N {
        a[i] * b[i]
    }
    p_xor := par reduce(^) i in 0..N {
        (a[i] + 100) ^ (b[i] + 200)
    }
    p_min := par reduce(min) i in 0..N {
        a[i] * 3 + b[i]
    }
    p_max := par reduce(max) i in 0..N {
        a[i] * 3 + b[i]
    }
    p_prod := par reduce(*) i in 0..N {
        (i % 3) * 2 + 1
    }

    s_sum := 0i64
    s_xor := 0i64
    s_min := a[0] * 3 + b[0]
    s_max := a[0] * 3 + b[0]
    s_prod := 1i64
    for i in 0..N {
        s_sum = s_sum +% (a[i] * b[i])
        s_xor = s_xor ^ ((a[i] + 100) ^ (b[i] + 200))
        v := a[i] * 3 + b[i]
        if v < s_min { s_min = v }
        if v > s_max { s_max = v }
        s_prod = s_prod *% ((i % 3) * 2 + 1)
    }

    cold if p_sum != s_sum => return 4i32
    cold if p_xor != s_xor => return 5i32
    cold if p_min != s_min => return 6i32
    cold if p_max != s_max => return 7i32
    cold if p_prod != s_prod => return 8i32

    // Small N=16 `par reduce` fast-path
    sm_sum := par reduce(+) i in 0..SMALL_N {
        a[i] + b[i]
    }
    sm_prod := par reduce(*) i in 0..SMALL_N {
        (i % 2) + 1
    }
    sm_min := par reduce(min) i in 0..SMALL_N {
        a[i]
    }
    sm_max := par reduce(max) i in 0..SMALL_N {
        b[i]
    }
    sm_xor := par reduce(^) i in 0..SMALL_N {
        a[i] + 64
    }
    seq_sm_sum := 0i64
    seq_sm_prod := 1i64
    seq_sm_min := a[0]
    seq_sm_max := b[0]
    seq_sm_xor := 0i64
    for i in 0..SMALL_N {
        seq_sm_sum = seq_sm_sum +% (a[i] + b[i])
        seq_sm_prod = seq_sm_prod *% ((i % 2) + 1)
        if a[i] < seq_sm_min { seq_sm_min = a[i] }
        if b[i] > seq_sm_max { seq_sm_max = b[i] }
        seq_sm_xor = seq_sm_xor ^ (a[i] + 64)
    }
    cold if sm_sum != seq_sm_sum => return 9i32
    cold if sm_prod != seq_sm_prod => return 10i32
    cold if sm_min != seq_sm_min => return 11i32
    cold if sm_max != seq_sm_max => return 12i32
    cold if sm_xor != seq_sm_xor => return 13i32

    0i32
}
"""

    with tempfile.TemporaryDirectory(prefix="zc50_par_") as td:
        tmp = Path(td)
        # 1. Compile & execute with -O3
        c_o3 = tmp / "par_o3.c"
        bin_o3 = tmp / "par_o3"
        rc_o3, c_code, _, _ = compile_source(
            par_program,
            filename=str(tmp / "par_ok.zc"),
            emit_c_path=str(c_o3),
            out_bin=str(bin_o3),
            opt="O3",
        )
        assert rc_o3 == 0 and c_code is not None, f"par_program -O3 compile failed: rc={rc_o3}"
        assert "malloc" not in c_code, "forbidden `malloc` found in generated C11 for par for/reduce!"
        assert "zc_par_dispatch_4" in c_code, "missing zero-malloc fork-join dispatcher in C11"
        assert "_Alignas(64)" in c_code, "missing cache-line-padded reduction slots in C11"
        actual_o3 = bin_o3 if bin_o3.exists() else bin_o3.with_suffix(".exe")
        run_o3 = subprocess.run([str(actual_o3)], capture_output=True, text=True, timeout=30)
        assert run_o3.returncode == 0, f"par_o3 failed with rc={run_o3.returncode}: {run_o3.stderr}"

        # 2. Compile & execute with --sanitize ubasan (Linux/macOS; MinGW GCC lacks libasan/libubsan)
        if sys.platform != "win32":
            c_san = tmp / "par_san.c"
            bin_san = tmp / "par_san"
            rc_san, _, _, _ = compile_source(
                par_program,
                filename=str(tmp / "par_ok.zc"),
                emit_c_path=str(c_san),
                out_bin=str(bin_san),
                opt="O2",
                sanitize="ubasan",
            )
            assert rc_san == 0, f"par_program ubasan compile failed: rc={rc_san}"
            run_san = subprocess.run([str(bin_san)], capture_output=True, text=True, timeout=30)
            assert run_san.returncode == 0, f"par_san (UBSan+ASan) failed with rc={run_san.returncode}: {run_san.stderr}"

    # 3. Negative Farkas `E5101` tests
    neg_e5101_cases = [
        (
            "recurrence_a_i_minus_1",
            "fn bad_rec() {\n    a := [0i64; 64]\n    par for i in 1..64 {\n        a[i] = a[i - 1] + 1\n    }\n}\n",
            ("i=0", "i=1", "a[0]"),
        ),
        (
            "const_index_write",
            "fn bad_const() {\n    a := [0i64; 64]\n    par for i in 0..64 {\n        a[0] = i\n    }\n}\n",
            ("i=0", "i=1", "a[0]"),
        ),
        (
            "outer_scalar_mutation",
            "fn bad_scalar() -> i64 {\n    a := [1i64; 64]\n    sum := 0i64\n    par for i in 0..64 {\n        sum = sum + a[i]\n    }\n    sum\n}\n",
            ("sum", "par reduce"),
        ),
        (
            "non_affine_scatter",
            "fn bad_scatter() {\n    a := [0i64; 64]\n    idx := [0i64; 64]\n    par for i in 0..64 {\n        a[idx[i]] = 1\n    }\n}\n",
            ("non-affine", "a"),
        ),
        (
            "diophantine_unequal_slopes",
            "fn bad_dio() {\n    a := [0i64; 64]\n    par for i in 0..16 {\n        a[2 * i] = a[3 * i] + 1\n    }\n}\n",
            ("a[", "writes", "reads"),
        ),
        (
            "return_out_of_par_for",
            "fn bad_ret() -> i64 {\n    a := [0i64; 64]\n    par for i in 0..64 {\n        if i == 5 => return 1\n        a[i] = i\n    }\n    0\n}\n",
            ("return", "par for"),
        ),
        (
            "stop_out_of_par_for",
            "fn bad_stop() {\n    a := [0i64; 64]\n    par for i in 0..64 {\n        if i == 5 => stop\n        a[i] = i\n    }\n}\n",
            ("stop", "par for"),
        ),
        (
            "next_out_of_par_for",
            "fn bad_next() {\n    a := [0i64; 64]\n    par for i in 0..64 {\n        if i == 5 => next\n        a[i] = i\n    }\n}\n",
            ("next", "par for"),
        ),
        (
            "par_reduce_outer_write",
            "fn bad_red_mut() -> i64 {\n    a := [1i64; 64]\n    par reduce(+) i in 0..64 {\n        a[i] = 2\n        a[i]\n    }\n}\n",
            ("pure", "a"),
        ),
    ]
    for label, src, expected_substrings in neg_e5101_cases:
        an = analyze_document(f"file:///tmp/{label}.zc", src)
        e5101 = [d for d in an.diagnostics if d.code == "E5101"]
        assert len(e5101) >= 1, f"[{label}] expected E5101, got {an.diagnostics}"
        full_msg = f"{e5101[0].message} {e5101[0].hint or ''}"
        for sub in expected_substrings:
            assert sub in full_msg, f"[{label}] E5101 missing {sub!r}: {full_msg}"

    # Positive unequal-slope Farkas GCD test (`2*i` vs `4*i + 1`: gcd(2,4)=2, (1-0)%2 != 0 -> disjoint!)
    ok_unequal_slopes = (
        "fn ok_gcd(mut a: i64[]) {\n"
        "    par for i in 0..16 {\n"
        "        a[2 * i] = a[4 * i + 1]\n"
        "    }\n"
        "}\n"
    )
    an_gcd = analyze_document("file:///tmp/ok_gcd.zc", ok_unequal_slopes)
    assert [d for d in an_gcd.diagnostics if d.severity == "error"] == [], (
        f"disjoint unequal-slope Farkas loop should pass: {an_gcd.diagnostics}"
    )

    # Positive slice-parameter leaf helper function with `par for` + `par reduce` (-O3 + ubasan)
    slice_helper_prog = """\
fn par_saxpy_dot(mut out: i64[], a: const i64[], b: const i64[], n: i64) -> i64 {
    par for i in 0..n {
        out[2 * i] = a[i] + b[i]
        out[2 * i + 1] = a[i] - b[i]
    }
    par reduce(+) i in 0..n {
        out[2 * i] + out[2 * i + 1]
    }
}

fn main() -> i32 {
    a := [0i64; 2048]
    b := [0i64; 2048]
    out := [0i64; 4096]
    for i in 0..2048 {
        a[i] = i + 1
        b[i] = (i * 3) % 17
    }
    got := par_saxpy_dot(out, a, b, 2048)
    // (a[i] + b[i]) + (a[i] - b[i]) == 2 * a[i] -> sum_{i=0}^{2047} 2*(i+1) = 2048 * 2049 = 4196352
    cold if got != 4196352 => return 1i32
    0i32
}
"""
    with tempfile.TemporaryDirectory(prefix="zc50_par_slice_") as td2:
        tmp2 = Path(td2)
        rc_sl, c_sl, _, _ = compile_source(
            slice_helper_prog,
            filename=str(tmp2 / "par_slice.zc"),
            emit_c_path=str(tmp2 / "par_slice.c"),
            out_bin=str(tmp2 / "par_slice"),
            opt="O3",
            sanitize="ubasan" if sys.platform != "win32" else "none",
        )
        assert rc_sl == 0 and c_sl is not None and "malloc" not in c_sl
        sl_bin = (tmp2 / "par_slice") if (tmp2 / "par_slice").exists() else (tmp2 / "par_slice.exe")
        run_sl = subprocess.run([str(sl_bin)], capture_output=True, text=True, timeout=30)
        assert run_sl.returncode == 0, f"par_slice failed rc={run_sl.returncode}: {run_sl.stderr}"

    # AARA bound check on `par for`: unbounded allocating `par for` -> E5001, guarded `if b <= 64` -> OK
    unbounded_par_aara = (
        "#[aara(n = a)]\n"
        "fn bad_aara_par(a: i64, b: i64) -> i64 {\n"
        "    out := [0i64; 64]\n"
        "    _ := a\n"
        "    par for i in 0..b {\n"
        "        tmp := i64[..4]\n"
        "        tmp.push(i)\n"
        "        out[i] = tmp[0]\n"
        "    }\n"
        "    out[0]\n"
        "}\n"
    )
    an_ub_par = analyze_document("file:///tmp/bad_aara_par.zc", unbounded_par_aara)
    assert any(d.code == "E5001" for d in an_ub_par.diagnostics), (
        f"expected AARA E5001 on unbounded allocating par for, got {an_ub_par.diagnostics}"
    )

    bounded_par_aara = (
        "#[aara(n = a)]\n"
        "fn ok_aara_par(a: i64, b: i64) -> i64 {\n"
        "    out := [0i64; 64]\n"
        "    _ := a\n"
        "    if b <= 64 {\n"
        "        par for i in 0..b {\n"
        "            tmp := i64[..4]\n"
        "            tmp.push(i)\n"
        "            out[i] = tmp[0]\n"
        "        }\n"
        "    }\n"
        "    out[0]\n"
        "}\n"
    )
    an_ok_par_aara = analyze_document("file:///tmp/ok_aara_par.zc", bounded_par_aara)
    assert [d for d in an_ok_par_aara.diagnostics if d.severity == "error"] == [], (
        f"guarded par for should pass AARA: {an_ok_par_aara.diagnostics}"
    )

    # 4. Negative Monoid `E5102` test on non-canonical floating-point `par reduce(*)`
    bad_float_reduce = (
        "fn bad_f64() -> f64 {\n"
        "    vals := [1.0f64; 64]\n"
        "    par reduce(*) i in 0..64 {\n"
        "        vals[i]\n"
        "    }\n"
        "}\n"
    )
    an_f64 = analyze_document("file:///tmp/bad_f64.zc", bad_float_reduce)
    e5102 = [d for d in an_f64.diagnostics if d.code == "E5102"]
    assert len(e5102) >= 1, f"expected E5102 on f64 par reduce(*), got {an_f64.diagnostics}"
    assert "f64" in e5102[0].message and "non-associative" in e5102[0].message, (
        f"unexpected E5102 message: {e5102[0].message}"
    )

    # 5. Formatter idempotence on `par for` / `par reduce`
    messy_par = (
        "fn fmt_par(mut out: i64[], a: const i64[], b: const i64[]) -> i64 {\n"
        "par  for  i  in  0 .. 16{\n"
        "out[2*i]=a[i]+b[i]\n"
        "out[2*i+1]=a[i]-b[i]\n"
        "}\n"
        "total:=par  reduce( + )  i  in  0 .. 16{\n"
        "a[i]*b[i]\n"
        "}\n"
        "best:=par  reduce( min )  i  in  0 .. 16{\n"
        "a[i]+b[i]\n"
        "}\n"
        "total+best\n"
        "}\n"
    )
    fmt1 = format_source(messy_par, filename="<messy_par>")
    fmt2 = format_source(fmt1, filename="<messy_par>")
    assert fmt1 == fmt2, f"par formatter not idempotent:\n{fmt1}\nvs\n{fmt2}"
    assert "    par for i in 0..16 {" in fmt1, f"unexpected par for format:\n{fmt1}"
    assert "    total := par reduce(+) i in 0..16 {" in fmt1, f"unexpected par reduce(+) format:\n{fmt1}"
    assert "    best := par reduce(min) i in 0..16 {" in fmt1, f"unexpected par reduce(min) format:\n{fmt1}"
    parse_source(fmt1, filename="<messy_par>")

    # 6. Real stdio JSON-RPC 2.0 LSP inlay hints (`/* PAR: Farkas race-free */`,
    #    `/* PAR-REDUCE: bit-exact monoid */`) and live E5101/E5102 diagnostics
    client = _LspTestClient()
    with tempfile.TemporaryDirectory(prefix="zc50_par_lsp_") as td3:
        lsp_file = Path(td3) / "par_lsp.zc"
        lsp_uri = lsp_file.resolve().as_uri()
        client.send_request(
            "initialize",
            {"processId": 1, "rootUri": Path(td3).resolve().as_uri(), "capabilities": {}},
        )
        client.send_notification("initialized", {})
        client.send_notification(
            "textDocument/didOpen",
            {"textDocument": {"uri": lsp_uri, "languageId": "zc", "version": 1, "text": par_program}},
        )
        diags_ok = client.wait_for_diagnostics(lsp_uri)
        assert [d for d in diags_ok if d["severity"] == 1] == [], f"unexpected LSP errors: {diags_ok}"
        hints = client.send_request(
            "textDocument/inlayHint",
            {
                "textDocument": {"uri": lsp_uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 200, "character": 0}},
            },
        )["result"]
        hint_labels = [h["label"] for h in hints]
        assert any("/* PAR: Farkas race-free */" in lb for lb in hint_labels), (
            f"missing `/* PAR: Farkas race-free */` inlay hint in {hint_labels}"
        )
        assert any("/* PAR-REDUCE: bit-exact monoid */" in lb for lb in hint_labels), (
            f"missing `/* PAR-REDUCE: bit-exact monoid */` inlay hint in {hint_labels}"
        )

        # Live E5101 via didChange
        client.send_notification(
            "textDocument/didChange",
            {
                "textDocument": {"uri": lsp_uri, "version": 2},
                "contentChanges": [{"text": neg_e5101_cases[0][1]}],
            },
        )
        diags_5101 = client.wait_for_diagnostics(lsp_uri)
        assert any(d.get("code") == "E5101" and d["severity"] == 1 for d in diags_5101), (
            f"expected live E5101 over LSP, got {diags_5101}"
        )

        # Live E5102 via didChange
        client.send_notification(
            "textDocument/didChange",
            {
                "textDocument": {"uri": lsp_uri, "version": 3},
                "contentChanges": [{"text": bad_float_reduce}],
            },
        )
        diags_5102 = client.wait_for_diagnostics(lsp_uri)
        assert any(d.get("code") == "E5102" and d["severity"] == 1 for d in diags_5102), (
            f"expected live E5102 over LSP, got {diags_5102}"
        )
        client.send_notification("textDocument/didClose", {"textDocument": {"uri": lsp_uri}})
        assert client.wait_for_diagnostics(lsp_uri) == []
    assert client.shutdown_and_exit() == 0

    print("[PASS] ZC 5.0 proof-carrying `par for` & bit-exact `par reduce` (-O3 + UBSan/ASan + E5101/E5102 + AARA + fmt + LSP)")


def test_zc51_simd_bce_par_pool_and_cabi_byref() -> None:
    """Verify canonical `:=` SIMD BCE, worker BCE + persistent pool (incl. nested par & no-atomics), and C-ABI `mut` struct."""
    from zclang.driver import compile_source, detect_c_compiler, link_libs_for_compiler

    simd_and_par_prog = """\
fn simd_xor_canon(mut dst: u8[], const src: u8[]) {
    n := min(dst.len, src.len)
    n_blks := n / 16
    for blk in 0..n_blks {
        off := blk * 16
        s := u8x16_load(src, off)
        d := u8x16_load(dst, off)
        u8x16_store(dst, off, u8x16_xor(d, s))
    }
}

fn par_scale_and_sum(mut dst: u8[], const src: u8[]) -> u64 {
    n := min(dst.len, src.len)
    par for i in 0..n {
        dst[i] = dst[i] ^ src[i]
    }
    par reduce(+) i in 0..n {
        u64(dst[i])
    }
}

fn main() -> i32 {
    a := [0u8; 4096]
    b := [0u8; 4096]
    for i in 0..4096 {
        a[i] = u8(i & 0xFF)
        b[i] = u8(((i * 3) + 7) & 0xFF)
    }
    simd_xor_canon(mut a[0..4096], b[0..4096])
    expected := 0u64
    for i in 0..4096 {
        v := u8(i & 0xFF) ^ u8(((i * 3) + 7) & 0xFF)
        cold if a[i] != v => return 1i32
        expected = expected + u64(u8(i & 0xFF))
    }
    // XORing by b again restores original `a[i] = i & 0xFF`
    got := par_scale_and_sum(mut a[0..4096], b[0..4096])
    cold if got != expected => return 2i32

    // Nested `par for` + `par reduce` deadlock-freedom (re-entrant fallback to sequential)
    nested := [0i64; 256]
    par for row in 0..256 {
        s := par reduce(+) col in 0..256 {
            (row + col) & 7
        }
        nested[row] = s
    }
    // Each row sums (0..7) repeated 32 times = 32 * 28 = 896
    cold if nested[0] != 896 or nested[255] != 896 => return 3i32
    0i32
}
"""
    with tempfile.TemporaryDirectory(prefix="zc51_perf_") as td:
        tmp = Path(td)
        c_out = tmp / "simd_par.c"
        bin_out = tmp / "simd_par"
        rc, c_code, _, _ = compile_source(
            simd_and_par_prog,
            filename=str(tmp / "simd_par.zc"),
            emit_c_path=str(c_out),
            out_bin=str(bin_out),
            opt="O3",
            strict_syntax=True,
            sanitize="ubasan" if sys.platform != "win32" else "none",
        )
        assert rc == 0 and c_code is not None, "simd_par failed to compile"
        assert "ZC_PAR_MAX_WORKERS" in c_code, "expected persistent multi-core worker pool"
        # Verify canonical `:=` `off := blk * 16` SIMD fast path has 0 slice bounds checks!
        fn_start = c_code.index("zc_fn_simd_xor_canon(")
        fn_body = c_code[fn_start : c_code.index("zc_fn_par_scale_and_sum(", fn_start)]
        fast_loop_end = fn_body.index("} else {") if "} else {" in fn_body else len(fn_body)
        assert "zc_rt_check_slice" not in fn_body[:fast_loop_end], (
            "expected 0 zc_rt_check_slice in canonical `:=` SIMD fast-path loop"
        )
        # Verify `par for` & `par reduce` workers hoisted ZC_RESTRICT pointers
        assert "zc_par_for_fn_1(" in c_code
        pf_idx = c_code.index("zc_par_for_fn_1(")
        pf_body = c_code[pf_idx : c_code.index("\n}\n", pf_idx)]
        assert "ZC_RESTRICT" in pf_body, "expected ZC_RESTRICT hoisted in `par for` worker"
        pr_idx = c_code.index("zc_par_red_fn_2(")
        pr_body = c_code[pr_idx : c_code.index("\n}\n", pr_idx)]
        assert "ZC_RESTRICT" in pr_body, "expected ZC_RESTRICT hoisted in `par reduce` worker"

        exe = bin_out if bin_out.exists() else tmp / "simd_par.exe"
        run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)
        assert run.returncode == 0, f"simd_par failed rc={run.returncode}: {run.stderr}"

        # Dry-compile no-atomics fallback path (MSVC / __STDC_NO_ATOMICS__ portability)
        host_cc = detect_c_compiler()
        if sys.platform != "win32" and host_cc in ("gcc", "clang"):
            fb_obj = tmp / "no_atomics.o"
            fb = subprocess.run(
                [
                    host_cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                    "-DZC_PAR_FORCE_NO_ATOMICS=1",
                    f"-I{REPO_ROOT / 'csrc'}", "-c", str(c_out), "-o", str(fb_obj),
                ],
                capture_output=True, text=True, timeout=30,
            )
            assert fb.returncode == 0, f"no-atomics fallback compile failed:\n{fb.stderr}"

        # Verify `pub extern "C" fn` with `mut out: Struct` (`by_ref` -> `Struct *out`)
        cabi_lib_src = """\
pub struct OutPair {
    pub lo: u16
    pub hi: u16
}

pub extern "C" fn zc_decode_pair(const inp: u8[], mut out: OutPair) -> i32 {
    cold if inp.len < 4 => return -1i32
    out.lo = read_u16_be(inp, 0)
    out.hi = read_u16_be(inp, 2)
    0i32
}
"""
        lib_a = tmp / "libpair.a"
        lib_h = tmp / "libpair.h"
        rc_l, _, _, _ = compile_source(
            cabi_lib_src,
            filename=str(tmp / "pair.zc"),
            emit_lib=True,
            emit_header_path=str(lib_h),
            out_bin=str(lib_a),
            opt="O3",
            strict_syntax=True,
        )
        assert rc_l == 0 and lib_h.exists() and lib_a.exists()
        h_txt = lib_h.read_text(encoding="utf-8")
        assert "OutPair *out" in h_txt, f"expected `OutPair *out` in C header:\n{h_txt}"
        cons_c = tmp / "cons.c"
        cons_c.write_text(
            '#include "libpair.h"\n'
            "int main(void) {\n"
            "    uint8_t b[4] = {0x12u, 0x34u, 0xABu, 0xCDu};\n"
            "    OutPair p = {0u, 0u};\n"
            "    if (zc_decode_pair((ZcSlice_u8){b, 4u}, &p) != 0) return 1;\n"
            "    return (p.lo == 0x1234u && p.hi == 0xABCDu) ? 0 : 2;\n"
            "}\n",
            encoding="utf-8",
        )
        cons_bin = tmp / "cons"
        cc_cmd = (
            [host_cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
             f"-I{tmp}", str(cons_c), str(lib_a), "-o", str(cons_bin)]
            + link_libs_for_compiler(host_cc)
        )
        c_proc = subprocess.run(cc_cmd, capture_output=True, text=True, timeout=30)
        assert c_proc.returncode == 0, f"C consumer failed:\n{c_proc.stderr}"
        cons_exe = cons_bin if cons_bin.exists() else tmp / "cons.exe"
        r_cons = subprocess.run([str(cons_exe)], capture_output=True, text=True, timeout=30)
        assert r_cons.returncode == 0, f"C consumer exit {r_cons.returncode}"

    print("[PASS] ZC 5.1 canonical `:=` SIMD BCE, worker BCE + persistent pool, and C-ABI `mut` struct")


def test_zero_float_in_exact_modules() -> None:
    """Ensure zero `float(` calls in LSP, formatter, strict_syntax, and AARA verifier (plus zero float literals in strict_syntax)."""
    for rel in (
        "zclang/lsp_server.py",
        "zclang/formatter.py",
        "zclang/strict_syntax.py",
        "zclang/aara_verifier.py",
    ):
        src = (REPO_ROOT / rel).read_text(encoding="utf-8")
        assert "float(" not in src, f"forbidden `float(` found in {rel}"
        tree = py_ast.parse(src, filename=rel)
        for node in py_ast.walk(tree):
            if isinstance(node, py_ast.Call) and isinstance(node.func, py_ast.Name) and node.func.id == "float":
                raise AssertionError(f"forbidden AST `float()` call found in {rel}:{node.lineno}")
            if rel == "zclang/strict_syntax.py" and isinstance(node, py_ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"forbidden float literal found in {rel}:{node.lineno}")
    print("[PASS] zero `float(` / float literals AST check in lsp_server.py, formatter.py, strict_syntax.py, aara_verifier.py")


def main() -> int:
    test_formatter_all_examples_and_stdlib()
    test_formatter_messy_zc_edge_cases()
    test_vscode_extension_files()
    test_lsp_server_e2e()
    test_lsp_regressions_and_edge_cases()
    test_strict_syntax_checker()
    test_lsp_code_actions_e2e()
    test_cli_zc_fmt_and_lsp()
    test_contracts_compiler_fmt_and_lsp()
    test_zc40_debug_lines_and_dwarf()
    test_zc40_backends_zig_clang_compcert_and_manifest()
    test_zc40_safe_restrict_and_exclusivity_e2012()
    test_zc50_par_for_and_par_reduce()
    test_zc51_simd_bce_par_pool_and_cabi_byref()
    test_zero_float_in_exact_modules()
    print("ALL ZC LSP & FORMATTER TESTS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
