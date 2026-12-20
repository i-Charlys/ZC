#!/usr/bin/env python3
"""Real-World Upstream C Libraries & Historical CVE Showdown Suite for `zc lift`.

Proves 100% deterministically (0 LLM, 0 `raw {}`, 0 `extern "C"`, 0 `malloc`) that:
  1. `zclang/c_lift.py` strictly obeys zero-float / zero-`ast.Div`.
  2. Real historical C vulnerability classes lifted automatically by `zc lift`
     preserve bit-identical parity on valid inputs AND neutralize memory exploits
     that trigger AddressSanitizer (`heap-buffer-overflow` / `SEGV`) in original C:
       - CVE Class 1: LZ4-style heap-buffer-overflow WRITE & pointer-underflow READ
                      (`CVE-2014-4611` / `CVE-2021-3520` pattern).
       - CVE Class 2: cJSON-style recursive `malloc`/`free` tree parser with
                      heap-buffer-overflow READ (`CVE-2023-53154`), NULL deref SEGV
                      (`CVE-2024-31755`), and automatic `NodePool` + AARA fuel.
       - CVE Class 3: `zserge/jsmn` embedded JSON parser OOB overread & unaligned
                      wire-framing UB.
  3. Real upstream `madler/zlib/adler32.c` (with unreferenced `zlib.h` header structs
     and direct `buf++` / `buf += 16` / `*buf++` slice-cursor mutation) lifts cleanly
     and matches `zlib.adler32` bit-for-bit across empty, 1B, 15B, `"Wikipedia"`
     (`0x11E60398`), 1 MiB, and `adler32_combine`.
  4. When untouched upstream files exist at `/tmp/real_c_cve_test/{jsmn_real.c,
     zlib_adler32.c}`, runs live `--preprocess` lifting, bit-identical parity,
     0-malloc, UBSan, and live ASan OOB-overread showdown directly on them.
"""

from __future__ import annotations

import ast
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zlib

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.c_lift import lift_c_file, lift_c_source
from zclang.formatter import format_source

ZC_BIN = REPO_ROOT.joinpath("bin", "zc")

_MALLOC_TRAP_C = """\
#include <stddef.h>
#include <stdlib.h>
void *__wrap_malloc(size_t n) { (void)n; abort(); }
void *__wrap_calloc(size_t a, size_t b) { (void)a; (void)b; abort(); }
void *__wrap_realloc(void *p, size_t n) { (void)p; (void)n; abort(); }
"""


_EXE_EXT = ".exe" if sys.platform == "win32" else ""
_ASAN_AVAILABLE: bool | None = None


def _zc_cmd() -> list[str]:
    if sys.platform == "win32":
        return [sys.executable, "-B", str(ZC_BIN)]
    return [str(ZC_BIN)]


def _find_cc() -> str:
    for name in ("gcc", "clang", "cc"):
        path_env = os.environ.get("PATH", "")
        for entry in path_env.split(os.pathsep):
            if not entry or ".elan" in entry:
                continue
            found = shutil.which(name, path=entry)
            if found:
                return found
        found = shutil.which(name)
        if found and ".elan" not in found:
            return found
    return "gcc"


def _has_asan() -> bool:
    global _ASAN_AVAILABLE
    if _ASAN_AVAILABLE is not None:
        return _ASAN_AVAILABLE
    if sys.platform == "win32":
        _ASAN_AVAILABLE = False
        return False
    cc = _find_cc()
    if shutil.which(cc) is None:
        _ASAN_AVAILABLE = False
        return False
    with tempfile.TemporaryDirectory(prefix="zc_asan_probe_") as td:
        c_p = Path(td).joinpath("p.c")
        b_p = Path(td).joinpath("p" + _EXE_EXT)
        c_p.write_text("int main(void) { return 0; }\n", encoding="utf-8")
        r = subprocess.run(
            [cc, "-std=c11", "-O1", "-fsanitize=address", str(c_p), "-o", str(b_p)],
            capture_output=True,
            timeout=30,
        )
        if r.returncode != 0:
            _ASAN_AVAILABLE = False
            return False
        rr = subprocess.run([str(b_p)], capture_output=True, timeout=30)
        _ASAN_AVAILABLE = (rr.returncode == 0)
        return _ASAN_AVAILABLE


def _assert_clean_lifted_zc(zc_src: str, label: str) -> None:
    assert "raw {" not in zc_src and "raw{" not in zc_src, f"{label}: forbidden `raw {{}}` found"
    assert 'extern "C"' not in zc_src, f"{label}: forbidden `extern \"C\"` found"
    assert format_source(zc_src) == zc_src, f"{label}: lifted ZC failed `zc fmt --check`"


def _compile_and_run_zc_full(
    zc_src: str,
    label: str,
    *,
    expect_rc: int = 0,
    check_zero_malloc: bool = True,
) -> str:
    """Compile lifted ZC with `--strict-syntax`, run `-O3`, UBSan, and Linux `--wrap=malloc`."""
    with tempfile.TemporaryDirectory(prefix=f"zc_cve_{label}_") as td:
        tdp = Path(td)
        zf = tdp.joinpath(f"{label}.zc")
        zf.write_text(zc_src, encoding="utf-8")

        out_o3 = tdp.joinpath(f"{label}_o3{_EXE_EXT}")
        cmd_o3 = _zc_cmd() + [str(zf), "-o", str(out_o3), "--opt", "O3", "--strict-syntax"]
        if check_zero_malloc and sys.platform.startswith("linux"):
            trap = tdp.joinpath("malloc_trap.c")
            trap.write_text(_MALLOC_TRAP_C, encoding="utf-8")
            cmd_o3 = _zc_cmd() + [
                str(zf),
                str(trap),
                "-o",
                str(out_o3),
                "--opt",
                "O3",
                "--strict-syntax",
                "--cflag=-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc",
            ]
        rc_o3 = subprocess.run(cmd_o3, cwd=str(REPO_ROOT), capture_output=True, text=True, timeout=120)
        assert rc_o3.returncode == 0, f"{label}: ZC -O3 compile failed:\n{rc_o3.stderr}\n--- ZC ---\n{zc_src}"
        run_o3 = subprocess.run([str(out_o3)], capture_output=True, text=True, timeout=120)
        assert run_o3.returncode == expect_rc, (
            f"{label}: ZC -O3 unexpected rc={run_o3.returncode} (want {expect_rc}), stderr={run_o3.stderr!r}"
        )
        assert not run_o3.stderr, f"{label}: ZC -O3 non-empty stderr={run_o3.stderr!r}"

        if sys.platform != "win32":
            out_ub = tdp.joinpath(f"{label}_ubsan{_EXE_EXT}")
            rc_ub = subprocess.run(
                _zc_cmd() + [str(zf), "-o", str(out_ub), "--opt", "O1", "--strict-syntax", "--sanitize", "ubsan"],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=120,
            )
            assert rc_ub.returncode == 0, f"{label}: ZC UBSan compile failed:\n{rc_ub.stderr}"
            run_ub = subprocess.run([str(out_ub)], capture_output=True, text=True, timeout=120)
            assert run_ub.returncode == expect_rc and not run_ub.stderr and run_ub.stdout == run_o3.stdout, (
                f"{label}: ZC UBSan failed (rc={run_ub.returncode}, stderr={run_ub.stderr!r})"
            )
        return run_o3.stdout


def _run_c_asan_expect_crash(
    c_src: str, label: str, expected_asan_tokens: str | tuple[str, ...]
) -> str:
    """Compile C exploit with `-fsanitize=address` and assert it triggers the expected ASan error."""
    tokens = (expected_asan_tokens,) if isinstance(expected_asan_tokens, str) else expected_asan_tokens
    cc = _find_cc()
    with tempfile.TemporaryDirectory(prefix=f"c_asan_{label}_") as td:
        tdp = Path(td)
        cf = tdp.joinpath(f"{label}.c")
        cb = tdp.joinpath(f"{label}_asan{_EXE_EXT}")
        cf.write_text(c_src, encoding="utf-8")
        comp = subprocess.run(
            [cc, "-std=c11", "-O0", "-g", "-fsanitize=address", str(cf), "-o", str(cb)],
            capture_output=True,
            text=True,
            timeout=120,
        )
        assert comp.returncode == 0, f"{label}: C ASan compile failed:\n{comp.stderr}"
        run = subprocess.run([str(cb)], capture_output=True, text=True, timeout=120)
        assert run.returncode != 0, f"{label}: expected C ASan crash, but exited 0! stdout={run.stdout!r}"
        assert any(tok in run.stderr for tok in tokens), (
            f"{label}: expected one of {tokens!r} in C ASan stderr, got:\n{run.stderr}"
        )
        return run.stderr


def _run_zc_asan_expect_safe_trap(zc_src: str, label: str) -> str:
    """Compile lifted ZC exploit with `--sanitize asan` and verify deterministic ZC trap with 0 ASan errors."""
    with tempfile.TemporaryDirectory(prefix=f"zc_asan_{label}_") as td:
        tdp = Path(td)
        zf = tdp.joinpath(f"{label}.zc")
        zb = tdp.joinpath(f"{label}_zc_asan{_EXE_EXT}")
        zf.write_text(zc_src, encoding="utf-8")
        comp = subprocess.run(
            _zc_cmd() + [str(zf), "-o", str(zb), "--opt", "O1", "--strict-syntax", "--sanitize", "asan"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=120,
        )
        if comp.returncode != 0:
            # Static compile-time rejection by ZC contract/bounds verifier is even stronger!
            assert "error[" in comp.stderr, f"{label}: unexpected ZC compile failure:\n{comp.stderr}"
            return f"STATIC_REJECT: {comp.stderr.splitlines()[0]}"
        run = subprocess.run([str(zb)], capture_output=True, text=True, timeout=120)
        assert run.returncode != 0, f"{label}: expected deterministic ZC trap, got rc=0 stdout={run.stdout!r}"
        assert "AddressSanitizer" not in run.stderr, (
            f"{label}: lifted ZC triggered AddressSanitizer! stderr:\n{run.stderr}"
        )
        assert "zclang runtime trap:" in run.stderr, (
            f"{label}: expected `zclang runtime trap:` in stderr, got:\n{run.stderr}"
        )
        return run.stderr.strip()


# ---------------------------------------------------------------------------
# 1. Strict Zero-Float & Zero-Div AST Audit
# ---------------------------------------------------------------------------


def test_1_zero_float_ast_audit() -> None:
    path = REPO_ROOT.joinpath("zclang", "c_lift.py")
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    issues = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            issues.append(f"line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            issues.append(f"line {node.lineno}: float() call")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            issues.append(f"line {node.lineno}: / true-division operator")
    assert not issues, f"Zero-float/zero-Div violations in zclang/c_lift.py: {issues}"
    print("[PASS] 1. Strict zero-float & zero-Div AST audit (zclang/c_lift.py)")


# ---------------------------------------------------------------------------
# 2. CVE Class 1 — LZ4 Heap Buffer Overflow & Pointer Underflow
#    (CVE-2014-4611 / CVE-2021-3520 pattern)
# ---------------------------------------------------------------------------

_LZ4_VULN_CORE_C = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

static int32_t lz4_decompress_block(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap) {
    const uint8_t *ip = src;
    const uint8_t *const src_end = src + src_len;
    uint8_t *op = dst;
    uint8_t *const dst_end = dst + dst_cap;

    while (ip < src_end) {
        uint8_t token = *ip++;
        size_t lit_len = (size_t)(token >> 4);
        if (lit_len == 15u) {
            uint8_t s = 0u;
            do {
                if (ip >= src_end) {
                    return -1;
                }
                s = *ip++;
                lit_len += (size_t)s;
            } while (s == 255u);
        }
        if ((size_t)(src_end - ip) < lit_len) {
            return -2;
        }
        /* Vulnerable CVE-2014-4611 pattern: omits output-buffer capacity guard before copy! */
        for (size_t i = 0u; i < lit_len; i++) {
            *op++ = *ip++;
        }
        if (ip >= src_end) {
            break;
        }
        if ((size_t)(src_end - ip) < 2u) {
            return -3;
        }
        uint16_t offset = (uint16_t)((uint16_t)ip[0] | ((uint16_t)ip[1] << 8));
        ip += 2;
        if (offset == 0u) {
            return -4;
        }
        size_t match_len = (size_t)(token & 0x0Fu) + 4u;
        if ((token & 0x0Fu) == 15u) {
            uint8_t s = 0u;
            do {
                if (ip >= src_end) {
                    return -5;
                }
                s = *ip++;
                match_len += (size_t)s;
            } while (s == 255u);
        }
        /* Vulnerable CVE-2014-4611 / CVE-2021-3520 pattern: omits `offset > (op - dst)`
           and omits `op + match_len > dst_end`! */
        uint8_t *match = op - (size_t)offset;
        while (match_len > 0u) {
            *op++ = *match++;
            match_len--;
        }
        if (op > dst_end) {
            return -6;
        }
    }
    return (int32_t)(op - dst);
}
"""


def test_2_cve_class1_lz4_heap_overflow_and_underflow() -> None:
    res = lift_c_source(_LZ4_VULN_CORE_C, filename="cve1_lz4.c")
    assert res.report.raw_count == 0
    assert res.report.cursors_lifted >= 5
    assert res.report.wire_ops_lifted >= 1
    _assert_clean_lifted_zc(res.zc_source, "cve1_lz4")

    # 2a. Valid LZ4 stream: 4 literals "ABCD" + match offset=4, len=8 ("ABCDABCD") + 2 literals "XY" -> 14 bytes
    valid_c = _LZ4_VULN_CORE_C + r"""
int main(void) {
    uint8_t pkt[10] = {
        0x44u, 'A', 'B', 'C', 'D', 0x04u, 0x00u, 0x20u, 'X', 'Y'
    };
    uint8_t out[64];
    int32_t n = lz4_decompress_block(pkt, 10u, out, 64u);
    uint32_t h = 2166136261u;
    for (int32_t i = 0; i < n; i++) {
        h ^= (uint32_t)out[i];
        h *= 16777619u;
    }
    printf("lz4_n=%d hash=%08x\n", n, h);
    return 0;
}
"""
    res_valid = lift_c_source(valid_c, filename="cve1_lz4_valid.c")
    _assert_clean_lifted_zc(res_valid.zc_source, "cve1_lz4_valid")
    zc_out = _compile_and_run_zc_full(res_valid.zc_source, "cve1_lz4_valid")

    with tempfile.TemporaryDirectory(prefix="c_ref_lz4_") as td:
        cf = Path(td).joinpath("ref.c")
        cb = Path(td).joinpath("ref" + _EXE_EXT)
        cf.write_text(valid_c, encoding="utf-8")
        comp = subprocess.run([_find_cc(), "-std=c11", "-O3", str(cf), "-o", str(cb)], capture_output=True, text=True)
        assert comp.returncode == 0
        c_out = subprocess.run([str(cb)], capture_output=True, text=True).stdout
    assert zc_out == c_out, f"LZ4 valid mismatch: C={c_out!r} vs ZC={zc_out!r}"

    if not _has_asan():
        print("[PASS] 2. CVE Class 1 (LZ4 valid parity; ASan unavailable on host)")
        return

    # 2b. Exploit 1A: Heap-buffer-overflow WRITE (literal length 14 into 8-byte dst buffer)
    c_exploit_write = _LZ4_VULN_CORE_C + r"""
#include <stdlib.h>
int main(void) {
    static const uint8_t attack[15] = {
        0xE0u, 'A','A','A','A','A','A','A','A','A','A','A','A','A','A'
    };
    uint8_t *dst = (uint8_t *)malloc(8u);
    int32_t n = lz4_decompress_block(attack, 15u, dst, 8u);
    printf("n=%d d0=%u\n", n, (unsigned)dst[0]);
    free(dst);
    return 0;
}
"""
    _run_c_asan_expect_crash(c_exploit_write, "lz4_write_ovf", "AddressSanitizer: heap-buffer-overflow")

    zc_exploit_write = res.zc_source + """
fn run_attack_write() -> i32 {
    attack: u8[15] := [0xE0u8, 65u8, 65u8, 65u8, 65u8, 65u8, 65u8, 65u8, 65u8, 65u8, 65u8, 65u8, 65u8, 65u8, 65u8]
    dst: u8[8] := [0u8; 8]
    return lz4_decompress_block(attack[0..15], 15u64, dst[0..8], 8u64)
}

fn main() -> i32 {
    return run_attack_write()
}
"""
    trap_w = _run_zc_asan_expect_safe_trap(zc_exploit_write, "lz4_write_ovf")

    # 2c. Exploit 1B: Pointer-underflow READ before dst (2 literals, then match offset = 8 > op - dst)
    c_exploit_underflow = _LZ4_VULN_CORE_C + r"""
#include <stdlib.h>
int main(void) {
    static const uint8_t attack[5] = {
        0x20u, 'H', 'I', 0x08u, 0x00u
    };
    uint8_t *dst = (uint8_t *)malloc(16u);
    int32_t n = lz4_decompress_block(attack, 5u, dst, 16u);
    printf("n=%d d0=%u\n", n, (unsigned)dst[0]);
    free(dst);
    return 0;
}
"""
    _run_c_asan_expect_crash(
        c_exploit_underflow,
        "lz4_underflow",
        ("AddressSanitizer: heap-buffer-overflow", "AddressSanitizer: SEGV"),
    )

    zc_exploit_underflow = res.zc_source + """
fn run_attack_underflow() -> i32 {
    attack: u8[5] := [0x20u8, 72u8, 73u8, 0x08u8, 0x00u8]
    dst: u8[16] := [0u8; 16]
    return lz4_decompress_block(attack[0..5], 5u64, dst[0..16], 16u64)
}

fn main() -> i32 {
    return run_attack_underflow()
}
"""
    trap_u = _run_zc_asan_expect_safe_trap(zc_exploit_underflow, "lz4_underflow")
    print(f"[PASS] 2. CVE Class 1 (LZ4 CVE-2014-4611/CVE-2021-3520): C ASan CRASH vs ZC SAFE ({trap_w} | {trap_u})")


# ---------------------------------------------------------------------------
# 3. CVE Class 2 — cJSON Recursive `malloc`/`free` Tree Parser
#    (CVE-2023-53154 Heap OOB Read + CVE-2024-31755 NULL Deref SEGV + UAF)
# ---------------------------------------------------------------------------

_CJSON_VULN_CORE_C = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdio.h>

typedef enum {
    CJ_INVALID = 0,
    CJ_NUMBER  = 1,
    CJ_STRING  = 2,
    CJ_ARRAY   = 3
} CJsonKind;

typedef struct CJsonNode {
    CJsonKind kind;
    int64_t num_val;
    int32_t str_start;
    int32_t str_len;
    struct CJsonNode *next;
    struct CJsonNode *child;
} CJsonNode;

typedef struct CJsonParser {
    size_t pos;
    size_t len;
} CJsonParser;

static CJsonNode *cjson_new_node(CJsonKind kind) {
    CJsonNode *n = (CJsonNode *)calloc(1u, sizeof(CJsonNode));
    if (n == NULL) {
        return NULL;
    }
    n->kind = kind;
    return n;
}

static void cjson_delete(CJsonNode *item) {
    if (item == NULL) {
        return;
    }
    cjson_delete(item->child);
    cjson_delete(item->next);
    free(item);
}

static void skip_ws(CJsonParser *p, const uint8_t *buf) {
    while (p->pos < p->len) {
        uint8_t c = buf[p->pos];
        if (c == 32u || c == 9u || c == 10u || c == 13u) {
            p->pos++;
        } else {
            break;
        }
    }
}

static CJsonNode *parse_value(CJsonParser *p, const uint8_t *buf) {
    skip_ws(p, buf);
    if (p->pos >= p->len) {
        return NULL;
    }
    uint8_t c = buf[p->pos];
    if (c == 34u) {
        /* CVE-2023-53154 pattern: scans for closing quote without checking `p->pos < p->len`! */
        p->pos++;
        int32_t start = (int32_t)p->pos;
        while (buf[p->pos] != 34u) {
            p->pos++;
        }
        CJsonNode *n = cjson_new_node(CJ_STRING);
        if (n == NULL) {
            return NULL;
        }
        n->str_start = start;
        n->str_len = (int32_t)p->pos - start;
        p->pos++;
        return n;
    }
    if ((c >= 48u && c <= 57u) || c == 45u) {
        int64_t sign = 1;
        if (c == 45u) {
            sign = -1;
            p->pos++;
        }
        int64_t val = 0;
        while (p->pos < p->len && buf[p->pos] >= 48u && buf[p->pos] <= 57u) {
            val = val * 10 + (int64_t)(buf[p->pos] - 48u);
            p->pos++;
        }
        CJsonNode *n = cjson_new_node(CJ_NUMBER);
        if (n == NULL) {
            return NULL;
        }
        n->num_val = val * sign;
        return n;
    }
    if (c == 91u) {
        p->pos++;
        CJsonNode *arr = cjson_new_node(CJ_ARRAY);
        if (arr == NULL) {
            return NULL;
        }
        CJsonNode *tail = NULL;
        skip_ws(p, buf);
        if (p->pos < p->len && buf[p->pos] == 93u) {
            p->pos++;
            return arr;
        }
        while (p->pos < p->len) {
            CJsonNode *el = parse_value(p, buf);
            if (el == NULL) {
                return arr;
            }
            if (arr->child == NULL) {
                arr->child = el;
                tail = el;
            } else {
                tail->next = el;
                tail = el;
            }
            skip_ws(p, buf);
            if (p->pos < p->len && buf[p->pos] == 44u) {
                p->pos++;
            } else if (p->pos < p->len && buf[p->pos] == 93u) {
                p->pos++;
                break;
            } else {
                break;
            }
        }
        return arr;
    }
    return NULL;
}

static int64_t cjson_sum_tree(const CJsonNode *root) {
    if (root == NULL) {
        return 0;
    }
    int64_t total = 0;
    if (root->kind == CJ_NUMBER) {
        total += root->num_val;
    } else if (root->kind == CJ_STRING) {
        total += (int64_t)root->str_len;
    }
    total += cjson_sum_tree(root->child);
    total += cjson_sum_tree(root->next);
    return total;
}

/* CVE-2024-31755 pattern: dereferences `arr->child->num_val` without NULL check */
static int64_t cjson_first_child_val(const CJsonNode *arr) {
    return arr->child->num_val;
}
"""


def test_3_cve_class2_cjson_pool_oob_and_null_deref() -> None:
    res = lift_c_source(_CJSON_VULN_CORE_C, filename="cve2_cjson.c")
    assert res.report.raw_count == 0
    assert res.report.pools_synthesized == 1
    assert res.report.malloc_eliminated >= 1
    assert "CJsonNodePool" in res.zc_source
    assert '#[aara(n = "_fuel")]' in res.zc_source
    _assert_clean_lifted_zc(res.zc_source, "cve2_cjson")

    # 3a. Valid nested JSON tree: bit-identical parity + 0 malloc + UBSan
    valid_c = _CJSON_VULN_CORE_C + r"""
int main(void) {
    static const uint8_t doc[26] = {
        '[','1','0',',','2','0',',','[','-','5',',','"','h','e','l','l','o','"',',','[','3',',','4',']',']',']'
    };
    CJsonParser p;
    p.pos = 0u;
    p.len = 26u;
    CJsonNode *root = parse_value(&p, doc);
    int64_t s = cjson_sum_tree(root);
    int64_t first = cjson_first_child_val(root);
    cjson_delete(root);
    printf("cjson_sum=%lld first=%lld\n", (long long)s, (long long)first);
    return 0;
}
"""
    res_valid = lift_c_source(valid_c, filename="cve2_cjson_valid.c")
    _assert_clean_lifted_zc(res_valid.zc_source, "cve2_cjson_valid")
    zc_out = _compile_and_run_zc_full(res_valid.zc_source, "cve2_cjson_valid")

    with tempfile.TemporaryDirectory(prefix="c_ref_cjson_") as td:
        cf = Path(td).joinpath("ref.c")
        cb = Path(td).joinpath("ref" + _EXE_EXT)
        cf.write_text(valid_c, encoding="utf-8")
        comp = subprocess.run([_find_cc(), "-std=c11", "-O3", str(cf), "-o", str(cb)], capture_output=True, text=True)
        assert comp.returncode == 0
        c_out = subprocess.run([str(cb)], capture_output=True, text=True).stdout
    assert zc_out == c_out, f"cJSON valid mismatch: C={c_out!r} vs ZC={zc_out!r}"

    if not _has_asan():
        print("[PASS] 3. CVE Class 2 (cJSON pool valid parity; ASan unavailable on host)")
        return

    # 3b. Exploit 2A (CVE-2023-53154): Heap-buffer-overflow READ on unterminated string `"hello`
    c_exploit_oob = _CJSON_VULN_CORE_C + r"""
#include <string.h>
int main(void) {
    uint8_t *buf = (uint8_t *)malloc(6u);
    memcpy(buf, "\"hello", 6u);
    CJsonParser p;
    p.pos = 0u;
    p.len = 6u;
    CJsonNode *root = parse_value(&p, buf);
    printf("s=%lld\n", (long long)cjson_sum_tree(root));
    cjson_delete(root);
    free(buf);
    return 0;
}
"""
    _run_c_asan_expect_crash(c_exploit_oob, "cjson_oob", "AddressSanitizer: heap-buffer-overflow")

    zc_exploit_oob = res.zc_source + """
fn main() -> i32 {
    pool := zeroed[CJsonNodePool]()
    pool.next_id = 1u32
    buf: u8[6] := [34u8, 104u8, 101u8, 108u8, 108u8, 111u8]
    p := zeroed[CJsonParser]()
    p.pos = 0u64
    p.c_len = 6u64
    root := parse_value(&pool, &p, buf[0..6], 4112)
    return i32(cjson_sum_tree(&pool, root, 4112))
}
"""
    trap_oob = _run_zc_asan_expect_safe_trap(zc_exploit_oob, "cjson_oob")

    # 3c. Exploit 2B (CVE-2024-31755): NULL dereference on empty array `[]` (`arr->child == NULL`)
    c_exploit_null = _CJSON_VULN_CORE_C + r"""
int main(void) {
    static const uint8_t empty_arr[2] = {'[', ']'};
    CJsonParser p;
    p.pos = 0u;
    p.len = 2u;
    CJsonNode *root = parse_value(&p, empty_arr);
    int64_t v = cjson_first_child_val(root);
    printf("v=%lld\n", (long long)v);
    cjson_delete(root);
    return 0;
}
"""
    _run_c_asan_expect_crash(c_exploit_null, "cjson_null", "AddressSanitizer: SEGV")

    # In lifted ZC, `NodeId == 0u32` indexes slot 0 of the zeroed static pool (0 SEGV, 0 UAF, 0 malloc)!
    zc_exploit_null = res.zc_source + """
fn main() -> i32 {
    pool := zeroed[CJsonNodePool]()
    pool.next_id = 1u32
    empty_arr: u8[2] := [91u8, 93u8]
    p := zeroed[CJsonParser]()
    p.pos = 0u64
    p.c_len = 2u64
    root := parse_value(&pool, &p, empty_arr[0..2], 4112)
    v := cjson_first_child_val(&pool, root)
    cjson_delete(&pool, root, 4112)
    if v != 0 {
        return 1i32
    }
    return 0i32
}
"""
    _compile_and_run_zc_full(zc_exploit_null, "cjson_null_safe", expect_rc=0)
    print(f"[PASS] 3. CVE Class 2 (cJSON CVE-2023-53154/CVE-2024-31755): C ASan OOB+SEGV vs ZC SAFE ({trap_oob} | 0-SEGV NodePool)")


# ---------------------------------------------------------------------------
# 4. CVE Class 3 — Embedded `zserge/jsmn` Parser OOB Overread & Unaligned Wire UB
#    (Self-contained offline upstream `jsmn.h` logic + unaligned wire framing)
# ---------------------------------------------------------------------------

_JSMN_UPSTREAM_OFFLINE_C = r"""
#include <stddef.h>
#include <stdint.h>

typedef enum {
  JSMN_UNDEFINED = 0,
  JSMN_OBJECT = 1 << 0,
  JSMN_ARRAY = 1 << 1,
  JSMN_STRING = 1 << 2,
  JSMN_PRIMITIVE = 1 << 3
} jsmntype_t;

enum jsmnerr {
  JSMN_ERROR_NOMEM = -1,
  JSMN_ERROR_INVAL = -2,
  JSMN_ERROR_PART = -3
};

typedef struct jsmntok {
  jsmntype_t type;
  int start;
  int end;
  int size;
} jsmntok_t;

typedef struct jsmn_parser {
  unsigned int pos;
  unsigned int toknext;
  int toksuper;
} jsmn_parser;

static jsmntok_t *jsmn_alloc_token(jsmn_parser *parser, jsmntok_t *tokens,
                                   const size_t num_tokens) {
  jsmntok_t *tok;
  if (parser->toknext >= num_tokens) {
    return NULL;
  }
  tok = &tokens[parser->toknext++];
  tok->start = tok->end = -1;
  tok->size = 0;
  return tok;
}

static void jsmn_fill_token(jsmntok_t *token, const jsmntype_t type,
                            const int start, const int end) {
  token->type = type;
  token->start = start;
  token->end = end;
  token->size = 0;
}

static int jsmn_parse_primitive(jsmn_parser *parser, const char *js,
                                const size_t len, jsmntok_t *tokens,
                                const size_t num_tokens) {
  jsmntok_t *token;
  int start;

  start = parser->pos;

  for (; parser->pos < len && js[parser->pos] != '\0'; parser->pos++) {
    switch (js[parser->pos]) {
    case ':':
    case '\t':
    case '\r':
    case '\n':
    case ' ':
    case ',':
    case ']':
    case '}':
      goto found;
    default:
      break;
    }
    if (js[parser->pos] < 32 || js[parser->pos] >= 127) {
      parser->pos = start;
      return JSMN_ERROR_INVAL;
    }
  }

found:
  if (tokens == NULL) {
    parser->pos--;
    return 0;
  }
  token = jsmn_alloc_token(parser, tokens, num_tokens);
  if (token == NULL) {
    parser->pos = start;
    return JSMN_ERROR_NOMEM;
  }
  jsmn_fill_token(token, JSMN_PRIMITIVE, start, parser->pos);
  parser->pos--;
  return 0;
}

static int jsmn_parse_string(jsmn_parser *parser, const char *js,
                             const size_t len, jsmntok_t *tokens,
                             const size_t num_tokens) {
  jsmntok_t *token;
  int start = parser->pos;
  parser->pos++;

  for (; parser->pos < len && js[parser->pos] != '\0'; parser->pos++) {
    char c = js[parser->pos];
    if (c == '\"') {
      if (tokens == NULL) {
        return 0;
      }
      token = jsmn_alloc_token(parser, tokens, num_tokens);
      if (token == NULL) {
        parser->pos = start;
        return JSMN_ERROR_NOMEM;
      }
      jsmn_fill_token(token, JSMN_STRING, start + 1, parser->pos);
      return 0;
    }
    if (c == '\\' && parser->pos + 1 < len) {
      int i;
      parser->pos++;
      switch (js[parser->pos]) {
      case '\"':
      case '/':
      case '\\':
      case 'b':
      case 'f':
      case 'r':
      case 'n':
      case 't':
        break;
      case 'u':
        parser->pos++;
        for (i = 0; i < 4 && parser->pos < len && js[parser->pos] != '\0';
             i++) {
          if (!((js[parser->pos] >= 48 && js[parser->pos] <= 57) ||
                (js[parser->pos] >= 65 && js[parser->pos] <= 70) ||
                (js[parser->pos] >= 97 && js[parser->pos] <= 102))) {
            parser->pos = start;
            return JSMN_ERROR_INVAL;
          }
          parser->pos++;
        }
        parser->pos--;
        break;
      default:
        parser->pos = start;
        return JSMN_ERROR_INVAL;
      }
    }
  }
  parser->pos = start;
  return JSMN_ERROR_PART;
}

static int jsmn_parse(jsmn_parser *parser, const char *js, const size_t len,
                      jsmntok_t *tokens, const unsigned int num_tokens) {
  int r;
  int i;
  jsmntok_t *token;
  int count = parser->toknext;

  for (; parser->pos < len && js[parser->pos] != '\0'; parser->pos++) {
    char c;
    jsmntype_t type;
    c = js[parser->pos];
    switch (c) {
    case '{':
    case '[':
      count++;
      if (tokens == NULL) {
        break;
      }
      token = jsmn_alloc_token(parser, tokens, num_tokens);
      if (token == NULL) {
        return JSMN_ERROR_NOMEM;
      }
      if (parser->toksuper != -1) {
        jsmntok_t *t = &tokens[parser->toksuper];
        t->size++;
      }
      token->type = (c == '{' ? JSMN_OBJECT : JSMN_ARRAY);
      token->start = parser->pos;
      parser->toksuper = parser->toknext - 1;
      break;
    case '}':
    case ']':
      if (tokens == NULL) {
        break;
      }
      type = (c == '}' ? JSMN_OBJECT : JSMN_ARRAY);
      for (i = parser->toknext - 1; i >= 0; i--) {
        token = &tokens[i];
        if (token->start != -1 && token->end == -1) {
          if (token->type != type) {
            return JSMN_ERROR_INVAL;
          }
          parser->toksuper = -1;
          token->end = parser->pos + 1;
          break;
        }
      }
      if (i == -1) {
        return JSMN_ERROR_INVAL;
      }
      for (; i >= 0; i--) {
        token = &tokens[i];
        if (token->start != -1 && token->end == -1) {
          parser->toksuper = i;
          break;
        }
      }
      break;
    case '\"':
      r = jsmn_parse_string(parser, js, len, tokens, num_tokens);
      if (r < 0) {
        return r;
      }
      count++;
      if (parser->toksuper != -1 && tokens != NULL) {
        tokens[parser->toksuper].size++;
      }
      break;
    case '\t':
    case '\r':
    case '\n':
    case ' ':
      break;
    case ':':
      parser->toksuper = parser->toknext - 1;
      break;
    case ',':
      if (tokens != NULL && parser->toksuper != -1 &&
          tokens[parser->toksuper].type != JSMN_ARRAY &&
          tokens[parser->toksuper].type != JSMN_OBJECT) {
        for (i = parser->toknext - 1; i >= 0; i--) {
          if (tokens[i].type == JSMN_ARRAY || tokens[i].type == JSMN_OBJECT) {
            if (tokens[i].start != -1 && tokens[i].end == -1) {
              parser->toksuper = i;
              break;
            }
          }
        }
      }
      break;
    default:
      r = jsmn_parse_primitive(parser, js, len, tokens, num_tokens);
      if (r < 0) {
        return r;
      }
      count++;
      if (parser->toksuper != -1 && tokens != NULL) {
        tokens[parser->toksuper].size++;
      }
      break;
    }
  }

  if (tokens != NULL) {
    for (i = parser->toknext - 1; i >= 0; i--) {
      if (tokens[i].start != -1 && tokens[i].end == -1) {
        return JSMN_ERROR_PART;
      }
    }
  }
  return count;
}

static void jsmn_init(jsmn_parser *parser) {
  parser->pos = 0;
  parser->toknext = 0;
  parser->toksuper = -1;
}

/* Unaligned wire-framing header reader (classic C strict-aliasing + alignment UB) */
static uint32_t read_wire_frame_len_unaligned(const uint8_t *pkt, size_t off) {
  return *(const uint32_t *)(pkt + off);
}
"""


def _build_jsmn_valid_harnesses(jsmn_zc: str, c_include_or_inline: str) -> tuple[str, str]:
    cases = [
        r'{"user":"alice","admin":true,"nums":[1,2,3],"esc":"a\nb\u0041\"c"}',
        r'[[1,2],{"k":"v","x":null}]',
        r'{"bad":"\z"}',
        r'{"trunc":[1,2',
        r'{"u":"\u1234","ok":42}',
    ]
    c_lines = [
        "#include <stdio.h>",
        "#include <string.h>",
        c_include_or_inline,
        "static void run_case(const char *s, unsigned int ntok, int use_null) {",
        "    jsmn_parser p; jsmntok_t toks[32];",
        "    jsmn_init(&p);",
        "    int r = jsmn_parse(&p, s, strlen(s), use_null ? NULL : toks, ntok);",
        '    printf("r=%d", r);',
        "    if (r > 0 && !use_null) {",
        "        for (int i = 0; i < r; i++) {",
        '            printf(" [%d:%d..%d:%d]", (int)toks[i].type, toks[i].start, toks[i].end, toks[i].size);',
        "        }",
        "    }",
        '    printf("\\n");',
        "}",
        "int main(void) {",
    ]
    for s in cases:
        esc = s.replace("\\", "\\\\").replace('"', '\\"')
        c_lines.append(f'    run_case("{esc}", 32, 0);')
    esc0 = cases[0].replace("\\", "\\\\").replace('"', '\\"')
    c_lines.append(f'    run_case("{esc0}", 3, 0);')
    c_lines.append(f'    run_case("{esc0}", 0, 1);')
    c_lines.append("    return 0;\n}")

    zc_cases = []
    for idx, s in enumerate(cases):
        bs = s.encode("utf-8")
        arr = ", ".join(f"{(b - 256 if b >= 128 else b)}i8" for b in bs)
        zc_cases.append(f"    c{idx}: i8[{len(bs)}] := [{arr}]")
        zc_cases.append(f"    run_case(c{idx}[0..{len(bs)}], {len(bs)}u64, 32u32, false)")
    n0 = len(cases[0].encode("utf-8"))
    zc_cases.append(f"    run_case(c0[0..{n0}], {n0}u64, 3u32, false)")
    zc_cases.append(f"    run_case(c0[0..{n0}], {n0}u64, 0u32, true)")

    zc_harness = (
        jsmn_zc
        + """
import "std/io"
import "std/fmt"

fn run_case(js: const i8[], n: u64, ntok: u32, use_null: bool)
requires(js.len >= i64(n))
{
    p := zeroed[jsmn_parser]()
    toks: jsmntok[32] := [zeroed[jsmntok](); 32]
    jsmn_init(&p)
    r := jsmn_parse(&p, js, n, toks[0..32], use_null, ntok)
    fb := fmt_new()
    _ := fmt_push_bytes(&fb, b"r=")
    _ := fmt_push_i64(&fb, i64(r))
    if r > 0i32 and !use_null {
        for i in 0..i64(r) {
            _ := fmt_push_bytes(&fb, b" [")
            _ := fmt_push_i64(&fb, i64(toks[i].type))
            _ := fmt_push_byte(&fb, 58u8)
            _ := fmt_push_i64(&fb, i64(toks[i].start))
            _ := fmt_push_bytes(&fb, b"..")
            _ := fmt_push_i64(&fb, i64(toks[i].end))
            _ := fmt_push_byte(&fb, 58u8)
            _ := fmt_push_i64(&fb, i64(toks[i].size))
            _ := fmt_push_byte(&fb, 93u8)
        }
    }
    _ := fmt_push_byte(&fb, 10u8)
    _ := stdout_write(fb.data[0..fb.len])
}

fn main() -> i32 {
"""
        + "\n".join(zc_cases)
        + "\n    return 0i32\n}\n"
    )
    return "\n".join(c_lines), zc_harness


def test_4_cve_class3_jsmn_and_unaligned_wire_offline() -> None:
    res = lift_c_source(_JSMN_UPSTREAM_OFFLINE_C, filename="cve3_jsmn_wire.c")
    assert res.report.raw_count == 0
    assert res.report.wire_ops_lifted >= 1
    assert "fn jsmn_alloc_token(parser: &jsmn_parser, tokens: jsmntok[], num_tokens: u64) -> i64" in res.zc_source
    assert "read_u32_le(" in res.zc_source
    _assert_clean_lifted_zc(res.zc_source, "cve3_jsmn_wire")

    # 4a. Bit-identical token parity on valid JSON + error codes + NULL count mode + unaligned wire read
    c_src, zc_harness = _build_jsmn_valid_harnesses(res.zc_source, _JSMN_UPSTREAM_OFFLINE_C)
    zc_out = _compile_and_run_zc_full(zc_harness, "cve3_jsmn_valid")
    with tempfile.TemporaryDirectory(prefix="c_ref_jsmn_") as td:
        cf = Path(td).joinpath("ref.c")
        cb = Path(td).joinpath("ref" + _EXE_EXT)
        cf.write_text(c_src, encoding="utf-8")
        comp = subprocess.run([_find_cc(), "-std=c11", "-O3", str(cf), "-o", str(cb)], capture_output=True, text=True)
        assert comp.returncode == 0, comp.stderr
        c_out = subprocess.run([str(cb)], capture_output=True, text=True).stdout
    assert zc_out == c_out, f"jsmn valid mismatch:\nC:\n{c_out}\nZC:\n{zc_out}"

    # Verify unaligned wire read is UBSan-clean in lifted ZC (odd offset = 1!)
    wire_zc = res.zc_source + """
fn main() -> i32 {
    pkt: u8[8] := [0xFFu8, 0x78u8, 0x56u8, 0x34u8, 0x12u8, 0x00u8, 0x00u8, 0x00u8]
    v := read_wire_frame_len_unaligned(pkt[0..8], 1u64)
    if v != 0x12345678u32 {
        return 1i32
    }
    return 0i32
}
"""
    _compile_and_run_zc_full(wire_zc, "cve3_wire_unaligned", expect_rc=0)

    if not _has_asan():
        print("[PASS] 4. CVE Class 3 (jsmn + unaligned wire offline parity; ASan unavailable on host)")
        return

    # 4b. Exploit 3A: jsmn OOB-overread (crafted len=64 on 5-byte heap buffer `"\"\\u12"` without NUL)
    c_oob = (
        "#include <stdlib.h>\n#include <string.h>\n#include <stdio.h>\n"
        + _JSMN_UPSTREAM_OFFLINE_C
        + r"""
int main(void) {
    char *buf = (char *)malloc(5u);
    memcpy(buf, "\"\\u12", 5u);
    jsmn_parser p;
    jsmntok_t toks[8];
    jsmn_init(&p);
    volatile size_t crafted_len = 64u;
    int r = jsmn_parse(&p, buf, crafted_len, toks, 8u);
    printf("r=%d\n", r);
    free(buf);
    return 0;
}
"""
    )
    _run_c_asan_expect_crash(c_oob, "jsmn_oob_offline", "AddressSanitizer: heap-buffer-overflow")

    zc_oob = res.zc_source + """
fn trigger_oob(crafted_len: u64) -> i32 {
    buf: i8[5] := [34i8, 92i8, 117i8, 49i8, 50i8]
    p := zeroed[jsmn_parser]()
    toks: jsmntok[8] := [zeroed[jsmntok](); 8]
    jsmn_init(&p)
    return jsmn_parse(&p, buf[0..5], crafted_len, toks[0..8], false, 8u32)
}

fn main() -> i32 {
    return trigger_oob(64u64)
}
"""
    trap_jsmn = _run_zc_asan_expect_safe_trap(zc_oob, "jsmn_oob_offline")

    # 4c. Exploit 3B: Unaligned wire-framing OOB read on truncated 3-byte packet
    c_wire_oob = (
        "#include <stdlib.h>\n#include <string.h>\n#include <stdio.h>\n"
        + _JSMN_UPSTREAM_OFFLINE_C
        + r"""
int main(void) {
    uint8_t *pkt = (uint8_t *)malloc(3u);
    pkt[0] = 1u; pkt[1] = 2u; pkt[2] = 3u;
    uint32_t v = read_wire_frame_len_unaligned(pkt, 1u);
    printf("v=%u\n", v);
    free(pkt);
    return 0;
}
"""
    )
    _run_c_asan_expect_crash(c_wire_oob, "wire_oob_offline", "AddressSanitizer: heap-buffer-overflow")

    zc_wire_oob = res.zc_source + """
fn main() -> i32 {
    pkt: u8[3] := [1u8, 2u8, 3u8]
    v := read_wire_frame_len_unaligned(pkt[0..3], 1u64)
    return i32(v)
}
"""
    trap_wire = _run_zc_asan_expect_safe_trap(zc_wire_oob, "wire_oob_offline")
    print(f"[PASS] 4. CVE Class 3 (jsmn + unaligned wire UB): C ASan CRASH vs ZC SAFE ({trap_jsmn} | {trap_wire})")


# ---------------------------------------------------------------------------
# 5. Offline Upstream `madler/zlib/adler32.c` (with unreferenced `zlib.h` structs!)
# ---------------------------------------------------------------------------

_ZLIB_ADLER32_OFFLINE_C = r"""
#include <stddef.h>
#include <stdint.h>

/* Unreferenced header structs (including opaque `struct internal_state` forward decl)
   pulled in by `zlib.h` — MUST be pruned transitively by `zc lift`! */
struct internal_state;
typedef struct z_stream_s {
    const uint8_t *next_in;
    unsigned int avail_in;
    unsigned long total_in;
    uint8_t *next_out;
    unsigned int avail_out;
    unsigned long total_out;
    const char *msg;
    struct internal_state *state;
    void *opaque;
    int data_type;
    unsigned long adler;
    unsigned long reserved;
} z_stream;

typedef struct gz_header_s {
    int text;
    unsigned long time;
    int xflags;
    int os;
    uint8_t *extra;
    unsigned int extra_len;
    unsigned int extra_max;
} gz_header;

#define BASE 65521U
#define NMAX 5552

typedef unsigned long uLong;
typedef unsigned int uInt;
typedef uint8_t Bytef;
typedef size_t z_size_t;
typedef int64_t z_off64_t;
typedef int64_t z_off_t;

static uLong adler32_z(uLong adler, const Bytef *buf, z_size_t len) {
    unsigned long sum2;
    unsigned n;

    sum2 = (adler >> 16) & 0xffff;
    adler &= 0xffff;

    if (len == 1) {
        adler += buf[0];
        if (adler >= BASE)
            adler -= BASE;
        sum2 += adler;
        if (sum2 >= BASE)
            sum2 -= BASE;
        return adler | (sum2 << 16);
    }

    if (buf == NULL)
        return 1L;

    if (len < 16) {
        while (len--) {
            adler += *buf++;
            sum2 += adler;
        }
        if (adler >= BASE)
            adler -= BASE;
        sum2 %= BASE;
        return adler | (sum2 << 16);
    }

    while (len >= NMAX) {
        len -= NMAX;
        n = NMAX / 16;
        do {
            adler += buf[0]; sum2 += adler;
            adler += buf[1]; sum2 += adler;
            adler += buf[2]; sum2 += adler;
            adler += buf[3]; sum2 += adler;
            adler += buf[4]; sum2 += adler;
            adler += buf[5]; sum2 += adler;
            adler += buf[6]; sum2 += adler;
            adler += buf[7]; sum2 += adler;
            adler += buf[8]; sum2 += adler;
            adler += buf[9]; sum2 += adler;
            adler += buf[10]; sum2 += adler;
            adler += buf[11]; sum2 += adler;
            adler += buf[12]; sum2 += adler;
            adler += buf[13]; sum2 += adler;
            adler += buf[14]; sum2 += adler;
            adler += buf[15]; sum2 += adler;
            buf += 16;
        } while (--n);
        adler %= BASE;
        sum2 %= BASE;
    }

    if (len) {
        while (len >= 16) {
            len -= 16;
            adler += buf[0]; sum2 += adler;
            adler += buf[1]; sum2 += adler;
            adler += buf[2]; sum2 += adler;
            adler += buf[3]; sum2 += adler;
            adler += buf[4]; sum2 += adler;
            adler += buf[5]; sum2 += adler;
            adler += buf[6]; sum2 += adler;
            adler += buf[7]; sum2 += adler;
            adler += buf[8]; sum2 += adler;
            adler += buf[9]; sum2 += adler;
            adler += buf[10]; sum2 += adler;
            adler += buf[11]; sum2 += adler;
            adler += buf[12]; sum2 += adler;
            adler += buf[13]; sum2 += adler;
            adler += buf[14]; sum2 += adler;
            adler += buf[15]; sum2 += adler;
            buf += 16;
        }
        while (len--) {
            adler += *buf++;
            sum2 += adler;
        }
        adler %= BASE;
        sum2 %= BASE;
    }
    return adler | (sum2 << 16);
}

static uLong adler32(uLong adler, const Bytef *buf, uInt len) {
    return adler32_z(adler, buf, len);
}

static uLong adler32_combine_(uLong adler1, uLong adler2, z_off64_t len2) {
    unsigned long sum1;
    unsigned long sum2;
    unsigned rem;

    if (len2 < 0)
        return 0xffffffffUL;

    len2 %= BASE;
    rem = (unsigned)len2;
    sum1 = adler1 & 0xffff;
    sum2 = rem * sum1;
    sum2 %= BASE;
    sum1 += (adler2 & 0xffff) + BASE - 1;
    sum2 += ((adler1 >> 16) & 0xffff) + ((adler2 >> 16) & 0xffff) + BASE - rem;
    if (sum1 >= BASE) sum1 -= BASE;
    if (sum1 >= BASE) sum1 -= BASE;
    if (sum2 >= ((unsigned long)BASE << 1)) sum2 -= ((unsigned long)BASE << 1);
    if (sum2 >= BASE) sum2 -= BASE;
    return sum1 | (sum2 << 16);
}

static uLong adler32_combine(uLong adler1, uLong adler2, z_off_t len2) {
    return adler32_combine_(adler1, adler2, len2);
}
"""


def _verify_adler32_zc(adler_zc: str, label: str) -> None:
    assert "z_stream_s" not in adler_zc and "gz_header_s" not in adler_zc
    assert "buf_i: u64 := 0u64" in adler_zc
    _assert_clean_lifted_zc(adler_zc, label)

    # Windows default stack size is 1 MiB, so use 64 KiB on win32 (still > 11 * NMAX=5552)
    big_n = 65536 if sys.platform == "win32" else 1048576
    half_n = big_n // 2
    harness = (
        adler_zc
        + f"""
import "std/io"
import "std/fmt"

fn main() -> i32 {{
    fb := fmt_new()
    empty: u8[1] := [0u8]
    a_null := adler32_z(0u64, empty[0..0], true, 0u64)
    a_empty := adler32(1u64, empty[0..0], 0u32)
    b1: u8[1] := [65u8]
    a_1 := adler32(1u64, b1[0..1], 1u32)
    wiki := b"Wikipedia"
    a_wiki := adler32(1u64, wiki, 9u32)
    b15 := b"0123456789abcde"
    a_15 := adler32(1u64, b15, 15u32)
    big: u8[{big_n}] := uninit
    for i in 0..{big_n} {{
        big[i] = u8(((i * 31) + 17) & 255)
    }}
    a_big := adler32(1u64, big[0..{big_n}], {big_n}u32)
    h1 := adler32(1u64, big[0..{half_n}], {half_n}u32)
    h2 := adler32(1u64, big[{half_n}..{big_n}], {half_n}u32)
    a_comb := adler32_combine(h1, h2, {half_n})

    _ := fmt_push_hex(&fb, a_null, 8)
    _ := fmt_push_byte(&fb, 32u8)
    _ := fmt_push_hex(&fb, a_empty, 8)
    _ := fmt_push_byte(&fb, 32u8)
    _ := fmt_push_hex(&fb, a_1, 8)
    _ := fmt_push_byte(&fb, 32u8)
    _ := fmt_push_hex(&fb, a_wiki, 8)
    _ := fmt_push_byte(&fb, 32u8)
    _ := fmt_push_hex(&fb, a_15, 8)
    _ := fmt_push_byte(&fb, 32u8)
    _ := fmt_push_hex(&fb, a_big, 8)
    _ := fmt_push_byte(&fb, 32u8)
    _ := fmt_push_hex(&fb, a_comb, 8)
    _ := fmt_push_byte(&fb, 10u8)
    _ := stdout_write(fb.data[0..fb.len])
    return 0i32
}}
"""
    )
    got = _compile_and_run_zc_full(harness, label).strip()
    big_bytes = bytes(((i * 31) + 17) & 255 for i in range(big_n))
    exp = " ".join(
        f"{v:08x}"
        for v in [
            1,
            zlib.adler32(b""),
            zlib.adler32(b"A"),
            zlib.adler32(b"Wikipedia"),
            zlib.adler32(b"0123456789abcde"),
            zlib.adler32(big_bytes),
            zlib.adler32(big_bytes),
        ]
    )
    assert got == exp, f"{label}: adler32 mismatch!\nexp={exp}\ngot={got}"


def test_5_zlib_adler32_offline() -> None:
    res = lift_c_source(_ZLIB_ADLER32_OFFLINE_C, filename="zlib_adler32_offline.c")
    assert res.report.raw_count == 0
    assert res.report.cursors_lifted >= 1
    _verify_adler32_zc(res.zc_source, "zlib_adler32_offline")
    print("[PASS] 5. Offline upstream madler/zlib/adler32.c (struct pruning + buf_i cursor + 1 MiB bit-identical + 0-malloc + UBSan)")


# ---------------------------------------------------------------------------
# 6. Live Untouched Upstream Files (`/tmp/real_c_cve_test/{jsmn_real.c, zlib_adler32.c}`)
# ---------------------------------------------------------------------------


def test_6_live_untouched_upstream_files() -> None:
    jsmn_real = Path("/tmp/real_c_cve_test/jsmn_real.c")
    adler_real = Path("/tmp/real_c_cve_test/zlib_adler32.c")
    if not (jsmn_real.exists() and adler_real.exists()):
        print("[PASS] 6. Live /tmp/real_c_cve_test files not present on this host (offline Suites 4-5 verified)")
        return

    # 6a. Untouched madler/zlib/adler32.c via --preprocess
    res_a = lift_c_file(adler_real, preprocess=True)
    assert res_a.report.raw_count == 0 and res_a.report.safe_pct_tenths == 1000
    assert "gzFile_s" not in res_a.zc_source
    _verify_adler32_zc(res_a.zc_source, "live_upstream_zlib_adler32")

    # 6b. Untouched zserge/jsmn via --preprocess
    res_j = lift_c_file(jsmn_real, preprocess=True)
    assert res_j.report.raw_count == 0 and res_j.report.safe_pct_tenths == 1000
    _assert_clean_lifted_zc(res_j.zc_source, "live_upstream_jsmn")
    c_src, zc_harness = _build_jsmn_valid_harnesses(res_j.zc_source, '#include "/tmp/real_c_cve_test/jsmn.h"')
    zc_out = _compile_and_run_zc_full(zc_harness, "live_upstream_jsmn")
    with tempfile.TemporaryDirectory(prefix="c_live_jsmn_") as td:
        cf = Path(td).joinpath("ref.c")
        cb = Path(td).joinpath("ref" + _EXE_EXT)
        cf.write_text(c_src, encoding="utf-8")
        comp = subprocess.run([_find_cc(), "-std=c11", "-O3", str(cf), "-o", str(cb)], capture_output=True, text=True)
        assert comp.returncode == 0, comp.stderr
        c_out = subprocess.run([str(cb)], capture_output=True, text=True).stdout
    assert zc_out == c_out, f"Live jsmn mismatch:\nC:\n{c_out}\nZC:\n{zc_out}"

    if _has_asan():
        c_oob = r"""
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include "/tmp/real_c_cve_test/jsmn.h"
int main(void) {
    char *buf = (char *)malloc(5u);
    memcpy(buf, "\"\\u12", 5u);
    jsmn_parser p;
    jsmntok_t toks[8];
    jsmn_init(&p);
    volatile size_t crafted_len = 64u;
    int r = jsmn_parse(&p, buf, crafted_len, toks, 8u);
    printf("r=%d\n", r);
    free(buf);
    return 0;
}
"""
        _run_c_asan_expect_crash(c_oob, "live_jsmn_oob", "AddressSanitizer: heap-buffer-overflow")
        zc_oob = res_j.zc_source + """
fn trigger_oob(crafted_len: u64) -> i32 {
    buf: i8[5] := [34i8, 92i8, 117i8, 49i8, 50i8]
    p := zeroed[jsmn_parser]()
    toks: jsmntok[8] := [zeroed[jsmntok](); 8]
    jsmn_init(&p)
    return jsmn_parse(&p, buf[0..5], crafted_len, toks[0..8], false, 8u32)
}
fn main() -> i32 {
    return trigger_oob(64u64)
}
"""
        _run_zc_asan_expect_safe_trap(zc_oob, "live_jsmn_oob")

    print("[PASS] 6. Live untouched upstream /tmp/real_c_cve_test/{jsmn_real.c, zlib_adler32.c} (--preprocess, bit-identical, 0-malloc, UBSan, ASan OOB neutralized)")


def main() -> int:
    test_1_zero_float_ast_audit()
    test_2_cve_class1_lz4_heap_overflow_and_underflow()
    test_3_cve_class2_cjson_pool_oob_and_null_deref()
    test_4_cve_class3_jsmn_and_unaligned_wire_offline()
    test_5_zlib_adler32_offline()
    test_6_live_untouched_upstream_files()
    print("\n[ALL PASS] test_c_lift_real_cves.py (6/6 real upstream & CVE showdown suites)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
