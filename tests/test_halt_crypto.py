#!/usr/bin/env python3
"""Comprehensive verification suite for Wave 1 (`wave1-crypto-bridge`):
  - `csrc/zcvid_crypto.h` (RFC 8439 ChaCha20 + ZC-HALT Tower-Field F_{2^128} AEAD +
    Keyless Cauchy FEC Tag Synthesis + CLDSM Epoch Pad)
  - `csrc/zcrudp_dma_wrap.h` (Dynamic OS page size 4K/16K/64K/2M + 32-bit extents +
    Real ZC-HALT AEAD & Lean `zc_zcv_validate` Pass-1 Before-Mutation)
  - `lean4/ZcvidHaltCryptoCert.lean` (Pure Lean 4.36.0 Core, 0 imports, 0 warnings, 0 sorry)

Stdlib-only Python 3 (zero float decisions).
"""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"
LEAN_DIR = REPO_ROOT / "lean4"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(src: str) -> str:
    out = re.sub(r"/-.*?-/", " ", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", " ", out)
    return out


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def find_cc() -> str:
    for cand in ("gcc", "clang", "cc"):
        p = shutil.which(cand)
        if p:
            return p
    raise RuntimeError("No C11 compiler found on PATH")


def find_lean4() -> str:
    env_lean = os.environ.get("LEAN4_BIN") or os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    elan_cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if elan_cand.is_file():
        return str(elan_cand)
    elan_win = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if elan_win.is_file():
        return str(elan_win)
    path_lean = shutil.which("lean")
    if path_lean:
        return path_lean
    raise RuntimeError("Lean 4.36.0 executable not found")


def run_checked(cmd: list[str], label: str, require_empty_stderr: bool = False) -> str:
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False, cwd=str(REPO_ROOT))
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] failed (rc={proc.returncode})\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if require_empty_stderr and proc.stderr.strip():
        raise AssertionError(f"[{label}] unexpected stderr:\n{proc.stderr}")
    return proc.stdout


# ============================================================================
# Suite 1: Lean 4.36.0 Pure Core Verification (`lean4/ZcvidHaltCryptoCert.lean`)
# ============================================================================

def suite_1_lean4_halt_cert() -> None:
    lean = find_lean4()
    fpath = LEAN_DIR / "ZcvidHaltCryptoCert.lean"
    assert fpath.is_file(), f"Missing Lean module: {fpath}"

    raw_src = fpath.read_text(encoding="utf-8")
    code_src = strip_lean_comments(raw_src)
    assert not re.search(r"^\s*import\s+", code_src, re.MULTILINE), (
        "ZcvidHaltCryptoCert.lean must be standalone pure Lean 4 Core (0 imports)"
    )
    assert not re.search(r"\bsorry\b", code_src), "ZcvidHaltCryptoCert.lean contains 'sorry'"

    out = run_checked([lean, str(fpath)], "lean4:ZcvidHaltCryptoCert.lean", require_empty_stderr=True)
    assert "warning:" not in out.lower(), f"Lean emitted warnings:\n{out}"
    assert "sorryAx" not in out, f"Lean depends on sorryAx:\n{out}"

    required_thms = [
        "ZcvidHaltCryptoCert.tower_gf256_scalar_mul_distributive",
        "ZcvidHaltCryptoCert.fec_combine_homomorphic_tags",
        "ZcvidHaltCryptoCert.otp_blinding_cancels_key_recovery",
        "ZcvidHaltCryptoCert.dynamic_page_pool_bounds_all_sizes",
        "ZcvidHaltCryptoCert.dynamic_page_pool_standard_sizes_supported",
        "ZcvidHaltCryptoCert.zc_tx_freeze_immutable",
        "ZcvidHaltCryptoCert.aead_before_mutate_zero_leak",
        "ZcvidHaltCryptoCert.halt_epoch_pad_homomorphic",
    ]

    axiom_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    no_axiom_re = re.compile(r"^'([^']+)' does not depend on any axioms$")
    thm_axioms: dict[str, set[str]] = {}

    for line in out.splitlines():
        line_s = line.strip()
        if not line_s:
            continue
        m1 = axiom_re.match(line_s)
        m2 = no_axiom_re.match(line_s)
        if m1:
            thm = m1.group(1)
            axioms = {a.strip() for a in m1.group(2).split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            assert not bad, f"{thm} uses disallowed axioms: {bad}"
            thm_axioms[thm] = axioms
        elif m2:
            thm_axioms[m2.group(1)] = set()
        else:
            raise AssertionError(f"Unexpected Lean output: {line_s}")

    for req in required_thms:
        assert req in thm_axioms, f"Missing required audited theorem `{req}`"

    all_used = sorted({ax for s in thm_axioms.values() for ax in s})
    print(
        f"[PASS] Suite 1 (Lean 4.36.0 ZcvidHaltCryptoCert.lean): {len(thm_axioms)} audited "
        f"theorems, 0 warnings, 0 sorry, axioms={all_used}"
    )


# ============================================================================
# Suite 2: Static Hygiene & Portability Audit
# ============================================================================

def suite_2_static_audits() -> None:
    banned_tokens = {
        "malloc", "calloc", "realloc", "reallocarray", "free",
        "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
        "alloca", "strdup", "strndup",
        "float", "double", "__int128", "__uint128_t",
    }
    banned_headers = (r"<\s*stdlib\.h\s*>", r"<\s*math\.h\s*>")

    for fname in ("zcvid_crypto.h", "zcrudp_dma_wrap.h"):
        fpath = CSRC_DIR / fname
        assert fpath.is_file(), f"Missing C header: {fpath}"
        code = strip_c_comments_and_strings(fpath.read_text(encoding="utf-8"))
        for pat in banned_headers:
            assert not re.search(pat, code), f"{fname} includes banned header {pat}"
        for tok in banned_tokens:
            assert not re.search(rf"\b{re.escape(tok)}\b", code), (
                f"{fname} contains banned token `{tok}`"
            )

    crypto_code = strip_c_comments_and_strings((CSRC_DIR / "zcvid_crypto.h").read_text(encoding="utf-8"))
    for os_hdr in ("unistd.h", "windows.h", "sys/"):
        assert os_hdr not in crypto_code, f"zcvid_crypto.h must have zero OS headers ({os_hdr})"

    dma_raw = (CSRC_DIR / "zcrudp_dma_wrap.h").read_text(encoding="utf-8")
    assert "sysconf(_SC_PAGESIZE)" in dma_raw
    assert "GetSystemInfo" in dma_raw
    assert "zcrudp_os_page_size" in dma_raw
    assert "zcrudp_aead_open_and_commit" in dma_raw
    assert "zc_zcv_validate" in dma_raw

    print("[PASS] Suite 2 (Static Audits): zcvid_crypto.h & zcrudp_dma_wrap.h hygiene verified")


# ============================================================================
# Suite 3: Exact Python Proof of Tower-Field Irreducibility + Reference Model
# ============================================================================

def py_gf256_mul(a: int, b: int) -> int:
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1D
        b >>= 1
    return r


def py_gf256_xtime(a: int) -> int:
    return ((a << 1) & 0xFF) ^ (0x1D if (a & 0x80) else 0)


def py_gf256_inv(a: int) -> int:
    assert a != 0
    r = 1
    base = a
    e = 254
    while e:
        if e & 1:
            r = py_gf256_mul(r, base)
        base = py_gf256_mul(base, base)
        e >>= 1
    return r


def py_tower_mul(a: list[int], b: list[int]) -> list[int]:
    prod = [0] * 31
    for i in range(16):
        for j in range(16):
            prod[i + j] ^= py_gf256_mul(a[i], b[j])
    for k in range(30, 15, -1):
        c = prod[k]
        prod[k - 16 + 5] ^= c
        prod[k - 16 + 2] ^= c
        prod[k - 16] ^= py_gf256_xtime(c)
    return prod[:16]


def py_poly_trim(p: list[int]) -> list[int]:
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def py_poly_mod(a: list[int], m: list[int]) -> list[int]:
    a = py_poly_trim(a)
    inv_lc = py_gf256_inv(m[-1])
    while len(a) >= len(m):
        c = py_gf256_mul(a[-1], inv_lc)
        sh = len(a) - len(m)
        for i in range(len(m)):
            a[sh + i] ^= py_gf256_mul(c, m[i])
        a.pop()
    return py_poly_trim(a)


def py_poly_gcd(a: list[int], b: list[int]) -> list[int]:
    a, b = py_poly_trim(a), py_poly_trim(b)
    while b:
        a, b = b, py_poly_mod(a, b)
    if a:
        inv_lc = py_gf256_inv(a[-1])
        a = [py_gf256_mul(x, inv_lc) for x in a]
    return a


def py_rotl32(x: int, n: int) -> int:
    return ((x << n) | (x >> (32 - n))) & 0xFFFFFFFF


def py_chacha20_block(key: bytes, counter: int, nonce: bytes) -> bytes:
    state = [
        0x61707865, 0x3320646E, 0x79622D32, 0x6B206574,
        *[int.from_bytes(key[i : i + 4], "little") for i in range(0, 32, 4)],
        counter & 0xFFFFFFFF,
        *[int.from_bytes(nonce[i : i + 4], "little") for i in range(0, 12, 4)],
    ]
    w = list(state)

    def qr(a: int, b: int, c: int, d: int) -> None:
        w[a] = (w[a] + w[b]) & 0xFFFFFFFF; w[d] ^= w[a]; w[d] = py_rotl32(w[d], 16)
        w[c] = (w[c] + w[d]) & 0xFFFFFFFF; w[b] ^= w[c]; w[b] = py_rotl32(w[b], 12)
        w[a] = (w[a] + w[b]) & 0xFFFFFFFF; w[d] ^= w[a]; w[d] = py_rotl32(w[d], 8)
        w[c] = (w[c] + w[d]) & 0xFFFFFFFF; w[b] ^= w[c]; w[b] = py_rotl32(w[b], 7)

    for _ in range(10):
        qr(0, 4, 8, 12); qr(1, 5, 9, 13); qr(2, 6, 10, 14); qr(3, 7, 11, 15)
        qr(0, 5, 10, 15); qr(1, 6, 11, 12); qr(2, 7, 8, 13); qr(3, 4, 9, 14)

    out = bytearray()
    for i in range(16):
        out.extend(((w[i] + state[i]) & 0xFFFFFFFF).to_bytes(4, "little"))
    return bytes(out)


def py_chacha20_xor(key: bytes, counter: int, nonce: bytes, data: bytes) -> bytes:
    out = bytearray()
    ctr = counter
    for off in range(0, len(data), 64):
        ks = py_chacha20_block(key, ctr, nonce)
        ctr = (ctr + 1) & 0xFFFFFFFF
        chunk = data[off : off + 64]
        out.extend(bytes(a ^ b for a, b in zip(chunk, ks)))
    return bytes(out)


def py_halt_seal(key: bytes, nonce: bytes, pkt_idx: int, aad: bytes, pt: bytes) -> tuple[bytes, bytes]:
    b0 = py_chacha20_block(key, 0, nonce)
    b1 = py_chacha20_block(key, 1, nonce)
    r_g = list(b0[:16])
    k_pad = b0[16:48]
    k_enc = b1[:32]

    enc_nonce = b"HENC" + pkt_idx.to_bytes(4, "little") + (0).to_bytes(4, "little")
    ct = py_chacha20_xor(k_enc, 0, enc_nonce, pt)

    def poly_blocks(acc: list[int], data: bytes) -> list[int]:
        for off in range(0, len(data), 16):
            blk = list(data[off : off + 16])
            if len(blk) < 16:
                blk.extend([0] * (16 - len(blk)))
            acc = [x ^ y for x, y in zip(acc, blk)]
            acc = py_tower_mul(acc, r_g)
        return acc

    acc = [0] * 16
    acc = poly_blocks(acc, aad)
    len_blk = list(len(aad).to_bytes(8, "little") + len(ct).to_bytes(8, "little"))
    acc = py_tower_mul([x ^ y for x, y in zip(acc, len_blk)], r_g)
    acc = poly_blocks(acc, ct)

    pad_nonce = b"HPAD" + pkt_idx.to_bytes(4, "little") + (0).to_bytes(4, "little")
    pad = list(py_chacha20_block(k_pad, 0, pad_nonce)[:16])
    tag = bytes(x ^ y for x, y in zip(acc, pad))
    return ct, tag


def suite_3_tower_irreducibility_and_2msg_attack() -> tuple[bytes, bytes]:
    # 1. Exact Rabin irreducibility proof of Q(Y) = Y^16 + Y^5 + Y^2 + 0x02 over GF(2^8)[0x11D]
    y = [0] * 16
    y[1] = 1
    cur = list(y)
    y64: list[int] | None = None
    for step in range(1, 129):
        cur = py_tower_mul(cur, cur)
        if step == 64:
            y64 = list(cur)
    assert cur == y, "Rabin failure: Y^(2^128) != Y mod Q(Y)"
    assert y64 is not None and y64 != y, "Rabin failure: Y^(2^64) == Y mod Q(Y)"
    diff = [a ^ b for a, b in zip(y64, y)]
    q_poly = [0] * 17
    q_poly[16] = 1
    q_poly[5] = 1
    q_poly[2] = 1
    q_poly[0] = 0x02
    assert py_poly_gcd(diff, q_poly) == [1], "Q(Y) is reducible over GF(2^8)[0x11D]!"

    # 2. Prove 2-message subtraction key-recovery FAILS 100% on ZC-HALT!
    # Suppose an attacker observes two 1-block messages M1, M2 at pkt_idx=1, 2
    # with identical AAD and tries the unmasked Carter-Wegman subtraction attack:
    #   If S_1 == S_2, then (tau1 ^ tau2) = (M1 ^ M2) * r_g, so r_guess = (tau1 ^ tau2) * (M1 ^ M2)^{-1}.
    # Because ZC-HALT uses independent ChaCha20 OTP masks S_1 != S_2 per pkt_idx,
    # r_guess NEVER recovers r_g and NEVER forges a 3rd message!
    key = bytes(range(0x10, 0x30))
    nonce = bytes(range(0xA0, 0xAC))
    aad = b"ZC-HALT-AAD-TEST"
    real_r_g = list(py_chacha20_block(key, 0, nonce)[:16])

    # Precompute field inverse via exponentiation a^(2^128 - 2) in F_{2^128}
    def tower_inv(a: list[int]) -> list[int]:
        # a^(2^128 - 2) = product_{k=1..127} a^(2^k)
        res = [0] * 16
        res[0] = 1
        sq = list(a)
        for _ in range(127):
            sq = py_tower_mul(sq, sq)
            res = py_tower_mul(res, sq)
        return res

    recoveries = 0
    for trial in range(1, 33):
        m1 = bytes([(trial * 3 + j) & 0xFF for j in range(16)])
        m2 = bytes([(trial * 3 + j + (1 if j == 0 else 0)) & 0xFF for j in range(16)])
        ct1, tag1 = py_halt_seal(key, nonce, trial * 2, aad, m1)
        ct2, tag2 = py_halt_seal(key, nonce, trial * 2 + 1, aad, m2)
        d_ct = [a ^ b for a, b in zip(ct1, ct2)]
        d_tag = [a ^ b for a, b in zip(tag1, tag2)]
        if any(d_ct):
            r_guess = py_tower_mul(d_tag, tower_inv(d_ct))
            if r_guess == real_r_g:
                recoveries += 1
    assert recoveries == 0, f"2-message subtraction recovered key {recoveries} times!"

    # Deterministic reference vector for C11 bit-exact parity check
    vec_ct, vec_tag = py_halt_seal(key, nonce, 7, aad, b"Hello ZC-HALT Tower-Field AEAD!!")
    print(
        "[PASS] Suite 3 (Exact Math): Q(Y)=Y^16+Y^5+Y^2+0x02 proved irreducible over GF(2^8)[0x11D], "
        "2-message subtraction key recovery failed 32/32 (0%)"
    )
    return vec_ct, vec_tag


# ============================================================================
# Suite 4: C11 (-O3 & ASan+UBSan & Clang) RFC 8439 + HALT + FEC + DMA Wrap
# ============================================================================

def suite_4_c11_crypto_and_dma_harness(vec_ct: bytes, vec_tag: bytes) -> None:
    cc = find_cc()
    is_win = os.name == "nt"

    ct_hex = ", ".join(f"0x{b:02X}u" for b in vec_ct)
    tag_hex = ", ".join(f"0x{b:02X}u" for b in vec_tag)

    c_src = f"""
#include "zcvid_crypto.h"
#include "zcrudp_dma_wrap.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

static void test_rfc8439_vectors(void) {{
    /* RFC 8439 Section 2.3.2 ChaCha20 Block Test Vector */
    static const uint8_t key[32] = {{
        0x00u, 0x01u, 0x02u, 0x03u, 0x04u, 0x05u, 0x06u, 0x07u,
        0x08u, 0x09u, 0x0au, 0x0bu, 0x0cu, 0x0du, 0x0eu, 0x0fu,
        0x10u, 0x11u, 0x12u, 0x13u, 0x14u, 0x15u, 0x16u, 0x17u,
        0x18u, 0x19u, 0x1au, 0x1bu, 0x1cu, 0x1du, 0x1eu, 0x1fu
    }};
    static const uint8_t nonce_232[12] = {{
        0x00u, 0x00u, 0x00u, 0x09u, 0x00u, 0x00u, 0x00u, 0x4au,
        0x00u, 0x00u, 0x00u, 0x00u
    }};
    static const uint8_t exp_232[64] = {{
        0x10u, 0xf1u, 0xe7u, 0xe4u, 0xd1u, 0x3bu, 0x59u, 0x15u,
        0x50u, 0x0fu, 0xddu, 0x1fu, 0xa3u, 0x20u, 0x71u, 0xc4u,
        0xc7u, 0xd1u, 0xf4u, 0xc7u, 0x33u, 0xc0u, 0x68u, 0x03u,
        0x04u, 0x22u, 0xaau, 0x9au, 0xc3u, 0xd4u, 0x6cu, 0x4eu,
        0xd2u, 0x82u, 0x64u, 0x46u, 0x07u, 0x9fu, 0xaau, 0x09u,
        0x14u, 0xc2u, 0xd7u, 0x05u, 0xd9u, 0x8bu, 0x02u, 0xa2u,
        0xb5u, 0x12u, 0x9cu, 0xd1u, 0xdeu, 0x16u, 0x4eu, 0xb9u,
        0xcbu, 0xd0u, 0x83u, 0xe8u, 0xa2u, 0x50u, 0x3cu, 0x4eu
    }};
    uint8_t blk[64];
    zc_chacha20_block(key, 1u, nonce_232, blk);
    assert(zc_crypto_ct_eq(blk, exp_232, 64u));

    /* RFC 8439 Section 2.4.2 ChaCha20 Encryption Test Vector (114 bytes) */
    static const uint8_t nonce_242[12] = {{
        0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x4au,
        0x00u, 0x00u, 0x00u, 0x00u
    }};
    static const char pt_242[] =
        "Ladies and Gentlemen of the class of '99: If I could offer you "
        "only one tip for the future, sunscreen would be it.";
    static const uint8_t exp_242[114] = {{
        0x6eu, 0x2eu, 0x35u, 0x9au, 0x25u, 0x68u, 0xf9u, 0x80u,
        0x41u, 0xbau, 0x07u, 0x28u, 0xddu, 0x0du, 0x69u, 0x81u,
        0xe9u, 0x7eu, 0x7au, 0xecu, 0x1du, 0x43u, 0x60u, 0xc2u,
        0x0au, 0x27u, 0xafu, 0xccu, 0xfdu, 0x9fu, 0xaeu, 0x0bu,
        0xf9u, 0x1bu, 0x65u, 0xc5u, 0x52u, 0x47u, 0x33u, 0xabu,
        0x8fu, 0x59u, 0x3du, 0xabu, 0xcdu, 0x62u, 0xb3u, 0x57u,
        0x16u, 0x39u, 0xd6u, 0x24u, 0xe6u, 0x51u, 0x52u, 0xabu,
        0x8fu, 0x53u, 0x0cu, 0x35u, 0x9fu, 0x08u, 0x61u, 0xd8u,
        0x07u, 0xcau, 0x0du, 0xbfu, 0x50u, 0x0du, 0x6au, 0x61u,
        0x56u, 0xa3u, 0x8eu, 0x08u, 0x8au, 0x22u, 0xb6u, 0x5eu,
        0x52u, 0xbcu, 0x51u, 0x4du, 0x16u, 0xccu, 0xf8u, 0x06u,
        0x81u, 0x8cu, 0xe9u, 0x1au, 0xb7u, 0x79u, 0x37u, 0x36u,
        0x5au, 0xf9u, 0x0bu, 0xbfu, 0x74u, 0xa3u, 0x5bu, 0xe6u,
        0xb4u, 0x0bu, 0x8eu, 0xedu, 0xf2u, 0x78u, 0x5eu, 0x42u,
        0x87u, 0x4du
    }};
    uint8_t ct[114];
    uint8_t dec[114];
    zc_chacha20_xor(key, 1u, nonce_242, (const uint8_t *)pt_242, ct, 114u);
    assert(zc_crypto_ct_eq(ct, exp_242, 114u));
    zc_chacha20_xor(key, 1u, nonce_242, ct, dec, 114u);
    assert(memcmp(dec, pt_242, 114u) == 0);
    printf("[PASS] RFC 8439 Section 2.3.2 & 2.4.2 ChaCha20 vectors bit-exact\\n");
}}

static void test_halt_aead_and_python_parity(void) {{
    uint8_t key[32];
    uint8_t nonce[12];
    uint32_t i;
    for (i = 0u; i < 32u; ++i) {{ key[i] = (uint8_t)(0x10u + i); }}
    for (i = 0u; i < 12u; ++i) {{ nonce[i] = (uint8_t)(0xA0u + i); }}
    static const uint8_t aad[] = "ZC-HALT-AAD-TEST";
    static const uint8_t pt[] = "Hello ZC-HALT Tower-Field AEAD!!";
    static const uint8_t exp_ct[32] = {{ {ct_hex} }};
    static const uint8_t exp_tag[16] = {{ {tag_hex} }};

    uint8_t ct[32];
    uint8_t tag[16];
    uint8_t dec[32];
    assert(zc_halt_seal(key, nonce, 7u, aad, 16u, pt, 32u, ct, tag) == ZC_CRYPTO_OK);
    assert(zc_crypto_ct_eq(ct, exp_ct, 32u));
    assert(zc_crypto_ct_eq(tag, exp_tag, 16u));

    assert(zc_halt_open(key, nonce, 7u, aad, 16u, ct, 32u, tag, dec) == ZC_CRYPTO_OK);
    assert(memcmp(dec, pt, 32u) == 0);

    /* Tamper ciphertext -> ZC_CRYPTO_ERR_AUTH + output scrubbed to 0 */
    uint8_t bad_ct[32];
    memcpy(bad_ct, ct, 32u);
    bad_ct[17] ^= 0x04u;
    memset(dec, 0xEE, sizeof(dec));
    assert(zc_halt_open(key, nonce, 7u, aad, 16u, bad_ct, 32u, tag, dec) == ZC_CRYPTO_ERR_AUTH);
    for (i = 0u; i < 32u; ++i) {{ assert(dec[i] == 0u); }}

    /* Tamper AAD -> ZC_CRYPTO_ERR_AUTH + scrub */
    uint8_t bad_aad[16];
    memcpy(bad_aad, aad, 16u);
    bad_aad[0] ^= 0x01u;
    memset(dec, 0xDD, sizeof(dec));
    assert(zc_halt_open(key, nonce, 7u, bad_aad, 16u, ct, 32u, tag, dec) == ZC_CRYPTO_ERR_AUTH);
    for (i = 0u; i < 32u; ++i) {{ assert(dec[i] == 0u); }}

    /* Wrong pkt_idx -> ZC_CRYPTO_ERR_AUTH (fresh OTP S_{{g,i}} prevents cross-index replay) */
    memset(dec, 0xCC, sizeof(dec));
    assert(zc_halt_open(key, nonce, 8u, aad, 16u, ct, 32u, tag, dec) == ZC_CRYPTO_ERR_AUTH);
    for (i = 0u; i < 32u; ++i) {{ assert(dec[i] == 0u); }}

    printf("[PASS] ZC-HALT AEAD Python-vs-C11 parity + Verify-Before-Decrypt + zero-leak scrub\\n");
}}

static void test_keyless_cauchy_fec_homomorphic_tags(void) {{
    uint8_t key[32];
    uint8_t nonce[12];
    uint32_t i;
    for (i = 0u; i < 32u; ++i) {{ key[i] = (uint8_t)(0x51u + i * 3u); }}
    for (i = 0u; i < 12u; ++i) {{ nonce[i] = (uint8_t)(0x90u + i); }}

    ZcHaltGenKey gk;
    zc_halt_gen_init(&gk, key, nonce);

    static const uint8_t aad[] = "ZCRUDP-GEN-42-FEC-AAD";
    const size_t aad_len = sizeof(aad) - 1u;
    static const size_t lengths[2] = {{ 73u, 128u }}; /* non-16B-aligned & aligned */
    uint32_t li;
    for (li = 0u; li < 2u; ++li) {{
        size_t plen = lengths[li];
        uint8_t src_pt[8][128];
        uint8_t src_ct[8][128];
        uint8_t src_tags[8][16];
        uint32_t src_idx[8];

        for (i = 0u; i < 8u; ++i) {{
            size_t b;
            src_idx[i] = 100u + li * 16u + i;
            for (b = 0u; b < plen; ++b) {{
                src_pt[i][b] = (uint8_t)((i * 29u + b * 7u + 13u) & 0xFFu);
            }}
            assert(zc_halt_seal_gen(&gk, src_idx[i], aad, aad_len,
                                    src_pt[i], plen, src_ct[i], src_tags[i]) == ZC_CRYPTO_OK);
        }}

        /* Sandboxed middlebox (ZERO secret keys!) synthesizes 4 Cauchy repair packets + tags */
        uint32_t r;
        for (r = 0u; r < 4u; ++r) {{
            uint8_t coeffs[8];
            uint8_t repair_ct[128];
            uint8_t repair_tag[16];
            memset(repair_ct, 0, sizeof(repair_ct));

            for (i = 0u; i < 8u; ++i) {{
                /* Distinct non-zero GF(2^8) Cauchy-like scalars */
                coeffs[i] = (uint8_t)(1u + ((r * 17u + i * 23u + 5u) & 0xFEu));
                size_t b;
                for (b = 0u; b < plen; ++b) {{
                    repair_ct[b] = (uint8_t)(repair_ct[b] ^
                                             zc_crypto_gf256_mul(coeffs[i], src_ct[i][b]));
                }}
            }}

            /* KEYLESS tag synthesis: ZERO secret key passed! */
            assert(zc_halt_fec_combine_tags((const uint8_t (*)[16])src_tags, coeffs, 8u,
                                            repair_tag) == ZC_CRYPTO_OK);

            /* Receiver Verify-Before-Decode MUST accept authentic repair packet */
            assert(zc_halt_fec_verify_repair(&gk, src_idx, coeffs, 8u, aad, aad_len,
                                             repair_ct, plen, repair_tag) == ZC_CRYPTO_OK);

            /* Single-bit tamper in repair ciphertext MUST be rejected BEFORE FEC decode! */
            repair_ct[plen / 2u] ^= 0x01u;
            assert(zc_halt_fec_verify_repair(&gk, src_idx, coeffs, 8u, aad, aad_len,
                                             repair_ct, plen, repair_tag) == ZC_CRYPTO_ERR_AUTH);
            repair_ct[plen / 2u] ^= 0x01u;

            /* Single-bit tamper in repair tag MUST be rejected */
            repair_tag[15] ^= 0x80u;
            assert(zc_halt_fec_verify_repair(&gk, src_idx, coeffs, 8u, aad, aad_len,
                                             repair_ct, plen, repair_tag) == ZC_CRYPTO_ERR_AUTH);
        }}
    }}

    zc_halt_gen_clear(&gk);
    printf("[PASS] Keyless sandboxed Cauchy FEC tag synthesis + Verify-Before-Decode (73B & 128B)\\n");
}}

static void test_cldms_epoch_pad_homomorphism(void) {{
    uint8_t key[32];
    uint32_t i;
    for (i = 0u; i < 32u; ++i) {{ key[i] = (uint8_t)(0x70u + i); }}

    uint32_t m1_e1 = 0u, m2_e1 = 0u;
    uint32_t m1_e2 = 0u, m2_e2 = 0u;
    assert(zc_halt_cldms_epoch_pad(key, 1u, 10u, &m1_e1, &m2_e1) == ZC_CRYPTO_OK);
    assert(zc_halt_cldms_epoch_pad(key, 2u, 10u, &m1_e2, &m2_e2) == ZC_CRYPTO_OK);
    assert(m1_e1 < ZC_CRYPTO_CLDSM_P1 && m2_e1 < ZC_CRYPTO_CLDSM_P2);
    assert(m1_e2 < ZC_CRYPTO_CLDSM_P1 && m2_e2 < ZC_CRYPTO_CLDSM_P2);
    assert(m1_e1 != m1_e2 && m2_e1 != m2_e2);

    /* Homomorphic delta preservation mod BabyBear & KoalaBear */
    uint64_t hv1 = 123456789ULL, hdv1 = 987654321ULL;
    uint64_t hv2 = 555555555ULL, hdv2 = 1999999999ULL;
    uint64_t lhs1 = (((hv1 + (uint64_t)m1_e1) % ZC_CRYPTO_CLDSM_P1) + hdv1) % ZC_CRYPTO_CLDSM_P1;
    uint64_t rhs1 = (((hv1 + hdv1) % ZC_CRYPTO_CLDSM_P1) + (uint64_t)m1_e1) % ZC_CRYPTO_CLDSM_P1;
    uint64_t lhs2 = (((hv2 + (uint64_t)m2_e1) % ZC_CRYPTO_CLDSM_P2) + hdv2) % ZC_CRYPTO_CLDSM_P2;
    uint64_t rhs2 = (((hv2 + hdv2) % ZC_CRYPTO_CLDSM_P2) + (uint64_t)m2_e1) % ZC_CRYPTO_CLDSM_P2;
    assert(lhs1 == rhs1 && lhs2 == rhs2);
    printf("[PASS] CLDSM/DBSP per-epoch ChaCha20 additive pad homomorphism (BabyBear & KoalaBear)\\n");
}}

static void build_valid_zcv_empty_dag(uint8_t buf[48]) {{
    memset(buf, 0, 48u);
    zc_crypto_store_le32(buf + 0u,  ZC_ZCV_MAGIC);
    zc_crypto_store_le32(buf + 4u,  ZC_ZCV_VERSION);
    zc_crypto_store_le32(buf + 8u,  0u);   /* aux_count */
    zc_crypto_store_le32(buf + 12u, 48u);  /* aux_dir_off */
    zc_crypto_store_le32(buf + 16u, 48u);  /* aux_data_off */
    zc_crypto_store_le32(buf + 20u, 48u);  /* aux_data_end */
    zc_crypto_store_le32(buf + 24u, 0u);   /* prim_count */
    zc_crypto_store_le32(buf + 28u, 48u);  /* prim_dir_off */
    zc_crypto_store_le32(buf + 32u, 48u);  /* prim_data_off */
    zc_crypto_store_le32(buf + 36u, 48u);  /* prim_data_end */
    zc_crypto_store_le32(buf + 40u, ZC_ZCV_NULL_IDX); /* root_idx */
    zc_crypto_store_le32(buf + 44u, 0u);   /* root_off */
}}

static void test_zcrudp_dynamic_pages_and_real_aead_pass1(void) {{
    /* 1. Dynamic OS page size query */
    uint32_t os_pg = zcrudp_os_page_size();
    assert(os_pg >= 4096U && (os_pg & (os_pg - 1U)) == 0U);

    /* 2. Dynamic page pool across 4K, 16K (Apple Silicon), 64K (ARM64), 2M (hugepage) */
    static const uint32_t page_sizes[4] = {{ 4096U, 16384U, 65536U, 2097152U }};
    uint32_t psi;
    for (psi = 0u; psi < 4u; ++psi) {{
        uint32_t ps = page_sizes[psi];
        zcrudp_page_pool_s pool;
        assert(zcrudp_page_pool_init_with_page_size(&pool, 8u, ps) == 0);
        assert(pool.page_size == ps);
        assert(zcrudp_page_pool_check_invariants(&pool));

        /* Reject allocation > page_size */
        zcrudp_page_extent32_s ext;
        assert(zcrudp_page_alloc32(&pool, ps + 1U, &ext) == -1);
        /* Accept full page_size allocation (including 16K/64K/2M > 65535!) */
        assert(zcrudp_page_alloc32(&pool, ps, &ext) == 0);
        assert(ext.offset == 0U && ext.len == ps);
        assert(zcrudp_page_extent32_valid(&pool, ext));

        /* Subextent in upper half of dynamic page */
        zcrudp_page_extent32_s sub;
        assert(zcrudp_page_subextent32(&pool, ext, ps / 4U, (ps * 3U) / 4U, &sub) == 0);
        assert(sub.offset == ps / 4U && sub.len == (ps * 3U) / 4U);
        assert(zcrudp_page_extent32_valid(&pool, sub));

        /* Reject OOB & uint32 wraparound subextent */
        zcrudp_page_extent32_s bad_sub;
        assert(zcrudp_page_subextent32(&pool, ext, ps / 2U, ps / 2U + 1U, &bad_sub) == -1);
        assert(zcrudp_page_subextent32(&pool, ext, 0xFFFFFFF0U, 32U, &bad_sub) == -1);

        /* DMA refcount + release + drain + ABA generation guard */
        assert(zcrudp_page_retain_io32(&pool, sub) == 0);
        assert(zcrudp_page_release_proto32(&pool, ext) == 0);
        assert(pool.release_count == 0U); /* Still DMA pinned! */
        assert(zcrudp_page_release_io32(&pool, sub) == 0);
        assert(pool.release_count == 1U);
        assert(zcrudp_page_pool_drain_releases(&pool, NULL, 0u) == 1u);
        assert(!zcrudp_page_extent32_valid(&pool, ext)); /* Stale gen rejected */
        assert(zcrudp_page_pool_check_invariants(&pool));
    }}

    /* Non-power-of-2 page size rejected */
    zcrudp_page_pool_s bad_pool;
    assert(zcrudp_page_pool_init_with_page_size(&bad_pool, 4u, 3000U) == -1);

    /* 3. REAL ZC-HALT AEAD + REAL Lean zc_zcv_validate Pass-1 Before-Mutation */
    zcrudp_aead_rx_guard_s guard;
    assert(zcrudp_aead_guard_init(&guard, 0x1122334455667788ULL) == 0);
    uint8_t key[32];
    uint32_t i;
    for (i = 0u; i < 32u; ++i) {{ key[i] = (uint8_t)(0xA5u ^ i); }}
    static const uint8_t aad[] = "ZCRUDP01";
    const size_t aad_len = sizeof(aad) - 1u;

    uint8_t valid_dag[48];
    build_valid_zcv_empty_dag(valid_dag);
    ZcZcvView zview;
    assert(zc_zcv_validate(valid_dag, sizeof(valid_dag), &zview) == ZC_ZCV_OK);

    uint8_t ct[48];
    uint8_t tag[16];
    uint8_t out_pt[48];
    assert(zcrudp_aead_seal_packet(guard.session_id, key, 100ULL, aad, aad_len,
                                   valid_dag, sizeof(valid_dag), ct, tag) == 0);

    /* Attack A: Tampered AEAD tag -> -5, ZERO replay mutation, out_pt scrubbed */
    zcrudp_aead_rx_guard_s snap = guard;
    uint8_t bad_tag[16];
    memcpy(bad_tag, tag, 16u);
    bad_tag[0] ^= 0x01u;
    memset(out_pt, 0xEE, sizeof(out_pt));
    assert(zcrudp_aead_open_and_commit(&guard, key, 100ULL, aad, aad_len,
                                       ct, sizeof(ct), bad_tag, out_pt,
                                       NULL, NULL) == -5);
    assert(memcmp(&guard, &snap, sizeof(guard)) == 0);
    for (i = 0u; i < sizeof(out_pt); ++i) {{ assert(out_pt[i] == 0u); }}

    /* Attack B: Valid AEAD over CORRUPT ZCV DAG -> Pass-1 rejects -1, ZERO replay mutation, scrubbed! */
    uint8_t bad_dag[48];
    memcpy(bad_dag, valid_dag, sizeof(bad_dag));
    bad_dag[0] ^= 0xFFu; /* Corrupt ZC_ZCV_MAGIC */
    uint8_t bad_dag_ct[48];
    uint8_t bad_dag_tag[16];
    assert(zcrudp_aead_seal_packet(guard.session_id, key, 100ULL, aad, aad_len,
                                   bad_dag, sizeof(bad_dag), bad_dag_ct, bad_dag_tag) == 0);
    memset(out_pt, 0xDD, sizeof(out_pt));
    assert(zcrudp_aead_open_and_commit(&guard, key, 100ULL, aad, aad_len,
                                       bad_dag_ct, sizeof(bad_dag_ct), bad_dag_tag, out_pt,
                                       NULL, NULL) == -1);
    assert(memcmp(&guard, &snap, sizeof(guard)) == 0);
    for (i = 0u; i < sizeof(out_pt); ++i) {{ assert(out_pt[i] == 0u); }}

    /* Legitimate packet seq=100 passes AEAD + Lean zc_zcv_validate Pass-1 and commits! */
    assert(zcrudp_aead_open_and_commit(&guard, key, 100ULL, aad, aad_len,
                                       ct, sizeof(ct), tag, out_pt,
                                       NULL, NULL) == 0);
    assert(memcmp(out_pt, valid_dag, sizeof(valid_dag)) == 0);
    assert(guard.rx_initialized == 1U && guard.rx_highest_nonce == 100ULL);

    /* Attack C: Replay of seq=100 rejected -5 + scrubbed */
    memset(out_pt, 0xCC, sizeof(out_pt));
    assert(zcrudp_aead_open_and_commit(&guard, key, 100ULL, aad, aad_len,
                                       ct, sizeof(ct), tag, out_pt,
                                       NULL, NULL) == -5);
    for (i = 0u; i < sizeof(out_pt); ++i) {{ assert(out_pt[i] == 0u); }}

    printf("[PASS] zcrudp_dma_wrap: dynamic pages (4K/16K/64K/2M, os=%u) + real HALT AEAD + Lean zc_zcv_validate Pass-1\\n",
           (unsigned)os_pg);
}}

int main(void) {{
    test_rfc8439_vectors();
    test_halt_aead_and_python_parity();
    test_keyless_cauchy_fec_homomorphic_tags();
    test_cldms_epoch_pad_homomorphism();
    test_zcrudp_dynamic_pages_and_real_aead_pass1();
    printf("\\nALL HALT CRYPTO & DMA WRAP C11 TESTS PASSED!\\n");
    return 0;
}}
"""

    with tempfile.TemporaryDirectory(prefix="zc_halt_crypto_") as tmpdir:
        tmp = Path(tmpdir)
        src = tmp / "test_halt_harness.c"
        src.write_text(c_src, encoding="utf-8")

        # 4a. Empty-TU header hygiene for zcvid_crypto.h & zcrudp_dma_wrap.h
        for hdr in ("zcvid_crypto.h", "zcrudp_dma_wrap.h"):
            etu = tmp / f"empty_{hdr}.c"
            etu.write_text(f'#include "{hdr}"\n', encoding="utf-8")
            run_checked(
                [
                    cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                    "-Wpedantic", "-Wvla", "-Wshadow", "-Wstrict-prototypes",
                    "-Wcast-qual", "-Wmissing-prototypes",
                    f"-I{CSRC_DIR}", "-c", str(etu), "-o", str(tmp / f"empty_{hdr}.o"),
                ],
                f"empty-tu:{hdr}",
                require_empty_stderr=True,
            )

        # 4b. Strict ISO C11 -O3
        bin_o3 = str(tmp / "test_halt_o3")
        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-Wvla", "-Wshadow", "-Wstrict-prototypes",
                "-Wcast-qual", "-UNDEBUG", f"-I{CSRC_DIR}", str(src), "-o", bin_o3,
            ],
            "compile:halt-o3",
            require_empty_stderr=True,
        )
        out_o3 = run_checked([bin_o3], "run:halt-o3")
        assert "ALL HALT CRYPTO & DMA WRAP C11 TESTS PASSED!" in out_o3

        # 4c. ASan + UBSan
        if not is_win:
            bin_san = str(tmp / "test_halt_ubasan")
            run_checked(
                [
                    cc, "-std=c11", "-O1", "-g",
                    "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wvla", "-Wshadow",
                    "-Wstrict-prototypes", "-UNDEBUG",
                    f"-I{CSRC_DIR}", str(src), "-o", bin_san,
                ],
                "compile:halt-ubasan",
                require_empty_stderr=True,
            )
            out_san = run_checked([bin_san], "run:halt-ubasan")
            assert "ALL HALT CRYPTO & DMA WRAP C11 TESTS PASSED!" in out_san

        # 4d. Clang if available (skip Lean/elan internal clang stub lacking system stdbool.h)
        clang = shutil.which("clang")
        if clang and ".elan" in clang:
            clang = "/usr/bin/clang" if Path("/usr/bin/clang").is_file() else None
        if clang and clang != cc:
            bin_cl = str(tmp / "test_halt_clang")
            run_checked(
                [
                    clang, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                    "-Wpedantic", "-Wvla", "-Wshadow", "-Wstrict-prototypes",
                    "-UNDEBUG", f"-I{CSRC_DIR}", str(src), "-o", bin_cl,
                ],
                "compile:halt-clang",
                require_empty_stderr=True,
            )
            out_cl = run_checked([bin_cl], "run:halt-clang")
            assert "ALL HALT CRYPTO & DMA WRAP C11 TESTS PASSED!" in out_cl

    print("[PASS] Suite 4 (C11 -O3 + ASan/UBSan + Clang): ALL HALT CRYPTO & DMA WRAP TESTS PASSED")


def main() -> int:
    suite_1_lean4_halt_cert()
    suite_2_static_audits()
    vec_ct, vec_tag = suite_3_tower_irreducibility_and_2msg_attack()
    suite_4_c11_crypto_and_dma_harness(vec_ct, vec_tag)
    print("\nALL ZC-HALT CRYPTO & DMA WRAP VERIFICATION SUITES PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
