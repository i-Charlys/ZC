#!/usr/bin/env python3
"""
End-to-end verification & benchmark suite for the ZC <-> zcmath
Mathematical Certificate Hunter (`projects/math_cert_hunter/` + `lean4/ZcvidOptConstCert.lean`).

Verifies:
  1. `zc fmt --check` and `--strict-syntax` on all ZC sources.
  2. Zero-float static audit on all ZC certifier logic.
  3. Strict C11 `-O3 -Wall -Wextra -Werror -UNDEBUG` + linker `--wrap=malloc/calloc/realloc`
     (hard abort on any heap allocation -> 0 malloc proven at runtime).
  4. UBSan (`-fsanitize=undefined -fno-sanitize-recover=all`) clean execution with
     bit-identical certificate output.
  5. Independent exact Python verification (exact `int` / `fractions.Fraction`, 0 floats!)
     of every emitted certificate:
       - Track 1 (`C_9`): C_7^{\boxtimes k} independent sets for k=2 (10), k=3 (33),
         k=4 (108), k=5 (366), plus strict Shannon-capacity lower-bound chain.
       - Track 2(a) (`C_30a`): Perron-Frobenius spectral lower & upper bounds on
         `av1324_slot8` (8x8) and `transfer16` (16x16).
       - Track 2(b) (`C_89a`): Symmetric step-graphon exact K_4 (m=8, S=4) and
         K_5 (m=6, S=4) density evaluation & coordinate-descent certificates.
  6. Apples-to-apples ZC (-O3) vs pure Python exact baseline speedup benchmark
     (bit-identical outputs verified!).
  7. ZC -> Lean 4.36.0 certificate round-trip match + Lean 4.36.0 `-DwarningAsError=true`
     typecheck + `#print axioms` audit strictly within `{propext, Classical.choice, Quot.sound}`.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"
PROJ_DIR = ROOT / "projects" / "math_cert_hunter"
SRC_DIR = PROJ_DIR / "src"
CSRC_DIR = ROOT / "csrc"
LEAN_FILE = ROOT / "lean4" / "ZcvidOptConstCert.lean"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_bin() -> Path:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).exists():
        return Path(env_bin)
    candidates = [
        Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean",
        Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe",
    ]
    for c in candidates:
        if c.exists():
            return c
    which = shutil.which("lean")
    if which:
        return Path(which)
    raise RuntimeError("Lean 4.36.0 binary not found")


def find_cc() -> str:
    for cc in ("gcc", "clang"):
        if shutil.which(cc):
            return cc
    raise RuntimeError("No C11 compiler (gcc/clang) found")


# ---------------------------------------------------------------------------
# 1. ZC syntax, formatting, and zero-float static audit
# ---------------------------------------------------------------------------


def test_fmt_strict_and_zero_float() -> None:
    zc_files = sorted(SRC_DIR.glob("*.zc"))
    assert len(zc_files) >= 3, f"Expected >=3 .zc files in {SRC_DIR}, found {zc_files}"

    # 1a. zc fmt --check
    res_fmt = subprocess.run(
        [str(ZC_BIN), "fmt", "--check", *[str(f) for f in zc_files]],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    assert res_fmt.returncode == 0, f"zc fmt --check failed:\n{res_fmt.stdout}\n{res_fmt.stderr}"

    # 1b. --strict-syntax check-only
    res_chk = subprocess.run(
        [str(ZC_BIN), str(SRC_DIR / "main.zc"), "--check-only", "--strict-syntax"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    assert res_chk.returncode == 0, f"--strict-syntax failed:\n{res_chk.stdout}\n{res_chk.stderr}"

    # 1c. Zero-float source audit on all ZC files (strip // comments and string literals)
    float_type_re = re.compile(r"\b(?:f32|f64|float|double)\b")
    float_lit_re = re.compile(r"(?<![A-Za-z0-9_.])\d+\.\d+(?![A-Za-z0-9_.])")
    for path in zc_files:
        text = path.read_text(encoding="utf-8")
        for lineno, raw_line in enumerate(text.splitlines(), 1):
            code = raw_line.split("//", 1)[0]
            code = re.sub(r'b?"[^"]*"', '""', code)
            assert not float_type_re.search(code), (
                f"Float type found in {path.name}:{lineno}: {raw_line}"
            )
            assert not float_lit_re.search(code), (
                f"Float literal found in {path.name}:{lineno}: {raw_line}"
            )
    print("[PASS] 1. zc fmt --check, --strict-syntax, and zero-float audit passed.")


# ---------------------------------------------------------------------------
# 2. Strict C11 + zero-malloc (--wrap=malloc) + UBSan execution
# ---------------------------------------------------------------------------


def parse_certs(stdout: str) -> dict:
    c9 = {}
    pf = {}
    sg = {}
    ok_flag = False
    for line in stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith("C9_CERT "):
            m = re.match(
                r"C9_CERT k=(\d+) size=(\d+) time_us=(\d+) verified=(\d+) verts=\[([0-9,]*)\]",
                line,
            )
            assert m, f"Unparseable C9_CERT line: {line}"
            k = int(m.group(1))
            verts = [int(x) for x in m.group(5).split(",") if x]
            c9[k] = {
                "size": int(m.group(2)),
                "time_us": int(m.group(3)),
                "verified": int(m.group(4)),
                "verts": verts,
            }
        elif line.startswith("PF_CERT "):
            m = re.match(
                r"PF_CERT name=(\S+) n=(\d+) p_lb=(\d+) p_ub=(\d+) q=(\d+) time_us=(\d+) verified=(\d+) v=\[([0-9,]*)\]",
                line,
            )
            assert m, f"Unparseable PF_CERT line: {line}"
            name = m.group(1)
            pf[name] = {
                "n": int(m.group(2)),
                "p_lb": int(m.group(3)),
                "p_ub": int(m.group(4)),
                "q": int(m.group(5)),
                "time_us": int(m.group(6)),
                "verified": int(m.group(7)),
                "v": [int(x) for x in m.group(8).split(",") if x],
            }
        elif line.startswith("SG_CERT "):
            m = re.match(
                r"SG_CERT r=(\d+) m=(\d+) S=(\d+) init_num=(\d+) final_num=(\d+) den=(\d+) sweeps=(\d+) moves=(\d+) time_us=(\d+) verified=(\d+) P=\[([0-9,]*)\]",
                line,
            )
            assert m, f"Unparseable SG_CERT line: {line}"
            r = int(m.group(1))
            sg[r] = {
                "m": int(m.group(2)),
                "S": int(m.group(3)),
                "init_num": int(m.group(4)),
                "final_num": int(m.group(5)),
                "den": int(m.group(6)),
                "sweeps": int(m.group(7)),
                "moves": int(m.group(8)),
                "time_us": int(m.group(9)),
                "verified": int(m.group(10)),
                "P": [int(x) for x in m.group(11).split(",") if x],
            }
        elif line == "math_cert_hunter_ok: 1":
            ok_flag = True
    assert ok_flag, f"Missing math_cert_hunter_ok: 1 in output:\n{stdout}"
    return {"c9": c9, "pf": pf, "sg": sg}


def build_and_run_zc() -> dict:
    cc = find_cc()
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        c_out = td_path / "math_cert_hunter.c"
        wrap_c = td_path / "wrap_malloc.c"
        bin_o3 = td_path / "hunter_o3_nomalloc"
        bin_ubsan = td_path / "hunter_ubsan"

        # Emit C11 via zc
        subprocess.run(
            [
                str(ZC_BIN),
                str(SRC_DIR / "main.zc"),
                "--strict-syntax",
                "--emit-c",
                str(c_out),
            ],
            cwd=str(ROOT),
            check=True,
        )

        # Linker malloc-trap shim (proves ZERO heap allocations at runtime)
        wrap_c.write_text(
            """
#include <stdlib.h>
#include <stdio.h>
void *__wrap_malloc(size_t n) { fprintf(stderr, "FORBIDDEN malloc(%zu)\\n", n); abort(); }
void *__wrap_calloc(size_t a, size_t b) { fprintf(stderr, "FORBIDDEN calloc(%zu,%zu)\\n", a, b); abort(); }
void *__wrap_realloc(void *p, size_t n) { (void)p; fprintf(stderr, "FORBIDDEN realloc(%zu)\\n", n); abort(); }
""",
            encoding="utf-8",
        )

        # Compile -O3 -Wall -Wextra -Werror -UNDEBUG (with --wrap=malloc/calloc/realloc on Linux ELF)
        use_elf_wrap = sys.platform.startswith("linux")
        compile_o3_cmd = [
            cc,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-UNDEBUG",
            "-I",
            str(CSRC_DIR),
            str(c_out),
            str(CSRC_DIR / "zclang_std_shim.c"),
        ]
        if use_elf_wrap:
            compile_o3_cmd += [
                str(wrap_c),
                "-Wl,--wrap=malloc",
                "-Wl,--wrap=calloc",
                "-Wl,--wrap=realloc",
            ]
        compile_o3_cmd += [
            "-lm",
            "-lpthread",
            "-o",
            str(bin_o3),
        ]
        subprocess.run(compile_o3_cmd, check=True)

        res_o3 = subprocess.run([str(bin_o3)], capture_output=True, text=True, check=True)
        certs_o3 = parse_certs(res_o3.stdout)

        # Compile with UBSan (-fsanitize=undefined -fno-sanitize-recover=all)
        subprocess.run(
            [
                cc,
                "-std=c11",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-UNDEBUG",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                "-I",
                str(CSRC_DIR),
                str(c_out),
                str(CSRC_DIR / "zclang_std_shim.c"),
                "-lm",
                "-lpthread",
                "-o",
                str(bin_ubsan),
            ],
            check=True,
        )
        res_ub = subprocess.run([str(bin_ubsan)], capture_output=True, text=True, check=True)
        certs_ub = parse_certs(res_ub.stdout)

        # Verify bit-identical certificates between -O3/nomalloc and UBSan
        for k in (2, 3, 4, 5):
            assert certs_o3["c9"][k]["verts"] == certs_ub["c9"][k]["verts"]
        for name in ("av1324_slot8", "transfer16"):
            assert certs_o3["pf"][name]["p_lb"] == certs_ub["pf"][name]["p_lb"]
            assert certs_o3["pf"][name]["p_ub"] == certs_ub["pf"][name]["p_ub"]
            assert certs_o3["pf"][name]["v"] == certs_ub["pf"][name]["v"]
        for r in (4, 5):
            assert certs_o3["sg"][r]["final_num"] == certs_ub["sg"][r]["final_num"]
            assert certs_o3["sg"][r]["P"] == certs_ub["sg"][r]["P"]

        print("[PASS] 2. Strict C11 -O3 -Werror, --wrap=malloc (0 malloc), and UBSan clean.")
        return certs_o3


# ---------------------------------------------------------------------------
# 3. Independent exact Python verification (zero floats!)
# ---------------------------------------------------------------------------


def c7_is_adj_exact(k: int, u: int, v: int) -> bool:
    if u == v:
        return True
    xu, xv = u, v
    for _ in range(k):
        cu, cv = xu % 7, xv % 7
        xu //= 7
        xv //= 7
        d = (cu - cv) % 7
        if 2 <= d <= 5:
            return False
    return True


def build_av1324_slot8_py() -> list[list[int]]:
    a = [[0] * 8 for _ in range(8)]
    for i in range(8):
        a[i][i] = 3
        if i + 1 < 8:
            a[i][i + 1] = 1
        if i >= 1:
            a[i][i - 1] = 2
        if i >= 2:
            a[i][i - 2] = 1
        if i >= 3:
            a[i][i - 3] = 1
    a[0][1] = 2
    a[1][2] = 2
    return a


def build_transfer16_py() -> list[list[int]]:
    a = [[0] * 16 for _ in range(16)]
    for i in range(16):
        a[i][i] = 4
        if i + 1 < 16:
            a[i][i + 1] = 2
        if i + 2 < 16:
            a[i][i + 2] = 1
        if i >= 1:
            a[i][i - 1] = 2
        if i >= 2:
            a[i][i - 2] = 1
    return a


def eval_k4_num_py(P: list[list[int]], m: int, S: int) -> int:
    tot = 0
    for a in range(m):
        Pa = P[a]
        for b in range(m):
            pab = Pa[b]
            qab = S - pab
            Pb = P[b]
            for c in range(m):
                pabc = pab * Pa[c] * Pb[c]
                qabc = qab * (S - Pa[c]) * (S - Pb[c])
                if pabc == 0 and qabc == 0:
                    continue
                Pc = P[c]
                sp = 0
                sq = 0
                for d in range(m):
                    sp += Pa[d] * Pb[d] * Pc[d]
                    sq += (S - Pa[d]) * (S - Pb[d]) * (S - Pc[d])
                tot += pabc * sp + qabc * sq
    return tot


def eval_k5_num_py(P: list[list[int]], m: int, S: int) -> int:
    tot = 0
    for a in range(m):
        Pa = P[a]
        for b in range(m):
            pab = Pa[b]
            qab = S - pab
            Pb = P[b]
            for c in range(m):
                pabc = pab * Pa[c] * Pb[c]
                qabc = qab * (S - Pa[c]) * (S - Pb[c])
                if pabc == 0 and qabc == 0:
                    continue
                Pc = P[c]
                for d in range(m):
                    pabcd = pabc * Pa[d] * Pb[d] * Pc[d]
                    qabcd = qabc * (S - Pa[d]) * (S - Pb[d]) * (S - Pc[d])
                    if pabcd == 0 and qabcd == 0:
                        continue
                    Pd = P[d]
                    sp = 0
                    sq = 0
                    for e in range(m):
                        sp += Pa[e] * Pb[e] * Pc[e] * Pd[e]
                        sq += (S - Pa[e]) * (S - Pb[e]) * (S - Pc[e]) * (S - Pd[e])
                    tot += pabcd * sp + qabcd * sq
    return tot


def verify_all_certs_exact(certs: dict) -> None:
    # Track 1: C_9
    expected_min = {2: 10, 3: 33, 4: 108, 5: 366}
    for k, min_sz in expected_min.items():
        c = certs["c9"][k]
        verts = c["verts"]
        assert c["verified"] == 1
        assert c["size"] == len(verts)
        assert c["size"] >= min_sz, f"k={k}: expected >={min_sz}, got {c['size']}"
        assert len(set(verts)) == len(verts), f"k={k}: duplicate vertices"
        bound = 7**k
        assert all(0 <= v < bound for v in verts), f"k={k}: vertex out of range"
        for i in range(len(verts)):
            for j in range(i + 1, len(verts)):
                assert not c7_is_adj_exact(k, verts[i], verts[j]), (
                    f"k={k}: adjacent pair ({verts[i]}, {verts[j]})"
                )
    sz2, sz3, sz4, sz5 = (certs["c9"][k]["size"] for k in (2, 3, 4, 5))
    assert sz2**3 < sz3**2
    assert sz3**4 < sz4**3
    assert sz4**5 < sz5**4
    assert 3256**5 < sz5 * (1000**5)

    # Track 2(a): Perron-Frobenius exact rational Collatz-Wielandt check
    mats = {
        "av1324_slot8": build_av1324_slot8_py(),
        "transfer16": build_transfer16_py(),
    }
    for name, A in mats.items():
        c = certs["pf"][name]
        n = c["n"]
        v = c["v"]
        p_lb, p_ub, q = c["p_lb"], c["p_ub"], c["q"]
        assert c["verified"] == 1 and n == len(A) and len(v) == n
        assert q > 0 and all(x > 0 for x in v)
        assert p_lb <= p_ub
        for i in range(n):
            wi = sum(A[i][j] * v[j] for j in range(n))
            assert p_lb * v[i] <= q * wi <= p_ub * v[i], f"PF violation on {name} row {i}"
        # Tight sandwich check using exact Fraction
        width = Fraction(p_ub - p_lb, q)
        assert width < Fraction(1, 10000), f"PF sandwich too wide on {name}: {width}"

    # Track 2(b): Step-graphon exact rational K_4 & K_5 verification
    for r in (4, 5):
        c = certs["sg"][r]
        m, S = c["m"], c["S"]
        flat = c["P"]
        assert c["verified"] == 1 and len(flat) == m * m
        P = [flat[i * m : (i + 1) * m] for i in range(m)]
        for i in range(m):
            for j in range(m):
                assert P[i][j] == P[j][i], f"SG r={r} not symmetric at ({i},{j})"
                assert 0 <= P[i][j] <= S, f"SG r={r} entry out of bounds at ({i},{j})"
        edges = r * (r - 1) // 2
        expected_den = (m**r) * (S**edges)
        assert c["den"] == expected_den
        recomputed = eval_k4_num_py(P, m, S) if r == 4 else eval_k5_num_py(P, m, S)
        assert recomputed == c["final_num"], (
            f"SG r={r} mismatch: ZC={c['final_num']} vs exact Python={recomputed}"
        )
        assert c["final_num"] < c["init_num"], f"SG r={r} did not improve over initial seed"
        density = Fraction(c["final_num"], c["den"])
        assert Fraction(0, 1) <= density <= Fraction(1, 1)

    print("[PASS] 3. Independent exact Python (int/Fraction) verification passed for all tracks.")


# ---------------------------------------------------------------------------
# 4. Head-to-head ZC (-O3) vs Pure Python speedup benchmark (bit-identical)
# ---------------------------------------------------------------------------


def py_xorshift64(x: int) -> int:
    mask = (1 << 64) - 1
    x = (x ^ ((x << 13) & mask)) & mask
    x = (x ^ (x >> 7)) & mask
    x = (x ^ ((x << 17) & mask)) & mask
    return x


def py_pf_transfer16_bench() -> tuple[int, int, list[int], float]:
    t0 = time.perf_counter()
    A = build_transfer16_py()
    n = 16
    vec_scale = 1000000
    q = 100000
    v = [vec_scale] * n
    for _ in range(300):
        w = [sum(A[i][j] * v[j] for j in range(n)) for i in range(n)]
        max_w = max(1, max(w))
        v = [max(1, (wi * vec_scale) // max_w) for wi in w]
    w = [sum(A[i][j] * v[j] for j in range(n)) for i in range(n)]
    p_lb = min((q * w[i]) // v[i] for i in range(n))
    p_ub = max((q * w[i] + v[i] - 1) // v[i] for i in range(n))
    dt_us = (time.perf_counter() - t0) * 1e6
    return p_lb, p_ub, v, dt_us


def py_sg_k4_m8_bench() -> tuple[int, list[int], float]:
    m, S = 8, 4
    rng = 0x2468_ACE1_3579_1111
    P = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i, m):
            rng = py_xorshift64(rng)
            val = rng % (S + 1)
            P[i][j] = P[j][i] = val
    t0 = time.perf_counter()
    cur = eval_k4_num_py(P, m, S)
    for _ in range(8):
        improved = False
        for i in range(m):
            for j in range(i, m):
                old_v = P[i][j]
                best_v = old_v
                best_n = cur
                for v in range(S + 1):
                    if v == old_v:
                        continue
                    P[i][j] = P[j][i] = v
                    cand = eval_k4_num_py(P, m, S)
                    if cand < best_n:
                        best_n = cand
                        best_v = v
                P[i][j] = P[j][i] = best_v
                if best_n < cur:
                    cur = best_n
                    improved = True
        if not improved:
            break
    dt_us = (time.perf_counter() - t0) * 1e6
    flat = [P[i][j] for i in range(m) for j in range(m)]
    return cur, flat, dt_us


def py_c7_k3_ils_bench() -> tuple[int, list[int], float]:
    """Exact pure-Python replica of ZC's C_7^3 modular-lattice + 400-step ILS kernel."""
    k = 3
    n = 343
    coords = []
    for v in range(n):
        c = []
        x = v
        for _ in range(k):
            c.append(x % 7)
            x //= 7
        coords.append(tuple(c))
    nbr_delta = []
    for idx in range(27):
        d = []
        x = idx
        for _ in range(k):
            r = x % 3
            x //= 3
            d.append(0 if r == 0 else (1 if r == 1 else 6))
        nbr_delta.append(tuple(d))

    def get_nbrs(u: int) -> list[int]:
        cu = coords[u]
        out = []
        for idx in range(1, 27):
            bd = nbr_delta[idx]
            v = 0
            for j in (2, 1, 0):
                c = cu[j] + bd[j]
                if c >= 7:
                    c -= 7
                v = v * 7 + c
            out.append(v)
        return out

    def is_adj_fast(u: int, v: int) -> bool:
        if u == v:
            return True
        cu, cv = coords[u], coords[v]
        for j in range(3):
            d = cu[j] - cv[j]
            if d < 0:
                d += 7
            if 2 <= d <= 5:
                return False
        return True

    t0 = time.perf_counter()
    in_set = [False] * n
    deg_in = [0] * n
    cur_list: list[int] = []

    def add_v(u: int) -> None:
        in_set[u] = True
        cur_list.append(u)
        for w in get_nbrs(u):
            deg_in[w] += 1

    def rem_v(u: int) -> None:
        in_set[u] = False
        idx = cur_list.index(u)
        cur_list[idx] = cur_list[-1]
        cur_list.pop()
        for w in get_nbrs(u):
            deg_in[w] -= 1

    w3 = (1, 2, 4)
    for v in range(n):
        cu = coords[v]
        if (w3[0] * cu[0] + w3[1] * cu[1] + w3[2] * cu[2]) % 9 == 0:
            add_v(v)
    while True:
        max_d, worst = 0, -1
        for u in cur_list:
            if deg_in[u] > max_d:
                max_d, worst = deg_in[u], u
        if max_d == 0:
            break
        rem_v(worst)
    for v in range(n):
        if not in_set[v] and deg_in[v] == 0:
            add_v(v)

    best_list = list(cur_list)
    rng = 1000
    stall = 0
    for _ in range(400):
        improved = False
        rng = py_xorshift64(rng)
        start = rng % len(cur_list)
        sz = len(cur_list)
        for t in range(sz):
            u = cur_list[(start + t) % sz]
            nbrs = get_nbrs(u)
            tight = [w for w in nbrs if not in_set[w] and deg_in[w] == 1]
            tc = len(tight)
            if tc >= 2:
                for i in range(tc):
                    if improved:
                        break
                    for j in range(i + 1, tc):
                        if not is_adj_fast(tight[i], tight[j]):
                            v1, v2 = tight[i], tight[j]
                            rem_v(u)
                            add_v(v1)
                            add_v(v2)
                            for w in tight:
                                if not in_set[w] and deg_in[w] == 0:
                                    add_v(w)
                            improved = True
                            break
            if improved:
                break
        if improved:
            stall = 0
            if len(cur_list) > len(best_list):
                best_list = list(cur_list)
            continue
        stall += 1
        if stall % 15 == 0:
            if len(cur_list) < len(best_list) - 1:
                in_set = [False] * n
                deg_in = [0] * n
                cur_list = []
                for u in best_list:
                    add_v(u)
            kick_v = -1
            for _t in range(60):
                rng = py_xorshift64(rng)
                cand = rng % n
                if not in_set[cand] and 1 <= deg_in[cand] <= 2:
                    kick_v = cand
                    break
            if kick_v >= 0:
                for w in get_nbrs(kick_v):
                    if in_set[w]:
                        rem_v(w)
                add_v(kick_v)
                rng = py_xorshift64(rng)
                off = rng % n
                for i in range(n):
                    w = (off + i) % n
                    if not in_set[w] and deg_in[w] == 0:
                        add_v(w)
                if len(cur_list) > len(best_list):
                    best_list = list(cur_list)
                    stall = 0
        else:
            for _t in range(20):
                rng = py_xorshift64(rng)
                u = cur_list[rng % len(cur_list)]
                nbrs = get_nbrs(u)
                tight = [w for w in nbrs if not in_set[w] and deg_in[w] == 1]
                if tight:
                    rng = py_xorshift64(rng)
                    v = tight[rng % len(tight)]
                    rem_v(u)
                    add_v(v)
                    for w in nbrs:
                        if not in_set[w] and deg_in[w] == 0:
                            add_v(w)
                    if len(cur_list) > len(best_list):
                        best_list = list(cur_list)
                        stall = 0
                    break
    dt_us = (time.perf_counter() - t0) * 1e6
    best_list.sort()
    return len(best_list), best_list, dt_us


def benchmark_zc_vs_python(certs: dict) -> None:
    # 1. C_7^3 ILS exact bit-identical match & speedup
    py_sz3, py_verts3, py_us3 = py_c7_k3_ils_bench()
    zc_us3 = max(1, certs["c9"][3]["time_us"])
    assert py_sz3 == certs["c9"][3]["size"] == 33
    assert py_verts3 == certs["c9"][3]["verts"], "Bit-identical C_7^3 mismatch vs Python!"
    sp_c7 = py_us3 / zc_us3

    # 2. Perron-Frobenius transfer16 exact bit-identical match & speedup
    py_lb, py_ub, py_v, py_us_pf = py_pf_transfer16_bench()
    zc_us_pf = max(1, certs["pf"]["transfer16"]["time_us"])
    assert (py_lb, py_ub, py_v) == (
        certs["pf"]["transfer16"]["p_lb"],
        certs["pf"]["transfer16"]["p_ub"],
        certs["pf"]["transfer16"]["v"],
    )
    sp_pf = py_us_pf / zc_us_pf

    # 3. Step-graphon K_4 (m=8, S=4) coordinate descent exact bit-identical match & speedup
    py_num4, py_p4, py_us_sg = py_sg_k4_m8_bench()
    zc_us_sg = max(1, certs["sg"][4]["time_us"])
    assert py_num4 == certs["sg"][4]["final_num"]
    assert py_p4 == certs["sg"][4]["P"]
    sp_sg = py_us_sg / zc_us_sg

    print(
        f"[PASS] 4. Bit-identical ZC (-O3) vs pure Python speedups:\n"
        f"          C_7^3 ILS (33 verts):    ZC={zc_us3:6d} us vs Py={py_us3:9.1f} us -> {sp_c7:6.1f}x\n"
        f"          PF transfer16 (300 it):  ZC={zc_us_pf:6d} us vs Py={py_us_pf:9.1f} us -> {sp_pf:6.1f}x\n"
        f"          SG K_4 m=8 S=4 descent:  ZC={zc_us_sg:6d} us vs Py={py_us_sg:9.1f} us -> {sp_sg:6.1f}x"
    )
    assert sp_c7 >= 5.0 and sp_sg >= 5.0, (
        f"Expected strong ZC speedup over Python, got C7={sp_c7:.1f}x, SG={sp_sg:.1f}x"
    )


# ---------------------------------------------------------------------------
# 5. ZC -> Lean 4.36.0 round-trip consistency & kernel verification
# ---------------------------------------------------------------------------


def extract_lean_nat_list(lean_src: str, def_name: str) -> list[int]:
    m = re.search(rf"def {re.escape(def_name)}\s*:\s*List Nat\s*:=\s*\[([^\]]+)\]", lean_src, re.S)
    assert m, f"Missing definition `{def_name}` in {LEAN_FILE}"
    return [int(tok.strip()) for tok in m.group(1).split(",") if tok.strip()]


def strip_lean_comments(src: str) -> str:
    # Strip block comments `/- ... -/` (non-nested) and line comments `-- ...`
    no_block = re.sub(r"/-[\s\S]*?-/", "", src)
    return "\n".join(line.split("--", 1)[0] for line in no_block.splitlines())


def test_lean_roundtrip_and_kernel(certs: dict) -> None:
    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    lean_code = strip_lean_comments(lean_src)

    # 5a. Static forbidden-construct audit on Lean code (comments stripped)
    assert not re.search(r"\bsorry\b", lean_code), "Forbidden `sorry` found in Lean code"
    assert not re.search(r"\bnative_decide\b", lean_code), "Forbidden `native_decide` found in Lean code"
    assert not re.search(r"^\s*import\b", lean_code, re.M), "Pure Lean 4.36.0 Core file must have 0 imports"

    # 5b. Exact witness round-trip equality: ZC stdout == Lean 4 constants
    assert extract_lean_nat_list(lean_src, "c7_k2_witness") == certs["c9"][2]["verts"]
    assert extract_lean_nat_list(lean_src, "c7_k3_witness") == certs["c9"][3]["verts"]
    assert extract_lean_nat_list(lean_src, "c7_k4_witness") == certs["c9"][4]["verts"]
    assert extract_lean_nat_list(lean_src, "c7_k5_witness") == certs["c9"][5]["verts"]
    assert extract_lean_nat_list(lean_src, "av1324Slot8VecList") == certs["pf"]["av1324_slot8"]["v"]
    assert extract_lean_nat_list(lean_src, "transfer16VecList") == certs["pf"]["transfer16"]["v"]
    assert extract_lean_nat_list(lean_src, "sgK4M8List") == certs["sg"][4]["P"]
    assert extract_lean_nat_list(lean_src, "sgK5M6List") == certs["sg"][5]["P"]

    # Also check exact spectral bounds & step-graphon numerators appear in Lean theorems
    assert str(certs["pf"]["av1324_slot8"]["p_lb"]) in lean_src
    assert str(certs["pf"]["av1324_slot8"]["p_ub"]) in lean_src
    assert str(certs["pf"]["transfer16"]["p_lb"]) in lean_src
    assert str(certs["pf"]["transfer16"]["p_ub"]) in lean_src
    assert str(certs["sg"][4]["final_num"]) in lean_src
    assert str(certs["sg"][5]["final_num"]) in lean_src

    # 5c. Run Lean 4.36.0 with -DwarningAsError=true and audit `#print axioms`
    lean_bin = find_lean_bin()
    t0 = time.perf_counter()
    res = subprocess.run(
        [str(lean_bin), "-DwarningAsError=true", str(LEAN_FILE)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    dt = time.perf_counter() - t0
    assert res.returncode == 0, (
        f"Lean 4.36.0 failed (rc={res.returncode}):\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
    )
    assert res.stderr.strip() == "", f"Unexpected Lean stderr:\n{res.stderr}"

    axiom_lines = [ln for ln in res.stdout.splitlines() if "depends on axioms" in ln or "does not depend on any axioms" in ln]
    assert len(axiom_lines) >= 20, f"Expected >=20 #print axioms lines, got {len(axiom_lines)}"
    for ln in axiom_lines:
        assert "sorryAx" not in ln and "Lean.ofReduceBool" not in ln, f"Forbidden axiom in: {ln}"
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ln)
        if m:
            used = {a.strip() for a in m.group(1).split(",") if a.strip()}
            extra = used - ALLOWED_AXIOMS
            assert not extra, f"Disallowed axioms {extra} in line: {ln}"

    print(
        f"[PASS] 5. ZC -> Lean 4.36.0 round-trip & kernel verification passed "
        f"({len(axiom_lines)} theorems audited, 0 warnings, 0 sorry, {dt:.2f}s)."
    )


def main() -> int:
    test_fmt_strict_and_zero_float()
    certs = build_and_run_zc()
    verify_all_certs_exact(certs)
    benchmark_zc_vs_python(certs)
    test_lean_roundtrip_and_kernel(certs)
    print("\nALL MATH_CERT_HUNTER CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
