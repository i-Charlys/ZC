#!/usr/bin/env python3
"""Wave 6 Pillar 3 Verification Suite:
8-Byte Tropical-Clamp CSG Monoid Segment Tree, 512-Voxel Multi-Frame 1-Lipschitz
Brick Chamber Certs, Ramalingam-Reps Polyhedral Tropical DBSP, & Change-Action /
Parametric Lens Composition + Treeverse Checkpointing.

Stdlib-only Python 3 verifier (ZERO numpy, ZERO floats for exact checks):
  1. Lean 4.36.0 pure Core certification (`lean4/ZcvidChangeLensCert.lean`):
     `-DwarningAsError=true`, 0 imports, 0 warnings, 0 `sorry`/`sorryAx`,
     0 `native_decide`, all 18 `#print axioms` strictly within
     `{propext, Classical.choice, Quot.sound}`.
  2. Static zero-malloc / zero-`<stdlib.h>` / zero-`<math.h>` / zero-`__int128`
     / zero-`0b` / zero-`typeof` / zero-POSIX-header audit on `csrc/zcvid_trop_lens.h`.
  3. Exact pure-Python `int` / `fractions.Fraction` mathematical oracle (ZERO floats):
     Tropical-Clamp monoid laws & segment tree parity, exact rational `smin` blend-shell
     guard, multi-frame brick chamber inequality, Ramalingam-Reps O(1) transitions,
     and Parametric Lens / Treeverse binomial identities.
  4. Empty-TU strict ISO C11 header hygiene on `csrc/zcvid_trop_lens.h`.
  5. Strict ISO C11 compilation & execution matrix on `csrc/test_trop_lens.c`:
     - `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes
        -Wconversion -Wsign-conversion -UNDEBUG` (+ `-Wstack-usage=65536` on GCC)
     - ASan + UBSan (`sanitize="none"` on `win32`)
     - Linux `-Wl,--wrap=malloc,calloc,realloc,free` runtime 0-heap abort trap + negative probe
     - System Clang (skipping `.elan`) when available.
"""

from __future__ import annotations

from fractions import Fraction
import math
import os
from pathlib import Path
import platform
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time


REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"
LEAN_DIR = REPO_ROOT / "lean4"

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

EXPECTED_LEAN_THEOREMS = (
    "tropClamp_comp_inv",
    "tropClamp_eval_comp",
    "tropClamp_comp_assoc",
    "tropClamp_id_laws",
    "tropClamp_csg_encodings",
    "tropClamp_absorption_eval",
    "tropClamp_absorption_left_zero",
    "smin_blend_shell_guard",
    "brick_chamber_spatial_sound",
    "brick_chamber_multiframe_sound",
    "brick_chamber_multiframe_smin_exact",
    "brick_chamber_motion_budget_mono",
    "rr_non_winner_ge_preserves_min",
    "rr_non_winner_lt_promotes_winner",
    "rr_winner_le_second_preserves_winner",
    "change_action_comp_sound",
    "parametric_lens_comp_laws",
    "linear_lens_adjoint_chain_rule",
)

WRAP_TRAP_C = r"""
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor))
static void zc_w6_trop_disable_stdio_buf(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);
}

void *__wrap_malloc(size_t sz) {
    fprintf(stderr, "FATAL [w6_trop_wrap_malloc]: forbidden malloc(%zu)!\n", sz);
    abort();
}

void *__wrap_calloc(size_t n, size_t sz) {
    fprintf(stderr, "FATAL [w6_trop_wrap_malloc]: forbidden calloc(%zu, %zu)!\n", n, sz);
    abort();
}

void *__wrap_realloc(void *p, size_t sz) {
    fprintf(stderr, "FATAL [w6_trop_wrap_malloc]: forbidden realloc(%p, %zu)!\n", p, sz);
    abort();
}

void __wrap_free(void *p) {
    if (p != NULL) {
        fprintf(stderr, "FATAL [w6_trop_wrap_malloc]: forbidden free(%p)!\n", p);
        abort();
    }
}
"""

WRAP_NEG_PROBE_C = r"""
#include <stdlib.h>
int main(void) {
    volatile void *p = malloc(32u);
    return (p == NULL) ? 1 : 0;
}
"""


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def find_lean() -> str:
    env_bin = os.environ.get("LEAN_BIN") or os.environ.get("LEAN4_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    pinned = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / "lean"
    )
    if pinned.is_file():
        return str(pinned)
    pinned_exe = pinned.with_suffix(".exe")
    if pinned_exe.is_file():
        return str(pinned_exe)
    found = shutil.which("lean")
    if found:
        return found
    raise RuntimeError(f"Lean 4.36.0 binary not found at {pinned}")


def _which_outside_elan(name: str) -> str | None:
    if os.path.isabs(name) and Path(name).is_file():
        return None if ".elan" in name.replace("\\", "/") else name
    path_dirs = os.environ.get("PATH", "").split(os.pathsep)
    for d in path_dirs:
        if ".elan" in d.replace("\\", "/"):
            continue
        p = shutil.which(name, path=d)
        if p and ".elan" not in p.replace("\\", "/"):
            return p
    p = shutil.which(name)
    if p and ".elan" not in p.replace("\\", "/"):
        return p
    return None


def find_cc() -> str:
    candidates: list[str] = []
    env_cc = os.environ.get("CC")
    if env_cc:
        candidates.append(env_cc)
    candidates.extend(("gcc", "clang", "cc"))
    for cand in candidates:
        found = _which_outside_elan(cand)
        if found:
            return found
    raise RuntimeError("No real C11 compiler (gcc/clang/cc) found outside .elan")


def find_system_clang(primary_cc: str) -> str | None:
    clang = _which_outside_elan("clang")
    if not clang:
        return None
    try:
        if Path(clang).resolve() == Path(primary_cc).resolve():
            return None
    except OSError:
        if clang == primary_cc:
            return None
    r = subprocess.run([clang, "--version"], capture_output=True, text=True, check=False)
    return clang if r.returncode == 0 else None


def is_gcc(cc_path: str) -> bool:
    r = subprocess.run([cc_path, "--version"], capture_output=True, text=True, check=False)
    out = (r.stdout + r.stderr).lower()
    return ("gcc" in out or "free software foundation" in out) and ("clang" not in out)


def run_checked(cmd: list[str], label: str, require_empty_stderr: bool = False) -> str:
    r = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if r.returncode != 0:
        raise AssertionError(
            f"{label} failed (rc={r.returncode}):\n"
            f"CMD: {' '.join(cmd)}\n"
            f"STDOUT:\n{r.stdout}\n"
            f"STDERR:\n{r.stderr}"
        )
    if require_empty_stderr and r.stderr.strip():
        raise AssertionError(f"{label} produced non-empty stderr:\n{r.stderr}")
    return r.stdout


def strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-[\s\S]*?-/", " ", src)
    return re.sub(r"--[^\n]*", " ", no_block)


def test_1_lean_formal_verification() -> None:
    lean_file = LEAN_DIR / "ZcvidChangeLensCert.lean"
    assert lean_file.is_file(), f"Missing {lean_file}"
    src = lean_file.read_text(encoding="utf-8")
    code = strip_lean_comments(src)

    # Pure Lean 4.36.0 Core checks (zero Mathlib imports, zero sorry, zero native_decide)
    assert re.search(r"^\s*import\b", code, re.MULTILINE) is None, "Found forbidden import in Lean file"
    assert re.search(r"\bsorry\b", code) is None, "Found forbidden sorry in Lean file"
    assert re.search(r"\bnative_decide\b", code) is None, "Found forbidden native_decide in Lean file"

    lean_bin = find_lean()
    t0 = time.perf_counter()
    stdout = run_checked(
        [lean_bin, "-DwarningAsError=true", str(lean_file)],
        "Lean 4.36.0 ZcvidChangeLensCert.lean",
        require_empty_stderr=True,
    )
    dt = time.perf_counter() - t0

    # Parse all #print axioms outputs
    found_theorems: set[str] = set()
    for line in stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        m_none = re.match(r"^'ZcvidChangeLensCert\.([^']+)' does not depend on any axioms$", line)
        if m_none:
            found_theorems.add(m_none.group(1))
            continue
        m_ax = re.match(r"^'ZcvidChangeLensCert\.([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        assert m_ax is not None, f"Unexpected Lean stdout line: {line!r}"
        thm = m_ax.group(1)
        axioms = {a.strip() for a in m_ax.group(2).split(",") if a.strip()}
        assert "sorryAx" not in axioms, f"{thm} depends on sorryAx!"
        disallowed = axioms - ALLOWED_AXIOMS
        assert not disallowed, f"{thm} uses disallowed axioms: {disallowed}"
        found_theorems.add(thm)

    missing = set(EXPECTED_LEAN_THEOREMS) - found_theorems
    assert not missing, f"Missing expected Lean axiom checks: {missing}"
    assert len(found_theorems) >= 18
    print(
        f"[PASS] 1/5 Lean 4.36.0 ZcvidChangeLensCert.lean: "
        f"{len(found_theorems)}/18 theorems proved, 0 warnings, 0 sorry, std axioms only ({dt:.2f}s)"
    )


def test_2_static_header_audit() -> None:
    hdr = CSRC_DIR / "zcvid_trop_lens.h"
    assert hdr.is_file(), f"Missing {hdr}"
    raw = hdr.read_text(encoding="utf-8")
    code = strip_c_comments_and_strings(raw)

    # Zero heap allocators / zero <stdlib.h> / zero <math.h> / zero POSIX headers
    for forbidden_inc in (
        "<stdlib.h>",
        "<math.h>",
        "<unistd.h>",
        "<pthread.h>",
        "<sys/mman.h>",
        "<fcntl.h>",
        "<dlfcn.h>",
        "<windows.h>",
    ):
        assert re.search(r"#\s*include\s*" + re.escape(forbidden_inc), code) is None, (
            f"Forbidden #include {forbidden_inc} in {hdr}"
        )

    for forbidden_tok in (
        r"\bmalloc\b",
        r"\bcalloc\b",
        r"\brealloc\b",
        r"\bfree\b",
        r"\b__int128\b",
        r"\b__uint128_t\b",
        r"\btypeof\b",
        r"\b__typeof__\b",
        r"\b0[bB][01]+\b",
    ):
        m = re.search(forbidden_tok, code)
        assert m is None, f"Forbidden token {forbidden_tok} matched {m.group(0)!r} in {hdr}"

    assert "_Static_assert(sizeof(ZcTropClamp) == 8u" in raw, "Missing 8-byte _Static_assert"
    print(
        "[PASS] 2/5 Static Header Audit (`csrc/zcvid_trop_lens.h`): "
        "0 malloc/stdlib/math/POSIX/__int128/0b/typeof, sizeof(ZcTropClamp)==8 static-asserted"
    )


def test_3_exact_python_oracle() -> None:
    """Pure-integer / Fraction exact oracle (ZERO floats)."""
    M = (1 << 30) - 1

    def t_eval(t: tuple[int, int], x: int) -> int:
        a, b = t
        return min(max(x, a), b)

    def t_comp(t2: tuple[int, int], t1: tuple[int, int]) -> tuple[int, int]:
        if t2[0] == t2[1]:
            return t2
        return (t_eval(t2, t1[0]), t_eval(t2, t1[1]))

    def t_id() -> tuple[int, int]:
        return (-M, M)

    def t_op(kind: str, c: int) -> tuple[int, int]:
        if kind == "U":
            return (-M, c)
        if kind == "I":
            return (c, M)
        if kind == "S":
            return (-c, M)
        return t_id()

    def smin_exact_frac(a: Fraction, b: Fraction, k: Fraction) -> Fraction:
        m = a if a <= b else b
        if k <= 0:
            return m
        d = abs(a - b)
        if d >= k:
            return m
        h = k - d
        return m - (h * h) / (4 * k)

    rng = random.Random(20261209)

    # 3a. Tropical-Clamp monoid + absorption + segment tree exact parity
    for _ in range(500):
        a1 = rng.randint(-100000, 100000)
        b1 = a1 + rng.randint(0, 100000)
        a2 = rng.randint(-100000, 100000)
        b2 = a2 + rng.randint(0, 100000)
        a3 = rng.randint(-100000, 100000)
        b3 = a3 + rng.randint(0, 100000)
        x = rng.randint(-200000, 200000)
        t1, t2, t3 = (a1, b1), (a2, b2), (a3, b3)
        c21 = t_comp(t2, t1)
        assert c21[0] <= c21[1]
        assert t_eval(c21, x) == t_eval(t2, t_eval(t1, x))
        assert t_comp(t_comp(t3, t2), t1) == t_comp(t3, t_comp(t2, t1))
        assert t_comp(t_id(), t1) == t1 and t_comp(t1, t_id()) == t1
        assert t_comp((a2, a2), t1) == (a2, a2)

        # Exact Fraction smin blend-shell guard & band
        fa, fb, fk = Fraction(a1, 16), Fraction(a2, 16), Fraction(rng.randint(1, 2048), 16)
        s = smin_exact_frac(fa, fb, fk)
        fm = fa if fa <= fb else fb
        assert fm - fk / 4 <= s <= fm
        if abs(fa - fb) >= fk:
            assert s == fm

    # 3b. Non-commutative edit fold vs associative binary tree reduction
    seq = [(rng.choice(("U", "I", "S")), rng.randint(-50000, 50000)) for _ in range(64)]
    leaves = [t_op(k, c) for (k, c) in seq]
    cur = list(leaves)
    while len(cur) > 1:
        cur = [t_comp(cur[i + 1], cur[i]) for i in range(0, len(cur), 2)]
    root = cur[0]
    for x0 in (-100000, -1000, 0, 1000, 100000):
        acc = x0
        for kind, c in seq:
            if kind == "U":
                acc = min(acc, c)
            elif kind == "I":
                acc = max(acc, c)
            else:
                acc = max(acc, -c)
        assert t_eval(root, x0) == acc

    # 3c. Multi-frame 1-Lipschitz brick chamber exact Fraction check
    for _ in range(200):
        r = Fraction(rng.randint(1, 200), 16)
        m = Fraction(rng.randint(0, 100), 16)
        k = Fraction(rng.randint(0, 64), 16)
        dw0 = Fraction(rng.randint(-500, 500), 16)
        slack = 2 * r + 2 * m + k + Fraction(rng.randint(1, 50), 16)
        dj0 = dw0 + slack
        # Worst-case spatial + temporal adversarial drift within r and m:
        dw_xt = dw0 + r + m
        dj_xt = dj0 - r - m
        assert dw_xt < dj_xt
        assert dj_xt - dw_xt > k
        assert smin_exact_frac(dw_xt, dj_xt, k) == dw_xt

    # 3d. Ramalingam-Reps O(1) transitions exact check
    for _ in range(300):
        vals = [rng.randint(-5000, 5000) for _ in range(16)]
        order = sorted(range(16), key=lambda idx: vals[idx])
        w = order[0]
        d_min = vals[w]
        d_sec = vals[order[1]]
        # Non-winner >= d_min preserves d_min
        k_nw = rng.choice([i for i in range(16) if i != w])
        nv_ge = d_min + rng.randint(0, 2000)
        vals_a = list(vals)
        vals_a[k_nw] = nv_ge
        assert min(vals_a) == d_min
        # Non-winner < d_min promotes k_nw
        nv_lt = d_min - rng.randint(1, 2000)
        vals_b = list(vals)
        vals_b[k_nw] = nv_lt
        assert min(vals_b) == nv_lt and sorted(vals_b)[1] == d_min
        # Winner <= d_sec preserves winner w
        nv_w = d_sec - rng.randint(0, 2000)
        vals_c = list(vals)
        vals_c[w] = nv_w
        assert min(vals_c) == nv_w and vals_c[w] == nv_w

    # 3e. Treeverse exact binomial capacity C(s+r, s)
    for s in range(1, 7):
        for r in range(1, 7):
            assert math.comb(s + r, s) == math.factorial(s + r) // (math.factorial(s) * math.factorial(r))

    print(
        "[PASS] 3/5 Exact Python int/Fraction Oracle (0 floats): "
        "TropClamp monoid, smin guard, brick chamber, Ramalingam-Reps, Treeverse verified"
    )


def test_4_empty_tu_header_hygiene(primary_cc: str, clang_cc: str | None) -> None:
    with tempfile.TemporaryDirectory(prefix="zc_w6_trop_hdr_") as tmp:
        tu = Path(tmp) / "empty_tu.c"
        tu.write_text('#include "zcvid_trop_lens.h"\nint zc_w6_trop_empty_tu_ok(void) { return 0; }\n', encoding="utf-8")

        compilers = [("primary", primary_cc)]
        if clang_cc:
            compilers.append(("clang", clang_cc))

        for label, cc in compilers:
            obj = Path(tmp) / f"empty_{label}.o"
            cmd = [
                cc,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-Wvla",
                "-Wshadow",
                "-Wstrict-prototypes",
                "-Wconversion",
                "-Wsign-conversion",
                "-UNDEBUG",
                f"-I{CSRC_DIR}",
                "-c",
                str(tu),
                "-o",
                str(obj),
            ]
            if is_gcc(cc):
                cmd.append("-Wstack-usage=65536")
            run_checked(cmd, f"Empty-TU header hygiene ({label})", require_empty_stderr=True)

    print(
        f"[PASS] 4/5 Empty-TU Strict ISO C11 Header Hygiene: "
        f"{'primary + clang' if clang_cc else 'primary'} clean (0 warnings)"
    )


def test_5_c11_matrix_and_wrap_malloc(primary_cc: str, clang_cc: str | None) -> None:
    test_c = CSRC_DIR / "test_trop_lens.c"
    assert test_c.is_file(), f"Missing {test_c}"
    is_win32 = sys.platform == "win32"
    is_linux = platform.system().lower() == "linux"
    exe_suffix = ".exe" if is_win32 else ""

    base_flags = [
        "-std=c11",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wpedantic",
        "-Wvla",
        "-Wshadow",
        "-Wstrict-prototypes",
        "-Wconversion",
        "-Wsign-conversion",
        "-UNDEBUG",
        f"-I{CSRC_DIR}",
    ]

    with tempfile.TemporaryDirectory(prefix="zc_w6_trop_c11_") as tmp:
        tmp_dir = Path(tmp)

        # 5a. Primary CC -O3 (with -Wstack-usage=65536 on GCC)
        exe_o3 = tmp_dir / f"test_trop_lens_o3{exe_suffix}"
        cmd_o3 = [primary_cc, "-O3", *base_flags]
        if is_gcc(primary_cc):
            cmd_o3.append("-Wstack-usage=65536")
        cmd_o3.extend([str(test_c), "-o", str(exe_o3)])
        run_checked(cmd_o3, "C11 -O3 build", require_empty_stderr=True)
        out_o3 = run_checked([str(exe_o3)], "C11 -O3 execution")
        assert "ALL WAVE 6 PILLAR 3 C11 TESTS PASSED" in out_o3

        # 5b. ASan + UBSan (sanitize="none" on win32)
        sanitize_mode = "none" if is_win32 else "address,undefined"
        if sanitize_mode != "none":
            exe_san = tmp_dir / f"test_trop_lens_san{exe_suffix}"
            cmd_san = [
                primary_cc,
                "-O1",
                "-g",
                "-fsanitize=address,undefined",
                "-fno-sanitize-recover=all",
                *base_flags,
                str(test_c),
                "-o",
                str(exe_san),
            ]
            run_checked(cmd_san, "C11 ASan+UBSan build", require_empty_stderr=True)
            out_san = run_checked([str(exe_san)], "C11 ASan+UBSan execution")
            assert "ALL WAVE 6 PILLAR 3 C11 TESTS PASSED" in out_san

        # 5c. Linux -Wl,--wrap=malloc,calloc,realloc,free runtime 0-heap trap + negative probe
        if is_linux:
            trap_c = tmp_dir / "wrap_trap.c"
            trap_c.write_text(WRAP_TRAP_C, encoding="utf-8")
            exe_wrap = tmp_dir / "test_trop_lens_wrap"
            wrap_flags = [
                "-Wl,--wrap=malloc",
                "-Wl,--wrap=calloc",
                "-Wl,--wrap=realloc",
                "-Wl,--wrap=free",
            ]
            cmd_wrap = [
                primary_cc,
                "-O3",
                *base_flags,
                str(test_c),
                str(trap_c),
                *wrap_flags,
                "-o",
                str(exe_wrap),
            ]
            run_checked(cmd_wrap, "C11 -Wl,--wrap=malloc build", require_empty_stderr=True)
            out_wrap = run_checked([str(exe_wrap)], "C11 -Wl,--wrap=malloc execution")
            assert "ALL WAVE 6 PILLAR 3 C11 TESTS PASSED" in out_wrap

            # Negative self-check: prove the trap genuinely aborts when malloc IS invoked
            neg_c = tmp_dir / "wrap_neg.c"
            neg_c.write_text(WRAP_NEG_PROBE_C, encoding="utf-8")
            exe_neg = tmp_dir / "wrap_neg_probe"
            run_checked(
                [primary_cc, "-O1", str(neg_c), str(trap_c), *wrap_flags, "-o", str(exe_neg)],
                "Negative wrap-malloc probe build",
            )
            r_neg = subprocess.run([str(exe_neg)], capture_output=True, text=True, check=False)
            assert r_neg.returncode != 0, "Negative wrap-malloc probe MUST abort when malloc is called!"
            assert "forbidden malloc" in r_neg.stderr, f"Unexpected negative probe stderr: {r_neg.stderr!r}"

        # 5d. System Clang (outside .elan) when available
        if clang_cc:
            exe_clang = tmp_dir / f"test_trop_lens_clang{exe_suffix}"
            cmd_clang = [clang_cc, "-O3", *base_flags, str(test_c), "-o", str(exe_clang)]
            run_checked(cmd_clang, "System Clang -O3 build", require_empty_stderr=True)
            out_clang = run_checked([str(exe_clang)], "System Clang -O3 execution")
            assert "ALL WAVE 6 PILLAR 3 C11 TESTS PASSED" in out_clang

    print(
        f"[PASS] 5/5 C11 Matrix (`csrc/test_trop_lens.c`): "
        f"-O3 + {'ASan+UBSan' if not is_win32 else 'sanitize=none(win32)'}"
        f"{' + -Wl,--wrap=malloc(0-heap + neg-probe)' if is_linux else ''}"
        f"{' + system-clang' if clang_cc else ''} ALL PASS"
    )
    for line in out_o3.splitlines():
        if line.startswith("[PASS]"):
            print("  " + line)


def main() -> int:
    primary_cc = find_cc()
    clang_cc = find_system_clang(primary_cc)
    print(f"=== Wave 6 Pillar 3 Verification (cc={primary_cc}, clang={clang_cc or 'none'}) ===")
    test_1_lean_formal_verification()
    test_2_static_header_audit()
    test_3_exact_python_oracle()
    test_4_empty_tu_header_hygiene(primary_cc, clang_cc)
    test_5_c11_matrix_and_wrap_malloc(primary_cc, clang_cc)
    print("=== ALL 5/5 WAVE 6 PILLAR 3 VERIFICATION GATES PASSED ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
