#!/usr/bin/env python3
"""Deterministic differential fuzz test for zc lift (pure C11 vs lifted ZC)."""
from __future__ import annotations

import os
import pathlib
import random
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zclang.c_lift import lift_c_source  # noqa: E402

ZC_BIN = ROOT / "bin" / "zc"


def _gen_c_program(rng: random.Random) -> tuple[str, list[int]]:
    n_iter = rng.randint(1, 20)
    k1 = rng.randint(1, 97)
    k2 = rng.randint(3, 61)
    k3 = rng.randint(0, 15)
    mask = rng.choice([0xFF, 0x3FF, 0xFFF, 0xFFFF])
    branch_mod = rng.randint(2, 7)
    src = f"""\
#include <stdint.h>

static uint32_t fuzz_kernel(uint32_t x) {{
    uint32_t acc = x;
    for (uint32_t i = 0; i < {n_iter}u; i++) {{
        if ((i % {branch_mod}u) == 0u) {{
            acc = (acc * {k1}u + i + {k2}u) & {mask}u;
        }} else {{
            acc = (acc ^ (i + {k3}u)) + {k2}u;
            acc = acc & {mask}u;
        }}
    }}
    return acc;
}}

int main(void) {{
    uint32_t r = fuzz_kernel({rng.randint(0, 500)}u);
    return (int)(r & 0x7Fu);
}}
"""
    return src, [n_iter, k1, k2, k3, mask, branch_mod]


def test_c_lift_differential_fuzz() -> None:
    n_seeds = int(os.environ.get("ZC_FUZZ_SEEDS", "25"))
    checked = 0
    with tempfile.TemporaryDirectory(prefix="zc_lift_fuzz_") as td:
        tdp = pathlib.Path(td)
        for seed in range(n_seeds):
            rng = random.Random(seed + 1337)
            c_src, _params = _gen_c_program(rng)
            c_file = tdp / f"s{seed}.c"
            c_bin = tdp / f"s{seed}_c"
            zc_file = tdp / f"s{seed}.zc"
            c_file.write_text(c_src, encoding="utf-8")

            r_cc = subprocess.run(
                ["gcc", "-std=c11", "-O1", "-fsanitize=undefined", "-fno-sanitize-recover=all", str(c_file), "-o", str(c_bin)],
                capture_output=True,
                text=True,
                timeout=30,
            )
            assert r_cc.returncode == 0, f"seed {seed}: C compile failed:\n{r_cc.stderr}"
            r_c_run = subprocess.run([str(c_bin)], capture_output=True, text=True, timeout=10)
            assert 0 <= r_c_run.returncode <= 127, f"seed {seed}: C runtime UB/crash rc={r_c_run.returncode}: {r_c_run.stderr}"

            lifted = lift_c_source(c_src, filename=str(c_file), allow_raw=False)
            assert lifted.zc_source, f"seed {seed}: lift_c_source produced empty output"
            zc_file.write_text(lifted.zc_source, encoding="utf-8")

            r_zc_run = subprocess.run(
                [str(ZC_BIN), str(zc_file), "--run", "--opt", "O2"],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=60,
            )
            assert r_zc_run.returncode == r_c_run.returncode, (
                f"seed {seed}: DIVERGENCE! C rc={r_c_run.returncode} vs ZC rc={r_zc_run.returncode}\n"
                f"--- ZC stderr ---\n{r_zc_run.stderr}\n--- C ---\n{c_src}\n--- ZC ---\n{lifted.zc_source}"
            )
            checked += 1
    print(f"  verified {checked}/{n_seeds} deterministic lifted C11 -> ZC seeds with 0 divergences")


if __name__ == "__main__":
    test_c_lift_differential_fuzz()
    print("PASS test_c_lift_differential_fuzz")
    print("ALL 1/1 PASSED")
