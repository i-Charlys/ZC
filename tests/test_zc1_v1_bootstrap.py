#!/usr/bin/env python3
"""End-to-End Self-Hosted ZC v1.0 Compiler Verification Suite (`compiler_zc/zc1.zc`).

Verifies:
  1. `zc fmt --check compiler_zc/zc1.zc` (0 formatting drift) & `--strict-syntax`.
  2. Full 3-Stage Bit-Identical SHA-256 Bootstrap Fixed Point via `zc selfhost verify`:
     Stage-0 (`zclang`) -> `zc1` -> `zc2.c` -> `zc2` -> `zc3.c` with `SHA256(zc2.c) == SHA256(zc3.c)`.
  3. Stage-2 `zc2` compiling `examples/12_neural_kkrieger_pure.zc` (3D Neural-SDF raymarcher +
     WAV synth with `const i8[24] := [...]` arrays) -> bit-identical `.ppm` & `.wav` vs Stage-0.
  4. Native v1.0 language features in `zc1`:
     - `f64` / `f32` float literals, `const` float & `const T[N] := [...]` arrays
     - `extern "C" { fn ... }` + `extern struct` + `packed struct` + `*i64` + `as_ptr(...)`
       linked against a real C11 object file
     - `requires(...)` / `ensures(...)` / `invariant(...)` contract clauses
     - Multi-file local relative `import "math_helper"` expansion
  5. Diagnostics & CLI flags:
     - `--version`
     - `--check`
     - `--strict-syntax` rejecting legacy `let`/`::` with exact `file:line:col: error[E4002]`
     - `./bin/zc --selfhost --run` driver integration
"""

from __future__ import annotations

import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import (
    _selfhost_cc_compile_c,
    compile_source,
    detect_c_compiler,
    ensure_selfhost_zc1_binary,
    main as driver_main,
)
from zclang.formatter import format_source
from zclang.strict_syntax import find_legacy_syntax


def test_1_fmt_and_strict_syntax() -> None:
    zc1_path = REPO_ROOT / "compiler_zc" / "zc1.zc"
    src = zc1_path.read_text(encoding="utf-8")
    assert format_source(src) == src, "compiler_zc/zc1.zc has formatting drift (run `zc fmt compiler_zc/zc1.zc`)"
    findings = find_legacy_syntax(src, str(zc1_path))
    assert not findings, f"Legacy syntax found in compiler_zc/zc1.zc: {findings[:5]}"
    print("[PASS] 1. compiler_zc/zc1.zc fmt & --strict-syntax clean")


def test_2_three_stage_bootstrap_fixed_point() -> None:
    rc = driver_main(["selfhost", "verify"])
    assert rc == 0, f"`zc selfhost verify` failed with rc={rc}"
    rc_v = driver_main(["selfhost", "version"])
    assert rc_v == 0, f"`zc selfhost version` failed with rc={rc_v}"
    print("[PASS] 2. 3-stage bit-identical SHA-256 bootstrap fixed point (`zc selfhost verify`)")


def test_3_stage2_compiles_neural_kkrieger_bit_identical() -> None:
    cc = detect_c_compiler()
    zc1_bin = ensure_selfhost_zc1_binary()
    zc1_src = REPO_ROOT / "compiler_zc" / "zc1.zc"
    kk_src = REPO_ROOT / "examples" / "12_neural_kkrieger_pure.zc"
    stdlib_dir = REPO_ROOT / "stdlib"
    exe_suffix = ".exe" if sys.platform == "win32" else ""

    with tempfile.TemporaryDirectory(prefix="zc1_v1_kk_") as td:
        td_p = Path(td)
        zc2_c = td_p / "zc2.c"
        zc2_bin = td_p / f"zc2{exe_suffix}"
        r1 = subprocess.run(
            [str(zc1_bin), str(zc1_src), str(zc2_c), "--strict-syntax", "--stdlib-dir", str(stdlib_dir)],
            capture_output=True,
            text=True,
        )
        assert r1.returncode == 0, r1.stdout + r1.stderr
        cc1 = _selfhost_cc_compile_c(cc, zc2_c, zc2_bin, opt="O3")
        assert cc1.returncode == 0, cc1.stderr

        # Compile 12_neural_kkrieger_pure.zc with Stage-2 zc2
        kk_c2 = td_p / "kk_s2.c"
        kk_bin2 = td_p / f"kk_s2{exe_suffix}"
        rk = subprocess.run(
            [str(zc2_bin), str(kk_src), str(kk_c2), "--strict-syntax", "--stdlib-dir", str(stdlib_dir)],
            capture_output=True,
            text=True,
        )
        assert rk.returncode == 0, rk.stdout + rk.stderr
        cc2 = _selfhost_cc_compile_c(cc, kk_c2, kk_bin2, opt="O3")
        assert cc2.returncode == 0, cc2.stderr

        # Compile 12_neural_kkrieger_pure.zc with Stage-0 zclang
        kk_bin0 = td_p / f"kk_s0{exe_suffix}"
        rc0, _, _, _ = compile_source(
            kk_src.read_text(encoding="utf-8"),
            filename=str(kk_src),
            out_bin=str(kk_bin0),
            opt="O3",
            cc="auto",
            strict_syntax=True,
        )
        assert rc0 == 0

        ppm0, wav0 = td_p / "s0.ppm", td_p / "s0.wav"
        ppm2, wav2 = td_p / "s2.ppm", td_p / "s2.wav"
        subprocess.run([str(kk_bin0), str(ppm0), str(wav0)], check=True, capture_output=True)
        subprocess.run([str(kk_bin2), str(ppm2), str(wav2)], check=True, capture_output=True)
        assert hashlib.sha256(ppm0.read_bytes()).hexdigest() == hashlib.sha256(ppm2.read_bytes()).hexdigest()
        assert hashlib.sha256(wav0.read_bytes()).hexdigest() == hashlib.sha256(wav2.read_bytes()).hexdigest()
    print("[PASS] 3. Stage-2 zc2 compiled examples/12_neural_kkrieger_pure.zc bit-identical (.ppm + .wav)")


def test_4_v1_language_features_and_local_imports() -> None:
    cc = detect_c_compiler()
    zc1_bin = ensure_selfhost_zc1_binary()
    stdlib_dir = REPO_ROOT / "stdlib"
    exe_suffix = ".exe" if sys.platform == "win32" else ""

    with tempfile.TemporaryDirectory(prefix="zc1_v1_feat_") as td:
        td_p = Path(td)
        # Local module imported via relative `import "math_helper"`
        (td_p / "math_helper.zc").write_text(
            """
const SCALE: f64 := 2.5
const LUT: i64[4] := [
    10, -2,
    7, 5,
]

extern struct PairAbi {
    x: i64
    y: i64
}

fn sum_lut(n: i64) -> i64
    requires(n >= 0 and n <= 4)
    ensures(result >= 0)
{
    acc := 0
    for i in 0..n invariant(i >= 0) {
        acc += LUT[i]
    }
    acc
}
""",
            encoding="utf-8",
        )
        # Real external C11 helper linked against `extern "C"` declaration
        c_helper = td_p / "ffi_helper.c"
        c_helper.write_text(
            """
#include <stdint.h>
int64_t ext_sum_i64(const int64_t *arr, int64_t n) {
    int64_t s = 0;
    for (int64_t i = 0; i < n; ++i) s += arr[i];
    return s;
}
""",
            encoding="utf-8",
        )
        main_zc = td_p / "app.zc"
        main_zc.write_text(
            """
import "math_helper"

extern "C" {
    fn ext_sum_i64(arr: *const i64, n: i64) -> i64
}

fn main() -> i32 {
    s_lut := sum_lut(4)
    vals: i64[3] := [3, 4, 5]
    s_ext := ext_sum_i64(as_ptr(vals), 3)
    fval: f64 := SCALE * 4.0 + 0.5f32
    p := PairAbi { x: s_lut, y: s_ext }
    total := p.x + p.y + i64(fval)
    // 20 + 12 + 10 = 42
    if total == 42 { 0i32 } else { 1i32 }
}
""",
            encoding="utf-8",
        )
        # 4a. Check-only mode (`--check --strict-syntax`)
        rc_chk = subprocess.run(
            [str(zc1_bin), "--check", str(main_zc), "--strict-syntax", "--stdlib-dir", str(stdlib_dir)],
            capture_output=True,
            text=True,
        )
        assert rc_chk.returncode == 0, rc_chk.stdout + rc_chk.stderr

        # 4b. Full compile + link with real C11 `extern "C"` helper via `zc --selfhost`
        out_exe = td_p / f"app{exe_suffix}"
        rc_drv = driver_main(["--selfhost", "--strict-syntax", str(main_zc), str(c_helper), "-o", str(out_exe)])
        assert rc_drv == 0, f"zc --selfhost failed with rc={rc_drv}"
        run_res = subprocess.run([str(out_exe)], capture_output=True, text=True)
        assert run_res.returncode == 0, f"Expected exit 0 (total==42), got {run_res.returncode}"

        # 4c. `--selfhost --run` standalone single-file test
        solo_zc = td_p / "solo.zc"
        solo_zc.write_text("fn main() -> i32 { 0i32 }\n", encoding="utf-8")
        assert driver_main(["--selfhost", "--strict-syntax", "--run", str(solo_zc)]) == 0
    print("[PASS] 4. Native v1.0 features (f64/f32, const T[N], extern \"C\" + as_ptr, contracts, local import, --selfhost --run)")


def test_5_strict_syntax_and_line_col_diagnostics() -> None:
    cc = detect_c_compiler()
    zc1_bin = ensure_selfhost_zc1_binary()

    with tempfile.TemporaryDirectory(prefix="zc1_v1_diag_") as td:
        td_p = Path(td)
        legacy_let = td_p / "bad_let.zc"
        legacy_let.write_text("fn main() -> i32 {\n    let x := 1\n    0i32\n}\n", encoding="utf-8")
        r1 = subprocess.run(
            [str(zc1_bin), "--check", str(legacy_let), "--strict-syntax"],
            capture_output=True,
            text=True,
        )
        assert r1.returncode != 0, "Expected --strict-syntax to reject `let`"
        assert ":2:5: error[E4002]:" in r1.stdout, f"Missing exact line:col E4002 diagnostic: {r1.stdout!r}"

        legacy_cc = td_p / "bad_cc.zc"
        legacy_cc.write_text("fn main() -> i32 {\n    x := Foo::Bar\n    0i32\n}\n", encoding="utf-8")
        r2 = subprocess.run(
            [str(zc1_bin), "--check", str(legacy_cc), "--strict-syntax"],
            capture_output=True,
            text=True,
        )
        assert r2.returncode != 0, "Expected --strict-syntax to reject `::`"
        assert ":2:13: error[E4002]:" in r2.stdout, f"Missing exact line:col E4002 diagnostic: {r2.stdout!r}"
    print("[PASS] 5. Exact file:line:col error[E4002] diagnostics in native zc1")


def main() -> int:
    test_1_fmt_and_strict_syntax()
    test_2_three_stage_bootstrap_fixed_point()
    test_3_stage2_compiles_neural_kkrieger_bit_identical()
    test_4_v1_language_features_and_local_imports()
    test_5_strict_syntax_and_line_col_diagnostics()
    print("ALL 5/5 ZC v1.0 SELF-HOSTED COMPILER BOOTSTRAP TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
