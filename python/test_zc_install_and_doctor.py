#!/usr/bin/env python3
"""Verification suite for Seuil #1: `zc --version`, `zc doctor`, smart `--cc auto`,
`strict_syntax` wiring, `scripts/package_zc.py`, and `scripts/install.sh` / `install.ps1`."""

from __future__ import annotations

import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.buildsys import init_project, load_manifest
from zclang.doctor import collect_doctor_report, run_doctor
from zclang.driver import (
    ZC_VERSION,
    ZC_VERSION_BANNER,
    build_cc_compile_flags,
    compile_source,
    resolve_cc_kind_and_prefix,
)
from zclang.errors import ZcError


def _run(cmd, *, cwd: Path, env: dict | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(c) for c in cmd],
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )


def _clean_external_env() -> dict:
    env = dict(os.environ)
    env.pop("ZC_HOME", None)
    env.pop("PYTHONPATH", None)
    return env


def test_version_and_doctor_cli() -> None:
    print("[1/7] Testing `bin/zc --version`, `-V`, `zc doctor`, and `zc doctor --json`...")
    zc_bin = REPO_ROOT / "bin" / "zc"
    assert zc_bin.is_file(), f"missing {zc_bin}"

    for flag in ("--version", "-V"):
        p = _run([sys.executable, "-B", str(zc_bin), flag], cwd=REPO_ROOT)
        assert p.returncode == 0, f"{flag} failed: rc={p.returncode}, stderr={p.stderr}"
        assert p.stdout.strip() == ZC_VERSION_BANNER, (
            f"unexpected {flag} output: {p.stdout!r} != {ZC_VERSION_BANNER!r}"
        )

    p_doc = _run([sys.executable, "-B", str(zc_bin), "doctor"], cwd=REPO_ROOT)
    assert p_doc.returncode == 0, f"zc doctor failed: rc={p_doc.returncode}\n{p_doc.stdout}\n{p_doc.stderr}"
    for expected in (
        f"ZC {ZC_VERSION}",
        "C11 Backends:",
        "--cc auto (native):",
        "--cc auto (--target):",
        "io_uring:",
        "memfd_create:",
        "/dev/udmabuf:",
        "AF_XDP:",
        "stdlib/std/:",
        "csrc/zclang_std_shim.c:",
        "editors/vscode-zc/:",
        "Status: READY",
    ):
        assert expected in p_doc.stdout, f"missing `{expected}` in `zc doctor` output:\n{p_doc.stdout}"

    p_json = _run([sys.executable, "-B", str(zc_bin), "doctor", "--json"], cwd=REPO_ROOT)
    assert p_json.returncode == 0, f"zc doctor --json failed: rc={p_json.returncode}\n{p_json.stderr}"
    data = json.loads(p_json.stdout)
    assert data["ok"] is True, f"expected ok=True, got {data}"
    assert data["zc_version"] == f"ZC {ZC_VERSION}"
    assert isinstance(data["page_size"], int) and data["page_size"] >= 4096
    assert data["toolchain"]["stdlib_present"] is True
    assert data["toolchain"]["stdlib_module_count"] >= 13
    assert data["toolchain"]["runtime_shim_present"] is True
    assert data["toolchain"]["vscode_ext_present"] is True
    for cc_name in ("zig", "clang", "gcc", "cc", "ccomp"):
        assert cc_name in data["compilers"]
    assert data["default_cc_auto"]["native"]["argv"], "expected a detected native C11 compiler"

    # Negative check: simulated host without any C11 compiler must exit 1 with install instructions
    buf = io.StringIO()
    rc_missing = run_doctor([], stream=buf, zc_home=REPO_ROOT, which_fn=lambda _name: None)
    assert rc_missing == 1, f"expected exit 1 when no C compiler exists, got {rc_missing}"
    out_missing = buf.getvalue()
    assert "Status: NOT READY" in out_missing and "Install / Fix Instructions:" in out_missing, out_missing

    rep_missing = collect_doctor_report(zc_home=REPO_ROOT, which_fn=lambda _name: None)
    assert rep_missing["ok"] is False
    assert "c11_compiler" in rep_missing["missing"]
    assert len(rep_missing["install_hints"]) >= 1


def test_smart_cc_auto_resolution() -> None:
    print("[2/7] Testing smart `--cc auto` (native vs `--target` zig/clang auto-selection)...")

    # Case A: zig + gcc + clang all available
    fake_all = {
        "gcc": "/usr/bin/gcc",
        "clang": "/usr/bin/clang",
        "cc": "/usr/bin/cc",
        "zig": "/usr/local/bin/zig",
    }
    with mock.patch("zclang.driver.shutil.which", side_effect=lambda k: fake_all.get(k)):
        kind_nat, pref_nat, be_nat = resolve_cc_kind_and_prefix("auto", target=None, resolve_in_path=True)
        # clang first, except under Windows and for sanitizer builds, which stay on gcc.
        native = "gcc" if sys.platform == "win32" else "clang"
        assert (kind_nat, pref_nat, be_nat) == (native, [f"/usr/bin/{native}"], "c11")
        assert resolve_cc_kind_and_prefix("auto", resolve_in_path=True, sanitize="ubsan")[0] == "gcc"

        kind_x, pref_x, be_x = resolve_cc_kind_and_prefix(
            "auto", target="aarch64-linux-musl", resolve_in_path=True
        )
        assert (kind_x, pref_x, be_x) == ("zig", ["/usr/local/bin/zig", "cc"], "c11")

        ck, cp, cb, flags = build_cc_compile_flags(
            cc="auto", target="aarch64-linux-musl", resolve_in_path=True
        )
        assert ck == "zig" and cp == ["/usr/local/bin/zig", "cc"] and cb == "c11"
        assert "-target" in flags and "aarch64-linux-musl" in flags

    # Case B: zig absent, clang + gcc available -> `--target` auto-picks clang
    fake_no_zig = {
        "gcc": "/usr/bin/gcc",
        "clang": "/usr/bin/clang",
        "cc": "/usr/bin/cc",
    }
    with mock.patch("zclang.driver.shutil.which", side_effect=lambda k: fake_no_zig.get(k)):
        kind_x2, pref_x2, be_x2 = resolve_cc_kind_and_prefix(
            "auto", target="x86_64-windows-gnu", resolve_in_path=True
        )
        assert (kind_x2, pref_x2, be_x2) == ("clang", ["/usr/bin/clang"], "c11")

        ck2, cp2, _, flags2 = build_cc_compile_flags(
            cc="auto", target="x86_64-windows-gnu", resolve_in_path=True
        )
        assert ck2 == "clang" and cp2 == ["/usr/bin/clang"]
        assert "--target=x86_64-windows-gnu" in flags2

    # Case C: only gcc available -> `--target` with `--cc auto` raises clean E6002
    fake_gcc_only = {"gcc": "/usr/bin/gcc"}
    with mock.patch("zclang.driver.shutil.which", side_effect=lambda k: fake_gcc_only.get(k)):
        try:
            resolve_cc_kind_and_prefix("auto", target="aarch64-macos", resolve_in_path=True)
            raise AssertionError("expected E6002 when neither zig nor clang is on PATH for --target")
        except ZcError as err:
            assert err.primary.code == "E6002"

        # Dry-run (`resolve_in_path=False`) still works cleanly for `--print-cc-cmd`
        kind_dry, pref_dry, _ = resolve_cc_kind_and_prefix(
            "auto", target="aarch64-macos", resolve_in_path=False
        )
        assert kind_dry == "zig" and pref_dry == ["zig", "cc"]


def test_strict_syntax_wiring() -> None:
    print("[3/7] Testing `strict_syntax` manifest defaults, `zc init`, and CLI wiring...")
    with tempfile.TemporaryDirectory(prefix="zc_strict_test_") as td:
        tmp = Path(td)

        # 1. `zc init` generates `strict_syntax = true` under `[build]`
        p_new = tmp / "fresh_proj"
        mpath = init_project(p_new, stream=io.StringIO())
        toml_txt = mpath.read_text(encoding="utf-8")
        assert "strict_syntax = true" in toml_txt, f"expected strict_syntax = true in zc.toml:\n{toml_txt}"
        manifest = load_manifest(mpath)
        assert manifest.strict_syntax is True

        # 2. Existing manifest without `strict_syntax` key defaults to `False`
        legacy_toml = tmp / "legacy.toml"
        legacy_toml.write_text(
            '[package]\nname = "legacy"\nversion = "0.1.0"\n\n[build]\nopt = "O3"\n',
            encoding="utf-8",
        )
        legacy_m = load_manifest(legacy_toml)
        assert legacy_m.strict_syntax is False

        # 3. Real `zclang.strict_syntax` integration via `compile_source(..., strict_syntax=True)` & CLI
        rc_ok, _, _, _ = compile_source(
            "fn main() -> i32 {\n    x := 42i32\n    if x == 42i32 { 0i32 } else { 1i32 }\n}\n",
            filename="ok.zc",
            check_only=True,
            strict_syntax=True,
        )
        assert rc_ok == 0

        try:
            compile_source(
                "fn main() -> i32 { let x: i32 = 0i32; x }\n",
                filename="bad.zc",
                check_only=True,
                strict_syntax=True,
            )
            raise AssertionError("expected E4002 from strict_syntax=True")
        except ZcError as err:
            assert any(d.code == "E4002" for d in err.diagnostics), err.diagnostics

        # 4. CLI `bin/zc --strict-syntax --check-only` prints E4002 and exits non-zero
        bad_zc = tmp / "legacy_bad.zc"
        bad_zc.write_text("fn main() -> i32 {\n    let x: i32 = 0i32;\n    x\n}\n", encoding="utf-8")
        p_strict = _run(
            [sys.executable, "-B", str(REPO_ROOT / "bin" / "zc"), str(bad_zc), "--check-only", "--strict-syntax"],
            cwd=REPO_ROOT,
        )
        assert p_strict.returncode != 0 and "E4002" in p_strict.stderr, (
            f"expected non-zero E4002 from --strict-syntax, rc={p_strict.returncode}\n{p_strict.stderr}"
        )

        # 5. `zc build` on a `zc init` project (which has `strict_syntax = true`) rejects legacy `let`
        (p_new / "src" / "main.zc").write_text(
            "fn main() -> i32 {\n    let x: i32 = 0i32;\n    x\n}\n",
            encoding="utf-8",
        )
        p_b_bad = _run(
            [sys.executable, "-B", str(REPO_ROOT / "bin" / "zc"), "build"],
            cwd=p_new,
        )
        assert p_b_bad.returncode != 0 and "E4002" in p_b_bad.stderr, (
            f"expected zc build to reject legacy syntax when strict_syntax=true, rc={p_b_bad.returncode}\n{p_b_bad.stderr}"
        )


def test_package_zc_standalone_install_and_external_cwd() -> None:
    print("[4/7] Testing `scripts/package_zc.py` zipapp + standalone prefix from OUTSIDE repo...")
    pkg_script = REPO_ROOT / "scripts" / "package_zc.py"
    assert pkg_script.is_file()

    ext_env = _clean_external_env()

    with tempfile.TemporaryDirectory(prefix="zc_pkg_test_") as td_pkg, tempfile.TemporaryDirectory(
        prefix="zc_ext_work_"
    ) as td_work:
        pkg_prefix = Path(td_pkg) / "prefix"
        bin_dir = Path(td_pkg) / "bin_link"
        out_pyz = Path(td_pkg) / "standalone_zc.pyz"
        work_dir = Path(td_work)

        # Build both standalone zipapp and full prefix install
        p_pkg = _run(
            [
                sys.executable,
                "-B",
                str(pkg_script),
                "--out",
                str(out_pyz),
                "--prefix",
                str(pkg_prefix),
                "--bin-dir",
                str(bin_dir),
            ],
            cwd=REPO_ROOT,
        )
        assert p_pkg.returncode == 0, f"package_zc.py failed:\n{p_pkg.stdout}\n{p_pkg.stderr}"
        assert out_pyz.is_file(), "expected standalone_zc.pyz"
        assert (pkg_prefix / "lib" / "zc.pyz").is_file()
        assert (pkg_prefix / "zclang" / "driver.py").is_file()
        assert (pkg_prefix / "stdlib" / "std" / "vmem.zc").is_file()
        assert (pkg_prefix / "csrc" / "zclang_std_shim.c").is_file()
        assert (pkg_prefix / "csrc" / "zclang_rt.h").is_file()
        assert (pkg_prefix / "bin" / "zc").is_file()
        assert (pkg_prefix / "bin" / "zc.cmd").is_file()
        assert (bin_dir / "zc").is_symlink()

        # Run standalone zipapp directly from outside repo
        p_pyz_ver = _run([sys.executable, "-B", str(out_pyz), "--version"], cwd=work_dir, env=ext_env)
        assert p_pyz_ver.returncode == 0 and p_pyz_ver.stdout.strip() == ZC_VERSION_BANNER, (
            f"zipapp --version failed: {p_pyz_ver.stdout!r} / {p_pyz_ver.stderr!r}"
        )

        # Run installed `<prefix>/bin/zc` and symlinked `<bin_dir>/zc` from outside repo!
        for zc_exe in (pkg_prefix / "bin" / "zc", bin_dir / "zc"):
            p_v = _run([str(zc_exe), "--version"], cwd=work_dir, env=ext_env)
            assert p_v.returncode == 0 and p_v.stdout.strip() == ZC_VERSION_BANNER, (
                f"{zc_exe} --version failed: {p_v.stdout!r} {p_v.stderr!r}"
            )

            p_d = _run([str(zc_exe), "doctor", "--json"], cwd=work_dir, env=ext_env)
            assert p_d.returncode == 0, f"{zc_exe} doctor failed:\n{p_d.stdout}\n{p_d.stderr}"
            doc = json.loads(p_d.stdout)
            assert doc["ok"] is True
            assert Path(doc["zc_home"]).resolve() == pkg_prefix.resolve(), (
                f"expected ZC_HOME={pkg_prefix}, got {doc['zc_home']}"
            )
            assert doc["toolchain"]["stdlib_module_count"] >= 13

        # Full project lifecycle from completely external working directory!
        zc_exe = bin_dir / "zc"
        proj_dir = work_dir / "hello_ext"

        p_init = _run([str(zc_exe), "init", str(proj_dir)], cwd=work_dir, env=ext_env)
        assert p_init.returncode == 0, f"external zc init failed:\n{p_init.stdout}\n{p_init.stderr}"
        assert "strict_syntax = true" in (proj_dir / "zc.toml").read_text(encoding="utf-8")

        p_build = _run([str(zc_exe), "build"], cwd=proj_dir, env=ext_env)
        assert p_build.returncode == 0, f"external zc build failed:\n{p_build.stdout}\n{p_build.stderr}"

        p_run = _run([str(zc_exe), "run"], cwd=proj_dir, env=ext_env)
        assert p_run.returncode == 0, f"external zc run failed:\n{p_run.stdout}\n{p_run.stderr}"

        p_test = _run([str(zc_exe), "test"], cwd=proj_dir, env=ext_env)
        assert p_test.returncode == 0 and "PASS" in p_test.stdout, (
            f"external zc test failed:\n{p_test.stdout}\n{p_test.stderr}"
        )

        # Also compile & run a program importing `std/vmem` (exercises packaged stdlib + csrc/zclang_std_shim.c!)
        vmem_file = work_dir / "vmem_smoke.zc"
        vmem_file.write_text(
            'import "std/vmem"\n\n'
            "fn check_vmem() -> u64 ! i32 {\n"
            "    v := vvec_open(1_048_576u64, 65_536u64)?\n"
            "    _ := vvec_push_u64(v, 42u64)?\n"
            "    val := vvec_get_u64(v, 0u64)?\n"
            "    vvec_close(v)\n"
            "    Ok(val)\n"
            "}\n\n"
            "fn main() -> i32 {\n"
            "    switch check_vmem() {\n"
            "        Ok(val) => if val == 42u64 { 0i32 } else { 1i32 }\n"
            "        Err(_) => 2i32\n"
            "    }\n"
            "}\n",
            encoding="utf-8",
        )
        p_vmem = _run([str(zc_exe), "run", str(vmem_file)], cwd=work_dir, env=ext_env)
        assert p_vmem.returncode == 0, (
            f"external std/vmem run failed: rc={p_vmem.returncode}\n{p_vmem.stdout}\n{p_vmem.stderr}"
        )


def test_install_sh_syntax_and_execution() -> None:
    print("[5/7] Testing `scripts/install.sh` syntax (`bash -n`) and isolated execution...")
    install_sh = REPO_ROOT / "scripts" / "install.sh"
    assert install_sh.is_file(), f"missing {install_sh}"
    if os.name != "nt":
        assert os.access(install_sh, os.X_OK), f"{install_sh} must be executable (+x)"

    if shutil.which("bash"):
        p_syntax = _run(["bash", "-n", str(install_sh)], cwd=REPO_ROOT)
        assert p_syntax.returncode == 0, f"bash -n install.sh failed:\n{p_syntax.stderr}"

        with tempfile.TemporaryDirectory(prefix="zc_install_sh_test_") as td:
            tmp = Path(td)
            pref = tmp / "share_zc"
            bdir = tmp / "bin"
            vsc_dir = tmp / "vscode_exts"
            env = _clean_external_env()
            env["VSCODE_EXT_DIR"] = str(vsc_dir)
            p_inst = _run(
                [
                    "bash",
                    str(install_sh),
                    "--prefix",
                    str(pref),
                    "--bin-dir",
                    str(bdir),
                    "--vscode",
                ],
                cwd=tmp,
                env=env,
            )
            assert p_inst.returncode == 0, f"install.sh failed:\n{p_inst.stdout}\n{p_inst.stderr}"
            assert "Status: READY" in p_inst.stdout, p_inst.stdout
            assert (bdir / "zc").is_symlink()
            assert (vsc_dir / "zc-lang").is_symlink()


def test_install_ps1_structure() -> None:
    print("[6/7] Verifying `scripts/install.ps1` structure and Windows PowerShell guardrails...")
    install_ps1 = REPO_ROOT / "scripts" / "install.ps1"
    assert install_ps1.is_file(), f"missing {install_ps1}"
    text = install_ps1.read_text(encoding="utf-8")
    for tok in ("param(", "LOCALAPPDATA", "package_zc.py", "zc.cmd", "doctor", "LASTEXITCODE"):
        assert tok in text, f"missing `{tok}` in scripts/install.ps1"
    assert "&&" not in text, "scripts/install.ps1 must not use `&&` chaining"


def test_readme_canonical_snippet() -> None:
    print("[7/7] Verifying README.md structure and compiling its embedded 15-line ZC example...")
    readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
    for required in (
        "ZC is a heapless, zero-GC, zero-borrow-checker-annotation systems language",
        "scripts/install.sh",
        "scripts/install.ps1",
        "zc doctor",
        "zc init",
        "zc build",
        "zc run",
        "zc test",
        "zc fmt",
        "zc lsp",
        "--backend compcert",
        "not formally verified",
    ):
        assert required in readme, f"README.md missing expected section/text: `{required}`"

    # Extract first ```zc fenced block and verify it parses & typechecks with 0 warnings!
    start_marker = "```zc\n"
    start_idx = readme.index(start_marker) + len(start_marker)
    end_idx = readme.index("\n```", start_idx)
    snippet = readme[start_idx:end_idx]
    lines = snippet.splitlines()
    assert len(lines) <= 20, f"README example should be concise (~15 lines), got {len(lines)}"
    rc, _, _, warns = compile_source(snippet, filename="readme_example.zc", emit_lib=True, check_only=True)
    assert rc == 0 and not warns, f"README ZC snippet failed check_only: rc={rc}, warns={warns}"


def main() -> int:
    test_version_and_doctor_cli()
    test_smart_cc_auto_resolution()
    test_strict_syntax_wiring()
    test_package_zc_standalone_install_and_external_cwd()
    test_install_sh_syntax_and_execution()
    test_install_ps1_structure()
    test_readme_canonical_snippet()
    print("\nALL SEUIL #1 INSTALL & DOCTOR TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
