#!/usr/bin/env python3
"""Tests for native Windows MSVC `.lib` COFF emission (`zc --emit-lib`)
and `--cc zig --target *-windows-msvc` / `clang` MSVC SDK auto-discovery."""

from __future__ import annotations

import contextlib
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

from zclang.buildsys import build_project, load_manifest
from zclang.driver import (
    build_cc_command,
    build_cc_compile_flags,
    build_msvc_archive_command,
    compile_source,
    detect_c_compiler,
    detect_msvc_archiver,
    discover_msvc_sdk_dirs,
    is_cl_compiler,
    is_msvc_coff_lib_mode,
    is_msvc_target,
    main as driver_main,
    normalize_zig_target,
    plan_emit_lib_commands,
    resolve_cc_kind_and_prefix,
)
from zclang.errors import EXIT_C11_BACKEND, ZcError, format_diagnostics_ai


SAMPLE_LIB_ZC = """\
extern "C" {
    fn helper_mul2(x: i32) -> i32;
}

pub extern "C" fn zc_mix_add(a: i32, b: i32) -> i32 {
    scaled := helper_mul2(a)
    scaled + b
}
"""

SIMPLE_LIB_ZC = """\
pub extern "C" fn zc_square(x: i32) -> i32 {
    x * x
}
"""

HELPER_C = """\
#include <stdint.h>

int32_t helper_mul2(int32_t x) {
    return x * 2;
}
"""

CONSUMER_C = """\
#include <stdio.h>
#include <stdint.h>
#include "libfoo.h"

int main(void) {
    int32_t r = zc_mix_add(15, 12);
    if (r != 42) {
        fprintf(stderr, "expected 42, got %d\\n", (int)r);
        return 1;
    }
    return 0;
}
"""


def _make_fake_sdk_tree(root: Path) -> dict:
    """Create a realistic fake MSVC + Windows Kits directory layout under `root`."""
    vc_tools = root / "VS2022" / "VC" / "Tools" / "MSVC" / "14.38.33130"
    vc_inc = vc_tools / "include"
    vc_lib_x64 = vc_tools / "lib" / "x64"
    vc_lib_arm64 = vc_tools / "lib" / "arm64"
    vc_bin_x64 = vc_tools / "bin" / "Hostx64" / "x64"
    for d in (vc_inc, vc_lib_x64, vc_lib_arm64, vc_bin_x64):
        d.mkdir(parents=True, exist_ok=True)
    lib_exe = vc_bin_x64 / "lib.exe"
    lib_exe.write_bytes(b"FAKE_LIB_EXE")

    kits_root = root / "Windows Kits" / "10"
    # Create multiple versions to test exact integer version sorting (22621 > 19041 > 9999)
    for ver in ("10.0.9999.0", "10.0.19041.0", "10.0.22621.0"):
        for sub in ("ucrt", "um", "shared"):
            (kits_root / "Include" / ver / sub).mkdir(parents=True, exist_ok=True)
        for sub in ("ucrt", "um"):
            for arch in ("x64", "arm64"):
                (kits_root / "Lib" / ver / sub / arch).mkdir(parents=True, exist_ok=True)

    return {
        "vs_root": root / "VS2022",
        "vc_tools": vc_tools,
        "vc_inc": vc_inc,
        "vc_lib_x64": vc_lib_x64,
        "vc_lib_arm64": vc_lib_arm64,
        "lib_exe": lib_exe,
        "kits_root": kits_root,
        "ucrt_inc": kits_root / "Include" / "10.0.22621.0" / "ucrt",
        "um_inc": kits_root / "Include" / "10.0.22621.0" / "um",
        "shared_inc": kits_root / "Include" / "10.0.22621.0" / "shared",
    }


def test_native_posix_emit_lib_a_e2e() -> None:
    print("[1/7] Testing native POSIX `--emit-lib -o libfoo.a` compile + link + execute E2E...")
    with tempfile.TemporaryDirectory(prefix="zc_emit_lib_a_") as td:
        tmp = Path(td)
        zc_file = tmp / "foo.zc"
        helper_c = tmp / "helper.c"
        lib_a = tmp / "libfoo.a"
        consumer_c = tmp / "consumer.c"
        consumer_bin = tmp / "consumer"

        zc_file.write_text(SAMPLE_LIB_ZC, encoding="utf-8")
        helper_c.write_text(HELPER_C, encoding="utf-8")
        consumer_c.write_text(CONSUMER_C, encoding="utf-8")

        # Compile static archive `libfoo.a` + auto-emitted `libfoo.h` with strict syntax!
        rc, _, _, _ = compile_source(
            SAMPLE_LIB_ZC,
            filename=str(zc_file),
            out_bin=str(lib_a),
            emit_lib=True,
            strict_syntax=True,
            extra_c_files=[str(helper_c)],
            opt="O3",
        )
        assert rc == 0
        assert lib_a.is_file() and lib_a.stat().st_size > 0, "expected non-empty libfoo.a"
        hdr = tmp / "libfoo.h"
        assert hdr.is_file(), "expected auto-emitted libfoo.h"
        hdr_text = hdr.read_text(encoding="utf-8")
        assert "zc_mix_add" in hdr_text, f"missing zc_mix_add in header:\n{hdr_text}"

        # Link pure C11 consumer against libfoo.a with strict -std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG
        cc = detect_c_compiler("auto")
        if is_cl_compiler(cc):
            # On pure MSVC hosts without gcc/clang, skip POSIX gcc consumer compile
            return
        link_cmd = [
            cc,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-UNDEBUG",
            f"-I{tmp}",
            str(consumer_c),
            str(lib_a),
            "-o",
            str(consumer_bin),
        ]
        p_link = subprocess.run(link_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        assert p_link.returncode == 0, f"consumer link failed:\n{p_link.stderr}"

        p_run = subprocess.run([str(consumer_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        assert p_run.returncode == 0, f"consumer run failed: rc={p_run.returncode}\n{p_run.stderr}"

        # Verify `--print-cc-cmd` prints both compile and archive steps for `.a`
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc_dry, _, _, _ = compile_source(
                SAMPLE_LIB_ZC,
                filename=str(zc_file),
                out_bin=str(lib_a),
                emit_lib=True,
                print_cc_cmd=True,
                extra_c_files=[str(helper_c)],
            )
        assert rc_dry == 0
        out_lines = [ln.strip() for ln in buf.getvalue().splitlines() if ln.strip()]
        assert any(ln.startswith("compile:") and "-c" in ln for ln in out_lines), out_lines
        assert any(ln.startswith("archive:") and "rcs" in ln and "libfoo.a" in ln for ln in out_lines), out_lines


def test_msvc_predicates_and_triple_normalization() -> None:
    print("[2/7] Testing MSVC target/compiler detection & Zig triple normalization...")
    assert is_msvc_target("x86_64-windows-msvc") is True
    assert is_msvc_target("x86_64-pc-windows-msvc") is True
    assert is_msvc_target("aarch64-windows-msvc") is True
    assert is_msvc_target("x86_64-windows-gnu") is False
    assert is_msvc_target("x86_64-linux-musl") is False
    assert is_msvc_target(None) is False

    assert is_cl_compiler("cl") is True
    assert is_cl_compiler("cl.exe") is True
    assert is_cl_compiler("C:/MSVC/bin/cl.exe") is True
    assert is_cl_compiler("clang-cl") is True
    assert is_cl_compiler("clang-cl.exe") is True
    assert is_cl_compiler("clang") is False
    assert is_cl_compiler("gcc") is False
    assert is_cl_compiler("zig") is False

    assert is_msvc_coff_lib_mode("foo.lib") is True
    assert is_msvc_coff_lib_mode("FOO.LIB") is True
    assert is_msvc_coff_lib_mode("libfoo.a") is False
    assert is_msvc_coff_lib_mode("libfoo.so") is False
    assert is_msvc_coff_lib_mode("foo.o") is False
    assert is_msvc_coff_lib_mode("foo.obj") is False
    assert is_msvc_coff_lib_mode(None, target="x86_64-windows-msvc") is True
    assert is_msvc_coff_lib_mode(None, cc_kind="cl") is True
    assert is_msvc_coff_lib_mode(None, cc_kind="clang-cl") is True
    assert is_msvc_coff_lib_mode(None, target="x86_64-windows-gnu", cc_kind="zig") is False

    assert normalize_zig_target("x86_64-windows-msvc") == "x86_64-windows-msvc"
    assert normalize_zig_target("x86_64-pc-windows-msvc") == "x86_64-windows-msvc"
    assert normalize_zig_target("aarch64-pc-windows-msvc") == "aarch64-windows-msvc"
    assert normalize_zig_target("x86_64-pc-windows-gnu") == "x86_64-windows-gnu"
    assert normalize_zig_target("aarch64-linux-musl") == "aarch64-linux-musl"


def test_msvc_compiler_flags_and_commands() -> None:
    print("[3/7] Testing MSVC `.obj` compile commands across `cl.exe`, `clang-cl`, `clang`, and `zig cc`...")
    csrc = REPO_ROOT / "csrc"

    with tempfile.TemporaryDirectory(prefix="zc_msvc_sdk_") as td:
        sdk = _make_fake_sdk_tree(Path(td))
        sdk_info = {
            "include_dirs": [str(sdk["vc_inc"]), str(sdk["ucrt_inc"]), str(sdk["um_inc"])],
            "lib_dirs": [str(sdk["vc_lib_x64"])],
            "vc_tools_dir": str(sdk["vc_tools"]),
            "windows_sdk_dir": str(sdk["kits_root"]),
            "windows_sdk_version": "10.0.22621.0",
            "searched": [],
        }

        # 1. `cl.exe`: /nologo /c /std:c11 /O2 /I... /Fo<obj> (NO GCC flags!)
        cmd_cl = build_cc_command(
            ["out.c"],
            "foo.obj",
            cc="cl",
            opt="O3",
            include_dirs=["inc_dir"],
            defines=["FOO=1"],
            compile_only=True,
            csrc_dir=csrc,
            resolve_in_path=False,
            msvc_sdk_dirs={"include_dirs": []},
        )
        assert cmd_cl[0] == "cl.exe", cmd_cl
        for req in ("/nologo", "/std:c11", "/O2", "/UNDEBUG", f"/I{csrc}", "/Iinc_dir", "/DFOO=1", "/c", "out.c", "/Fofoo.obj"):
            assert req in cmd_cl, f"missing `{req}` in cl cmd: {cmd_cl}"
        for forbidden in ("-fPIC", "-std=c11", "-o", "-O3", "-Wall", "-Wextra", "-Werror"):
            assert forbidden not in cmd_cl, f"forbidden GCC flag `{forbidden}` in cl cmd: {cmd_cl}"

        # 2. `clang-cl` with target
        cmd_ccl = build_cc_command(
            ["out.c"],
            "foo.obj",
            cc="clang-cl",
            target="x86_64-windows-msvc",
            opt="O2",
            compile_only=True,
            csrc_dir=csrc,
            resolve_in_path=False,
            msvc_sdk_dirs={"include_dirs": []},
        )
        assert cmd_ccl[0] == "clang-cl", cmd_ccl
        for req in ("--target=x86_64-windows-msvc", "/nologo", "/std:c11", "/O2", "/c", "out.c", "/Fofoo.obj"):
            assert req in cmd_ccl, f"missing `{req}` in clang-cl cmd: {cmd_ccl}"
        for forbidden in ("-fPIC", "-std=c11", "-o"):
            assert forbidden not in cmd_ccl, f"forbidden flag `{forbidden}` in clang-cl cmd: {cmd_ccl}"

        # 3. `clang` targeting `x86_64-windows-msvc` (no `-fPIC`, injects `-isystem` SDK dirs)
        cmd_clang = build_cc_command(
            ["out.c"],
            "foo.obj",
            cc="clang",
            target="x86_64-windows-msvc",
            opt="O3",
            compile_only=True,
            csrc_dir=csrc,
            resolve_in_path=False,
            msvc_sdk_dirs=sdk_info,
        )
        assert cmd_clang[0] == "clang"
        assert "--target=x86_64-windows-msvc" in cmd_clang
        assert "-std=c11" in cmd_clang and "-O3" in cmd_clang
        assert "-c" in cmd_clang and "-o" in cmd_clang and "foo.obj" in cmd_clang
        assert "-fPIC" not in cmd_clang
        assert "-isystem" in cmd_clang and str(sdk["vc_inc"]) in cmd_clang and str(sdk["ucrt_inc"]) in cmd_clang

        # 4. `zig cc` targeting `x86_64-pc-windows-msvc` (normalized to `x86_64-windows-msvc`, `-isystem` injected)
        cmd_zig = build_cc_command(
            ["out.c"],
            "foo.obj",
            cc="zig",
            target="x86_64-pc-windows-msvc",
            opt="O3",
            compile_only=True,
            csrc_dir=csrc,
            resolve_in_path=False,
            msvc_sdk_dirs=sdk_info,
        )
        assert cmd_zig[:4] == ["zig", "cc", "-target", "x86_64-windows-msvc"], cmd_zig
        assert "-std=c11" in cmd_zig and "-O3" in cmd_zig
        assert "-c" in cmd_zig and "-o" in cmd_zig and "foo.obj" in cmd_zig
        assert "-fPIC" not in cmd_zig
        assert "-isystem" in cmd_zig and str(sdk["ucrt_inc"]) in cmd_zig

        # 5. `cl` / `clang-cl` resolution via `resolve_cc_kind_and_prefix` with mocked PATH
        fake_path = {"cl": "C:/MSVC/cl.exe", "clang-cl": "C:/LLVM/clang-cl.exe"}
        with mock.patch("zclang.driver.shutil.which", side_effect=lambda k: fake_path.get(k)):
            assert resolve_cc_kind_and_prefix("cl", resolve_in_path=True) == ("cl", ["C:/MSVC/cl.exe"], "c11")
            assert resolve_cc_kind_and_prefix("clang-cl", resolve_in_path=True) == (
                "clang-cl",
                ["C:/LLVM/clang-cl.exe"],
                "c11",
            )
            # `--cc auto` with MSVC target when only clang-cl/cl exist picks clang-cl
            assert resolve_cc_kind_and_prefix(
                "auto", target="x86_64-windows-msvc", resolve_in_path=True
            ) == ("clang-cl", ["C:/LLVM/clang-cl.exe"], "c11")


def test_msvc_archiver_discovery_and_print_cc_cmd() -> None:
    print("[4/7] Testing COFF archiver discovery (`lib.exe` -> `llvm-lib` -> `zig lib`) & `--print-cc-cmd`...")
    with tempfile.TemporaryDirectory(prefix="zc_archiver_") as td:
        tmp = Path(td)
        sdk = _make_fake_sdk_tree(tmp)

        # Priority 1a: `lib.exe` directly on PATH
        with mock.patch("zclang.driver.shutil.which", side_effect=lambda k: "/win/lib.exe" if k == "lib.exe" else None):
            ak, ap = detect_msvc_archiver(resolve_in_path=True, env={}, platform_name="linux")
            assert (ak, ap) == ("lib", ["/win/lib.exe"])
            cmd = build_msvc_archive_command(ak, ap, "foo.lib", ["foo.obj", "shim.obj"])
            assert cmd == ["/win/lib.exe", "/NOLOGO", "/OUT:foo.lib", "foo.obj", "shim.obj"], cmd

        # Priority 1b: `lib.exe` via `VCToolsInstallDir` when not on PATH
        with mock.patch("zclang.driver.shutil.which", return_value=None):
            ak2, ap2 = detect_msvc_archiver(
                target="x86_64-windows-msvc",
                resolve_in_path=True,
                env={"VCToolsInstallDir": str(sdk["vc_tools"])},
                platform_name="linux",
            )
            assert ak2 == "lib" and Path(ap2[0]).resolve() == sdk["lib_exe"].resolve()

        # Priority 2: `llvm-lib` when `lib.exe` is unavailable
        with mock.patch(
            "zclang.driver.shutil.which",
            side_effect=lambda k: "/usr/bin/llvm-lib" if k == "llvm-lib" else None,
        ):
            ak3, ap3 = detect_msvc_archiver(resolve_in_path=True, env={}, platform_name="linux")
            assert (ak3, ap3) == ("llvm-lib", ["/usr/bin/llvm-lib"])
            cmd3 = build_msvc_archive_command(ak3, ap3, "foo.lib", ["foo.obj"])
            assert cmd3 == ["/usr/bin/llvm-lib", "/OUT:foo.lib", "foo.obj"], cmd3

        # Priority 3: `zig lib` when neither `lib.exe` nor `llvm-lib` is available
        fake_zig_help = subprocess.CompletedProcess(
            args=["/usr/bin/zig", "lib", "--help"],
            returncode=0,
            stdout="OVERVIEW: LLVM Lib\n  /OUT:<value>\n",
            stderr="",
        )
        with mock.patch(
            "zclang.driver.shutil.which",
            side_effect=lambda k: "/usr/bin/zig" if k == "zig" else None,
        ):
            ak4, ap4 = detect_msvc_archiver(
                resolve_in_path=True,
                env={},
                platform_name="linux",
                runner=lambda *a, **kw: fake_zig_help,
            )
            assert (ak4, ap4) == ("zig-lib", ["/usr/bin/zig", "lib"])
            cmd4 = build_msvc_archive_command(ak4, ap4, "foo.lib", ["foo.obj"])
            assert cmd4 == ["/usr/bin/zig", "lib", "/OUT:foo.lib", "foo.obj"], cmd4

        # Error when no COFF archiver is available at all
        with mock.patch("zclang.driver.shutil.which", return_value=None):
            try:
                detect_msvc_archiver(resolve_in_path=True, env={}, platform_name="linux")
                raise AssertionError("expected E6002 when no COFF archiver exists")
            except ZcError as err:
                assert err.primary.code == "E6002"
                assert err.primary.kind == "missing_msvc_archiver"

        # CLI `--print-cc-cmd` with `--emit-lib -o foo.lib` across compilers & archivers
        zc_path = tmp / "mylib.zc"
        zc_path.write_text(SIMPLE_LIB_ZC, encoding="utf-8")

        cases = [
            (["--cc", "cl", "--emit-lib", "-o", str(tmp / "mylib.lib"), "--print-cc-cmd", str(zc_path)],
             {"lib.exe": "C:/MSVC/lib.exe"},
             ["/nologo", "/std:c11", "/O2", "/c", "/Fo"],
             ["lib.exe", "/NOLOGO", "/OUT:"]),
            (["--cc", "clang-cl", "--target", "x86_64-windows-msvc", "--emit-lib", "-o", str(tmp / "mylib.lib"), "--print-cc-cmd", str(zc_path)],
             {"llvm-lib": "/usr/bin/llvm-lib"},
             ["clang-cl", "--target=x86_64-windows-msvc", "/nologo", "/std:c11", "/c", "/Fo"],
             ["llvm-lib", "/OUT:"]),
            (["--cc", "clang", "--target", "x86_64-windows-msvc", "--emit-lib", "-o", str(tmp / "mylib.lib"), "--print-cc-cmd", str(zc_path)],
             {"llvm-lib": "/usr/bin/llvm-lib"},
             ["clang", "--target=x86_64-windows-msvc", "-std=c11", "-O3", "-c", "-o"],
             ["llvm-lib", "/OUT:"]),
            (["--cc", "zig", "--target", "x86_64-windows-msvc", "--emit-lib", "-o", str(tmp / "mylib.lib"), "--print-cc-cmd", str(zc_path)],
             {"zig": "/usr/bin/zig"},
             ["zig", "cc", "-target", "x86_64-windows-msvc", "-std=c11", "-O3", "-c", "-o"],
             ["zig", "lib", "/OUT:"]),
        ]
        for argv, fake_which, exp_compile_toks, exp_archive_toks in cases:
            buf = io.StringIO()
            with (
                mock.patch("zclang.driver.shutil.which", side_effect=lambda k, m=fake_which: m.get(k)),
                mock.patch.dict(os.environ, {}, clear=False),
                contextlib.redirect_stdout(buf),
            ):
                rc = driver_main(argv, prog="zc")
            assert rc == 0, f"driver_main failed for {argv}"
            lines = [ln.strip() for ln in buf.getvalue().splitlines() if ln.strip()]
            comp_lines = [ln for ln in lines if ln.startswith("compile:")]
            arch_lines = [ln for ln in lines if ln.startswith("archive:")]
            assert len(comp_lines) == 1 and len(arch_lines) == 1, f"unexpected output for {argv}:\n{lines}"
            for tok in exp_compile_toks:
                assert tok in comp_lines[0], f"missing `{tok}` in compile line: {comp_lines[0]}"
            assert "-fPIC" not in comp_lines[0], f"unexpected -fPIC in Windows COFF compile line: {comp_lines[0]}"
            for tok in exp_archive_toks:
                assert tok in arch_lines[0], f"missing `{tok}` in archive line: {arch_lines[0]}"


def test_discover_msvc_sdk_dirs() -> None:
    print("[5/7] Testing `discover_msvc_sdk_dirs()` (INCLUDE/LIB, VCToolsInstallDir, WindowsSdkDir, vswhere)...")
    with tempfile.TemporaryDirectory(prefix="zc_sdk_disc_") as td:
        tmp = Path(td)
        sdk = _make_fake_sdk_tree(tmp)

        # Case A: `INCLUDE` and `LIB` env vars (semicolon-separated)
        inc_env = f"{sdk['vc_inc']};{sdk['ucrt_inc']};{tmp / 'nonexistent_inc'}"
        lib_env = f"{sdk['vc_lib_x64']};{tmp / 'nonexistent_lib'}"
        res_a = discover_msvc_sdk_dirs(
            target="x86_64-windows-msvc",
            env={"INCLUDE": inc_env, "LIB": lib_env},
            platform_name="linux",
        )
        assert res_a["include_dirs"] == [str(sdk["vc_inc"]), str(sdk["ucrt_inc"])], res_a
        assert res_a["lib_dirs"] == [str(sdk["vc_lib_x64"])], res_a
        assert "env:INCLUDE" in res_a["searched"]

        # Case B: `VCToolsInstallDir` + `WindowsSdkDir` + `WindowsSDKVersion` (with trailing backslashes)
        res_b = discover_msvc_sdk_dirs(
            target="aarch64-windows-msvc",
            env={
                "VCToolsInstallDir": str(sdk["vc_tools"]) + "\\",
                "WindowsSdkDir": str(sdk["kits_root"]) + "\\",
                "WindowsSDKVersion": "10.0.19041.0\\",
            },
            platform_name="linux",
        )
        assert str(sdk["vc_inc"]) in res_b["include_dirs"]
        assert str(sdk["kits_root"] / "Include" / "10.0.19041.0" / "ucrt") in res_b["include_dirs"]
        assert str(sdk["kits_root"] / "Include" / "10.0.19041.0" / "um") in res_b["include_dirs"]
        assert str(sdk["kits_root"] / "Include" / "10.0.19041.0" / "shared") in res_b["include_dirs"]
        assert str(sdk["vc_lib_arm64"]) in res_b["lib_dirs"], f"expected arm64 lib dir: {res_b}"
        assert res_b["windows_sdk_version"] == "10.0.19041.0"

        # Case C: Auto-select newest SDK version (10.0.22621.0 > 10.0.19041.0 > 10.0.9999.0) when WindowsSDKVersion omitted
        res_c = discover_msvc_sdk_dirs(
            target="x86_64-windows-msvc",
            env={"WindowsSdkDir": str(sdk["kits_root"])},
            platform_name="linux",
        )
        assert res_c["windows_sdk_version"] == "10.0.22621.0", res_c
        assert str(sdk["ucrt_inc"]) in res_c["include_dirs"]
        assert str(sdk["um_inc"]) in res_c["include_dirs"]
        assert str(sdk["shared_inc"]) in res_c["include_dirs"]

        # Case D: Simulated Windows host with `vswhere.exe` + default `Windows Kits\10`
        pf86 = tmp / "PF86"
        vswhere_exe = pf86 / "Microsoft Visual Studio" / "Installer" / "vswhere.exe"
        vswhere_exe.parent.mkdir(parents=True, exist_ok=True)
        vswhere_exe.write_bytes(b"FAKE_VSWHERE")
        # Copy Windows Kits layout under PF86
        shutil.copytree(sdk["kits_root"], pf86 / "Windows Kits" / "10")

        def _fake_vswhere(cmd, **kwargs):
            assert str(vswhere_exe) == cmd[0]
            return subprocess.CompletedProcess(
                args=cmd,
                returncode=0,
                stdout=str(sdk["vs_root"]) + "\n",
                stderr="",
            )

        res_d = discover_msvc_sdk_dirs(
            target="x86_64-windows-msvc",
            env={"ProgramFiles(x86)": str(pf86)},
            platform_name="win32",
            runner=_fake_vswhere,
        )
        assert res_d["vc_tools_dir"] == str(sdk["vc_tools"]), res_d
        assert str(sdk["vc_inc"]) in res_d["include_dirs"]
        assert res_d["windows_sdk_version"] == "10.0.22621.0"
        assert any(p.endswith(os.path.join("10.0.22621.0", "ucrt")) for p in res_d["include_dirs"]), res_d

        # Case E: Clean Linux host with no MSVC env vars -> empty dirs + searched paths recorded
        res_e = discover_msvc_sdk_dirs(target="x86_64-windows-msvc", env={}, platform_name="linux")
        assert res_e["include_dirs"] == []
        assert res_e["lib_dirs"] == []
        assert res_e["vc_tools_dir"] is None
        assert "env:INCLUDE" in res_e["searched"] and "env:VCToolsInstallDir" in res_e["searched"]


def test_simulated_msvc_lib_execution_and_buildsys() -> None:
    print("[6/7] Testing simulated full `--emit-lib -o foo.lib` & `zc build --lib` COFF pipeline...")
    with tempfile.TemporaryDirectory(prefix="zc_sim_coff_") as td:
        tmp = Path(td)
        helper_c = tmp / "helper.c"
        helper_c.write_text(HELPER_C, encoding="utf-8")
        out_lib = tmp / "my_engine.lib"

        # 1. `compile_source(..., cc="cl", emit_lib=True, out_bin=".../my_engine.lib", extra_c_files=[helper.c])`
        recorded_cmds: list[list[str]] = []

        def _fake_run(cmd, **kwargs):
            recorded_cmds.append(list(cmd))
            # Create dummy output file for `/Fo...` or `/OUT:...`
            for tok in cmd:
                if tok.startswith("/Fo"):
                    Path(tok[3:]).write_bytes(b"COFF_OBJ")
                elif tok.startswith("/OUT:"):
                    Path(tok[5:]).write_bytes(b"!<arch>\nCOFF_LIB")
            return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="", stderr="")

        fake_tools = {"cl": "/mock/cl.exe", "lib.exe": "/mock/lib.exe"}
        with (
            mock.patch("zclang.driver.shutil.which", side_effect=lambda k: fake_tools.get(k)),
            mock.patch("zclang.driver.subprocess.run", side_effect=_fake_run),
        ):
            rc, _, _, _ = compile_source(
                SAMPLE_LIB_ZC,
                filename=str(tmp / "engine.zc"),
                out_bin=str(out_lib),
                emit_lib=True,
                cc="cl",
                opt="O3",
                extra_c_files=[str(helper_c)],
            )
        assert rc == 0
        assert out_lib.is_file(), "expected my_engine.lib to be written"
        assert (tmp / "my_engine.h").is_file(), "expected auto-emitted my_engine.h alongside .lib"
        assert len(recorded_cmds) == 3, f"expected 2 compiles + 1 archive, got {recorded_cmds}"
        assert recorded_cmds[0][0] == "/mock/cl.exe" and "/c" in recorded_cmds[0] and "/std:c11" in recorded_cmds[0]
        assert recorded_cmds[1][0] == "/mock/cl.exe" and str(helper_c) in recorded_cmds[1]
        assert recorded_cmds[2][0] == "/mock/lib.exe"
        assert "/NOLOGO" in recorded_cmds[2]
        assert f"/OUT:{out_lib}" in recorded_cmds[2]
        assert len([t for t in recorded_cmds[2] if t.endswith(".obj")]) == 2, recorded_cmds[2]

        # 2. `buildsys.build_project` with `kind = "lib"` and `target = "x86_64-windows-msvc"` + `clang` + `llvm-lib`
        proj = tmp / "win_lib_proj"
        (proj / "src").mkdir(parents=True)
        (proj / "zc.toml").write_text(
            '[package]\nname = "zstream_core"\nversion = "0.1.0"\nkind = "lib"\nentry = "src/lib.zc"\n\n'
            '[build]\ncc = "clang"\ntarget = "x86_64-windows-msvc"\nopt = "O3"\n',
            encoding="utf-8",
        )
        (proj / "src" / "lib.zc").write_text(SIMPLE_LIB_ZC, encoding="utf-8")

        bs_cmds: list[list[str]] = []

        def _fake_bs_run(cmd, **kwargs):
            bs_cmds.append(list(cmd))
            if "--version" in cmd:
                return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="mock clang 18.0\n", stderr="")
            for i, tok in enumerate(cmd):
                if tok == "-o" and i + 1 < len(cmd):
                    Path(cmd[i + 1]).write_bytes(b"COFF_OBJ")
                elif tok.startswith("/OUT:"):
                    Path(tok[5:]).write_bytes(b"!<arch>\nCOFF_LIB")
            return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="", stderr="")

        fake_bs_tools = {"clang": "/mock/clang", "llvm-lib": "/mock/llvm-lib"}
        manifest = load_manifest(proj / "zc.toml")
        with (
            mock.patch("zclang.driver.shutil.which", side_effect=lambda k: fake_bs_tools.get(k)),
            mock.patch("zclang.buildsys.subprocess.run", side_effect=_fake_bs_run),
        ):
            res = build_project(manifest, quiet=True)

        assert res.output_path == (proj / "out" / "zstream_core.lib").resolve()
        assert res.output_path.is_file()
        assert res.header_path is not None and res.header_path.is_file()
        compile_calls = [c for c in bs_cmds if "-c" in c]
        archive_calls = [c for c in bs_cmds if c[0] == "/mock/llvm-lib" and "--version" not in c]
        assert len(compile_calls) == 1 and "--target=x86_64-windows-msvc" in compile_calls[0], bs_cmds
        assert "-fPIC" not in compile_calls[0]
        assert len(archive_calls) == 1 and any(t.startswith("/OUT:") for t in archive_calls[0]), archive_calls
        assert any(t.endswith(".obj") for t in archive_calls[0]), archive_calls

        # 3. Verify `zclang_std_shim.c` is automatically compiled to `.obj` and archived in `.lib` mode
        std_lib_zc = (
            'extern "C" {\n'
            "    fn zc_std_time_monotonic_ns() -> u64;\n"
            "}\n\n"
            'pub extern "C" fn zc_now_ns() -> u64 {\n'
            "    zc_std_time_monotonic_ns()\n"
            "}\n"
        )
        std_lib_file = tmp / "std_user.zc"
        std_lib_file.write_text(std_lib_zc, encoding="utf-8")
        buf_std = io.StringIO()
        with (
            mock.patch("zclang.driver.shutil.which", side_effect=lambda k: {"llvm-lib": "/usr/bin/llvm-lib"}.get(k)),
            contextlib.redirect_stdout(buf_std),
        ):
            rc_std, _, _, _ = compile_source(
                std_lib_zc,
                filename=str(std_lib_file),
                out_bin=str(tmp / "std_user.lib"),
                emit_lib=True,
                cc="clang",
                target="x86_64-windows-msvc",
                print_cc_cmd=True,
            )
        assert rc_std == 0
        std_lines = [ln.strip() for ln in buf_std.getvalue().splitlines() if ln.strip()]
        std_compiles = [ln for ln in std_lines if ln.startswith("compile:")]
        std_archives = [ln for ln in std_lines if ln.startswith("archive:")]
        assert len(std_compiles) == 2 and any("zclang_std_shim.c" in ln for ln in std_compiles), std_lines
        assert len(std_archives) == 1 and "zclang_std_shim.obj" in std_archives[0], std_lines


def test_zig_missing_msvc_sdk_friendly_diagnostic() -> None:
    print("[7/7] Testing `zig cc` `LibCStdLibHeaderNotFound` -> friendly AI `E6002` diagnostic...")
    with tempfile.TemporaryDirectory(prefix="zc_zig_msvc_err_") as td:
        tmp = Path(td)
        out_lib = tmp / "foo.lib"

        def _fake_zig_fail(cmd, **kwargs):
            return subprocess.CompletedProcess(
                args=cmd,
                returncode=1,
                stdout="",
                stderr="error: LibCStdLibHeaderNotFound\n",
            )

        with (
            mock.patch("zclang.driver.shutil.which", side_effect=lambda k: "/usr/bin/zig" if k == "zig" else None),
            mock.patch("zclang.driver.subprocess.run", side_effect=_fake_zig_fail),
            mock.patch.dict(os.environ, {}, clear=True),
        ):
            try:
                compile_source(
                    SIMPLE_LIB_ZC,
                    filename=str(tmp / "foo.zc"),
                    out_bin=str(out_lib),
                    emit_lib=True,
                    cc="zig",
                    target="x86_64-windows-msvc",
                )
                raise AssertionError("expected E6002 ZcError on LibCStdLibHeaderNotFound")
            except ZcError as err:
                assert err.exit_code == EXIT_C11_BACKEND, err.exit_code
                diag = err.primary
                assert diag.code == "E6002", diag
                assert diag.kind == "missing_msvc_sdk", diag
                assert "LibCStdLibHeaderNotFound" in diag.message
                assert diag.hint is not None
                assert "--cc clang" in diag.hint, diag.hint
                assert "x86_64-windows-gnu" in diag.hint, diag.hint
                assert "Developer" in diag.hint, diag.hint
                assert diag.facts.get("zig_error") == "LibCStdLibHeaderNotFound", diag.facts
                assert isinstance(diag.facts.get("searched_paths"), list) and len(diag.facts["searched_paths"]) >= 3, diag.facts

                # Verify AI JSONL serialization renders cleanly
                ai_out = format_diagnostics_ai(err.diagnostics, exit_code=err.exit_code)
                parsed = json.loads(ai_out)
                assert parsed["exit_code"] == EXIT_C11_BACKEND, parsed
                d0 = parsed["diagnostics"][0]
                assert d0["code"] == "E6002", d0
                assert d0["kind"] == "missing_msvc_sdk", d0
                assert "searched_paths" in d0["facts"], d0

        # Verify that when MSVC SDK dirs ARE discovered in env, `zig cc` receives `-isystem <dir>`!
        sdk = _make_fake_sdk_tree(tmp / "sdk")
        with mock.patch.dict(
            os.environ,
            {
                "VCToolsInstallDir": str(sdk["vc_tools"]),
                "WindowsSdkDir": str(sdk["kits_root"]),
                "WindowsSDKVersion": "10.0.22621.0",
            },
            clear=False,
        ):
            plan = plan_emit_lib_commands(
                "out.c",
                str(out_lib),
                cc="zig",
                target="x86_64-windows-msvc",
                resolve_in_path=False,
            )
            assert plan["mode"] == "coff_lib"
            comp_cmd = plan["compile_cmds"][0]
            assert "-isystem" in comp_cmd
            assert str(sdk["vc_inc"]) in comp_cmd
            assert str(sdk["ucrt_inc"]) in comp_cmd
            assert str(sdk["um_inc"]) in comp_cmd
            assert str(sdk["shared_inc"]) in comp_cmd


def main() -> int:
    test_native_posix_emit_lib_a_e2e()
    test_msvc_predicates_and_triple_normalization()
    test_msvc_compiler_flags_and_commands()
    test_msvc_archiver_discovery_and_print_cc_cmd()
    test_discover_msvc_sdk_dirs()
    test_simulated_msvc_lib_execution_and_buildsys()
    test_zig_missing_msvc_sdk_friendly_diagnostic()
    print("\nALL 7 WINDOWS MSVC `.lib` & SDK DISCOVERY TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
