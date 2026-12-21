"""Environment & toolchain diagnostics for the ZC compiler (`zc doctor [--json]`)."""

from __future__ import annotations

import argparse
import ctypes
import errno
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
from typing import Any, Callable, Dict, List, Optional, Sequence, TextIO

from zclang.driver import ZC_VERSION, resolve_zc_home


def _collect_devtools_summary() -> Dict[str, Any]:
    """Return compact devtools discovery summary without failing core doctor checks."""
    try:
        from zclang.devtools import probe_all_devtools_summary

        return probe_all_devtools_summary()
    except Exception as exc:
        return {"found_count": 0, "total_count": 0, "error": str(exc), "tools": {}}


def _detect_page_size() -> int:
    """Return real OS virtual-memory page size (`SC_PAGESIZE` on POSIX, 4096 on Win32)."""
    if os.name == "nt":
        return 4096
    try:
        val = os.sysconf("SC_PAGESIZE")
        if isinstance(val, int) and val > 0:
            return val
    except (AttributeError, OSError, ValueError):
        pass
    return 4096


def _probe_compiler_version(path: str, *, is_zig: bool = False) -> Optional[str]:
    """Run `<compiler> --version` (or `zig version`) and return the first non-empty line."""
    cmd = [path, "version"] if is_zig else [path, "--version"]
    try:
        proc = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=5,
        )
        raw = (proc.stdout or "") + "\n" + (proc.stderr or "")
        for line in raw.splitlines():
            stripped = line.strip()
            if stripped:
                return stripped
    except (OSError, subprocess.SubprocessError):
        return None
    return None


def _probe_compilers(
    which_fn: Callable[[str], Optional[str]] = shutil.which,
) -> Dict[str, Dict[str, Any]]:
    """Probe available C11 backend compilers (`zig`, `clang`, `gcc`, `cc`, `ccomp`)."""
    results: Dict[str, Dict[str, Any]] = {}
    for name in ("zig", "clang", "gcc", "cc", "ccomp"):
        found = which_fn(name)
        if found:
            version = _probe_compiler_version(found, is_zig=(name == "zig"))
            results[name] = {
                "found": True,
                "path": found,
                "version": version,
            }
        else:
            results[name] = {
                "found": False,
                "path": None,
                "version": None,
            }
    return results


def _resolve_auto_defaults(compilers: Dict[str, Dict[str, Any]]) -> Dict[str, Dict[str, Any]]:
    """Compute which C11 backend `--cc auto` will choose for native and `--target` builds."""
    native_kind: Optional[str] = None
    native_argv: Optional[List[str]] = None
    for cand in ("gcc", "clang", "cc"):
        info = compilers.get(cand, {})
        if info.get("found") and info.get("path"):
            stem = Path(str(info["path"])).stem.lower()
            native_kind = "clang" if "clang" in stem else ("gcc" if "gcc" in stem else "cc")
            native_argv = [str(info["path"])]
            break
    if native_kind is None and compilers.get("zig", {}).get("found"):
        native_kind = "zig"
        native_argv = [str(compilers["zig"]["path"]), "cc"]

    cross_kind: Optional[str] = None
    cross_argv: Optional[List[str]] = None
    if compilers.get("zig", {}).get("found") and compilers["zig"].get("path"):
        cross_kind = "zig"
        cross_argv = [str(compilers["zig"]["path"]), "cc"]
    elif compilers.get("clang", {}).get("found") and compilers["clang"].get("path"):
        cross_kind = "clang"
        cross_argv = [str(compilers["clang"]["path"])]

    return {
        "native": {"kind": native_kind, "argv": native_argv},
        "cross_target": {"kind": cross_kind, "argv": cross_argv},
    }


def _probe_linux_io_uring() -> Dict[str, Any]:
    """Probe Linux `io_uring_setup` syscall availability without creating a ring."""
    sysctl_path = Path("/proc/sys/kernel/io_uring_disabled")
    sysctl_val: Optional[str] = None
    try:
        if sysctl_path.is_file():
            sysctl_val = sysctl_path.read_text(encoding="utf-8").strip()
    except OSError:
        sysctl_val = None

    if sysctl_val == "2":
        return {"available": False, "detail": "disabled by kernel.io_uring_disabled=2"}

    euid = os.geteuid() if hasattr(os, "geteuid") else None
    if sysctl_val == "1" and euid is not None and euid != 0:
        return {
            "available": False,
            "detail": "disabled for unprivileged users (kernel.io_uring_disabled=1)",
        }

    # SYS_io_uring_setup is 425 across Linux x86_64, aarch64, riscv64, arm, ppc64, s390x.
    try:
        libc = ctypes.CDLL(None, use_errno=True)
        rc = libc.syscall(425, 0, 0)
        err = ctypes.get_errno()
        if rc == 0 or err in (errno.EINVAL, errno.EFAULT):
            return {"available": True, "detail": "supported (io_uring_setup syscall active)"}
        if err == errno.ENOSYS:
            return {"available": False, "detail": "unavailable (kernel returned ENOSYS)"}
        if err in (errno.EPERM, errno.EACCES):
            return {
                "available": False,
                "detail": "blocked by seccomp or kernel policy (EPERM/EACCES)",
            }
        err_name = errno.errorcode.get(err, str(err))
        return {"available": False, "detail": f"probe returned errno {err_name}"}
    except Exception as exc:
        return {"available": False, "detail": f"probe failed ({exc})"}


def _probe_linux_memfd_create() -> Dict[str, Any]:
    """Probe `memfd_create` support by opening and immediately closing an anonymous fd."""
    if not hasattr(os, "memfd_create"):
        return {"available": False, "detail": "os.memfd_create not exposed by Python build"}
    try:
        fd = os.memfd_create("zc_doctor_probe", 0)
        os.close(fd)
        return {"available": True, "detail": "supported"}
    except OSError as exc:
        return {"available": False, "detail": f"unavailable ({exc.strerror or exc})"}


def _probe_linux_udmabuf() -> Dict[str, Any]:
    """Check `/dev/udmabuf` device presence and read/write permissions."""
    dev = Path("/dev/udmabuf")
    exists = dev.exists()
    if not exists:
        return {
            "available": False,
            "exists": False,
            "accessible": False,
            "detail": "/dev/udmabuf not present (load `udmabuf` kernel module for zero-copy UMA DMA)",
        }
    accessible = os.access(dev, os.R_OK | os.W_OK)
    if accessible:
        return {
            "available": True,
            "exists": True,
            "accessible": True,
            "detail": "/dev/udmabuf present and read/write accessible",
        }
    return {
        "available": False,
        "exists": True,
        "accessible": False,
        "detail": "/dev/udmabuf present (unprivileged; requires udev/group rw permission for DMA-BUF)",
    }


def _probe_linux_af_xdp() -> Dict[str, Any]:
    """Report `AF_XDP` privilege note (`geteuid() == 0` vs unprivileged)."""
    euid = os.geteuid() if hasattr(os, "geteuid") else None
    if euid == 0:
        return {
            "privileged": True,
            "euid": 0,
            "detail": "running as root (euid=0); AF_XDP / CAP_NET_RAW available",
        }
    return {
        "privileged": False,
        "euid": euid,
        "detail": f"unprivileged (euid={euid}); AF_XDP requires root or CAP_NET_RAW+CAP_NET_ADMIN (UDP fallback active)",
    }


def _probe_os_capabilities(sys_name: str) -> Dict[str, Any]:
    """Probe OS-specific zero-syscall / DMA / networking capabilities."""
    if sys_name == "Linux":
        return {
            "io_uring": _probe_linux_io_uring(),
            "memfd_create": _probe_linux_memfd_create(),
            "udmabuf": _probe_linux_udmabuf(),
            "af_xdp": _probe_linux_af_xdp(),
        }
    note = f"Linux-only capability (host OS is {sys_name})"
    return {
        "io_uring": {"available": False, "detail": note},
        "memfd_create": {"available": False, "detail": note},
        "udmabuf": {"available": False, "exists": False, "accessible": False, "detail": note},
        "af_xdp": {"privileged": False, "euid": None, "detail": note},
    }


def _compiler_install_hints(sys_name: str) -> List[str]:
    """Return exact, platform-tailored C11 compiler install instructions."""
    if sys_name == "Linux":
        return [
            "Debian/Ubuntu: sudo apt update && sudo apt install -y gcc libc6-dev",
            "Fedora/RHEL:   sudo dnf install -y gcc glibc-devel",
            "Arch Linux:    sudo pacman -S --needed gcc",
            "Portable cross-compile (optional): install Zig (`zig cc`) from https://ziglang.org/download/",
        ]
    if sys_name == "Darwin":
        return [
            "macOS CLT:     xcode-select --install",
            "Homebrew:      brew install llvm zig",
        ]
    if sys_name == "Windows":
        return [
            "Scoop:         scoop install zig   (or: scoop install gcc)",
            "Winget:        winget install zig.zig   (or: winget install LLVM.LLVM)",
        ]
    return [
        "Install a C11 compiler (`gcc`, `clang`, `cc`, or `zig`) and ensure it is in your PATH.",
    ]


def collect_doctor_report(
    *,
    zc_home: Optional[Path] = None,
    which_fn: Callable[[str], Optional[str]] = shutil.which,
) -> Dict[str, Any]:
    """Collect full structured ZC environment & toolchain report."""
    sys_name = platform.system()
    arch = platform.machine()
    kernel = platform.release()
    page_size = _detect_page_size()
    home = zc_home.resolve() if zc_home is not None else resolve_zc_home()

    compilers = _probe_compilers(which_fn=which_fn)
    default_auto = _resolve_auto_defaults(compilers)
    has_c11 = any(compilers[c]["found"] for c in ("zig", "clang", "gcc", "cc"))

    capabilities = _probe_os_capabilities(sys_name)

    stdlib_std_dir = home / "stdlib" / "std"
    stdlib_modules = (
        sorted(p.stem for p in stdlib_std_dir.glob("*.zc"))
        if stdlib_std_dir.is_dir()
        else []
    )
    stdlib_present = stdlib_std_dir.is_dir() and len(stdlib_modules) > 0

    shim_path = home / "csrc" / "zclang_std_shim.c"
    shim_present = shim_path.is_file()
    rt_hdr_path = home / "csrc" / "zclang_rt.h"
    rt_hdr_present = rt_hdr_path.is_file()
    vscode_dir = home / "editors" / "vscode-zc"
    vscode_present = vscode_dir.is_dir()

    missing: List[str] = []
    install_hints: List[str] = []
    if not has_c11:
        missing.append("c11_compiler")
        install_hints.extend(_compiler_install_hints(sys_name))
    if not stdlib_present:
        missing.append("stdlib")
        install_hints.append(
            f"stdlib/std/*.zc not found under ZC_HOME={home}; set ZC_HOME or reinstall via scripts/install.sh"
        )
    if not shim_present:
        missing.append("runtime_shim")
        install_hints.append(
            f"csrc/zclang_std_shim.c not found under ZC_HOME={home}; set ZC_HOME or reinstall via scripts/install.sh"
        )

    ok = has_c11 and stdlib_present and shim_present

    return {
        "ok": ok,
        "zc_version": f"ZC {ZC_VERSION}",
        "version": ZC_VERSION,
        "python_version": platform.python_version(),
        "os": sys_name,
        "arch": arch,
        "kernel": kernel,
        "page_size": page_size,
        "zc_home": str(home),
        "compilers": compilers,
        "default_cc_auto": default_auto,
        "capabilities": capabilities,
        "toolchain": {
            "stdlib_std_dir": str(stdlib_std_dir),
            "stdlib_present": stdlib_present,
            "stdlib_module_count": len(stdlib_modules),
            "stdlib_modules": stdlib_modules,
            "runtime_shim_path": str(shim_path),
            "runtime_shim_present": shim_present,
            "runtime_header_path": str(rt_hdr_path),
            "runtime_header_present": rt_hdr_present,
            "vscode_ext_dir": str(vscode_dir),
            "vscode_ext_present": vscode_present,
        },
        "devtools": _collect_devtools_summary(),
        "missing": missing,
        "install_hints": install_hints,
    }


def format_doctor_human(report: Dict[str, Any]) -> str:
    """Format a `collect_doctor_report()` dict into a concise human-readable summary."""
    lines: List[str] = []
    lines.append(f"{report['zc_version']} doctor")
    lines.append(
        f"  Host:       {report['os']} {report['arch']} (kernel {report['kernel']}, "
        f"page size {report['page_size']} B)"
    )
    lines.append(f"  Python:     {report['python_version']}")
    lines.append(f"  ZC_HOME:    {report['zc_home']}")
    lines.append("")

    lines.append("C11 Backends:")
    compilers: Dict[str, Dict[str, Any]] = report["compilers"]
    for name in ("zig", "clang", "gcc", "cc", "ccomp"):
        info = compilers[name]
        if info["found"]:
            ver = info["version"] or "detected"
            lines.append(f"  [ok]   {name:<6} {info['path']} ({ver})")
        else:
            lines.append(f"  [miss] {name:<6} not found in PATH")

    auto_info = report["default_cc_auto"]
    nat = auto_info["native"]
    cross = auto_info["cross_target"]
    nat_label = " ".join(nat["argv"]) if nat["argv"] else "none"
    cross_label = " ".join(cross["argv"]) if cross["argv"] else "none (install zig or clang for --target)"
    lines.append(f"  --cc auto (native):   {nat_label}")
    lines.append(f"  --cc auto (--target): {cross_label}")
    lines.append("")

    lines.append("OS Capabilities:")
    caps = report["capabilities"]
    io_u = caps["io_uring"]
    mfd = caps["memfd_create"]
    udma = caps["udmabuf"]
    xdp = caps["af_xdp"]
    lines.append(f"  [{'ok' if io_u['available'] else 'info'}] io_uring:     {io_u['detail']}")
    lines.append(f"  [{'ok' if mfd['available'] else 'info'}] memfd_create: {mfd['detail']}")
    lines.append(f"  [{'ok' if udma['available'] else 'info'}] /dev/udmabuf: {udma['detail']}")
    lines.append(f"  [{'ok' if xdp['privileged'] else 'info'}] AF_XDP:       {xdp['detail']}")
    lines.append("")

    tc = report["toolchain"]
    lines.append("ZC Toolchain Assets:")
    std_status = "ok" if tc["stdlib_present"] else "FAIL"
    shim_status = "ok" if tc["runtime_shim_present"] else "FAIL"
    vs_status = "ok" if tc["vscode_ext_present"] else "info"
    lines.append(
        f"  [{std_status:<4}] stdlib/std/:           "
        f"{tc['stdlib_module_count']} modules ({tc['stdlib_std_dir']})"
    )
    lines.append(
        f"  [{shim_status:<4}] csrc/zclang_std_shim.c: "
        f"{'present' if tc['runtime_shim_present'] else 'MISSING'} ({tc['runtime_shim_path']})"
    )
    lines.append(
        f"  [{vs_status:<4}] editors/vscode-zc/:     "
        f"{'present' if tc['vscode_ext_present'] else 'not bundled'} ({tc['vscode_ext_dir']})"
    )
    lines.append("")

    if report["ok"]:
        lines.append("Status: READY (all required C11 backend, stdlib, and runtime shim checks passed)")
    else:
        lines.append(f"Status: NOT READY (missing: {', '.join(report['missing'])})")
        if report["install_hints"]:
            lines.append("Install / Fix Instructions:")
            for hint in report["install_hints"]:
                lines.append(f"  - {hint}")
    return "\n".join(lines)


def run_doctor(
    argv: Optional[Sequence[str]] = None,
    *,
    stream: Optional[TextIO] = None,
    zc_home: Optional[Path] = None,
    which_fn: Callable[[str], Optional[str]] = shutil.which,
) -> int:
    """CLI entrypoint for `zc doctor [--json]`."""
    out = stream if stream is not None else sys.stdout
    parser = argparse.ArgumentParser(
        prog="zc doctor",
        description="Inspect C11 backends, OS capabilities, and ZC stdlib/runtime installation.",
    )
    parser.add_argument(
        "--json",
        dest="as_json",
        action="store_true",
        help="Emit machine-readable JSON diagnostics for CI/automation",
    )
    try:
        ns = parser.parse_args(list(argv) if argv is not None else [])
    except SystemExit as exc:
        return 0 if exc.code == 0 else 1

    report = collect_doctor_report(zc_home=zc_home, which_fn=which_fn)
    if ns.as_json:
        print(json.dumps(report, indent=2, sort_keys=True), file=out)
    else:
        print(format_doctor_human(report), file=out)
    return 0 if report["ok"] else 1


__all__ = [
    "collect_doctor_report",
    "format_doctor_human",
    "run_doctor",
]
