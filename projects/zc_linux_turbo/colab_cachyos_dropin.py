#!/usr/bin/env python3
"""Google Colab Plain-CPU Driver: Hybrid CachyOS 6.12/cachy Drop-In via `bin/zc-kbuild-cc`.

Runs strictly on a PLAIN CPU Colab VM (NO GPU, NO TPU) and ALWAYS stops the session
in `finally:` so zero compute units can leak even on failure or exception.

Builds real `CachyOS/linux` branch `6.12/cachy` with:
  make -j{nproc} CC=/tmp/zc_cachy_work/bin/zc-kbuild-cc REAL_CC=gcc bzImage
targeting:
  ZC_ALLOWLIST="lib/math/gcd.c,lib/bsearch.c,lib/sort.c,lib/hexdump.c,lib/string.c,lib/rbtree.c,lib/crc32.c,lib/kfifo.c,lib/hweight.c"

Compares `readelf -Ws` / `nm` symbols of every allowlisted `.o` built by Kbuild
against reference GCC `.o`, boots `bzImage` in QEMU, generates an Anneal-style
verification receipt via `python3 -m zclang.verify_receipt`, and downloads ONLY
text/JSON/MD reports (NEVER binaries):
  - `projects/zc_linux_turbo/reports/colab_cachyos_dropin_report.json`
  - `projects/zc_linux_turbo/reports/colab_cachyos_dropin_boot.log`
  - `projects/zc_linux_turbo/reports/colab_cachyos_dropin_receipt.json`
  - `projects/zc_linux_turbo/reports/colab_cachyos_dropin_receipt.md`
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path

COLAB_BIN = "/home/kylian/.local/bin/colab"
SESSION = "zc_cachyos_dropin"
PROJ_DIR = Path(__file__).resolve().parent
ZC_ROOT = PROJ_DIR.parent.parent
REPORTS_DIR = PROJ_DIR / "reports"
ALLOWLIST = (
    "lib/math/gcd.c,lib/bsearch.c,lib/sort.c,lib/hexdump.c,"
    "lib/string.c,lib/rbtree.c,lib/crc32.c,lib/kfifo.c,lib/hweight.c"
)

REMOTE_SCRIPT = r"""
import json, os, shutil, subprocess, sys, tarfile, time
from pathlib import Path

ALLOWLIST = (
    "lib/math/gcd.c,lib/bsearch.c,lib/sort.c,lib/hexdump.c,"
    "lib/string.c,lib/rbtree.c,lib/crc32.c,lib/kfifo.c,lib/hweight.c"
)
ALLOWLIST_ITEMS = [x.strip() for x in ALLOWLIST.split(",") if x.strip()]

def sh(cmd, cwd=None, check=True, timeout=900, env=None):
    print("+", cmd, flush=True)
    r = subprocess.run(cmd, shell=True, cwd=cwd, text=True, capture_output=True, timeout=timeout, env=env)
    if check and r.returncode != 0:
        print("STDOUT:", r.stdout[-2500:], flush=True)
        print("STDERR:", r.stderr[-2500:], flush=True)
        raise RuntimeError(f"cmd failed ({r.returncode}): {cmd}")
    return r

def parse_nm_symbols(nm_text):
    syms = {}
    for line in nm_text.splitlines():
        parts = line.strip().split()
        if len(parts) == 3:
            _addr, typ, name = parts
            syms[name] = typ
        elif len(parts) == 2:
            typ, name = parts
            syms[name] = typ
    return syms

def parse_readelf_ws(text):
    syms = {}
    for line in text.splitlines():
        parts = line.split()
        if len(parts) >= 8 and parts[0].endswith(":") and parts[0][:-1].isdigit():
            size_s, typ, bind, ndx, name = parts[2], parts[3], parts[4], parts[6], parts[7]
            if typ in ("FILE", "SECTION") or not name:
                continue
            try:
                size = int(size_s, 0)
            except ValueError:
                size = -1
            syms[name] = {"type": typ, "bind": bind, "ndx": ndx, "size": size}
    return syms

t_job_start = time.time()

# 1. Extract uploaded ZC bundle
work = Path("/tmp/zc_cachy_work")
if work.exists():
    shutil.rmtree(work)
work.mkdir(parents=True)
with tarfile.open("/tmp/zc_cachy_bundle.tar.gz", "r:gz") as tf:
    if hasattr(tarfile, "data_filter"):
        tf.extractall(work, filter="data")
    else:
        tf.extractall(work)

wrapper = work / "bin" / "zc-kbuild-cc"
os.chmod(wrapper, 0o755)
assert wrapper.is_file() and os.access(wrapper, os.X_OK), f"wrapper missing or not executable: {wrapper}"

# 2. Ensure build + QEMU deps
sh(
    "which bc bison flex gcc make python3 readelf nm qemu-system-x86_64 curl tar gzip || "
    "(apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq "
    "bc bison flex libelf-dev libssl-dev gcc make git binutils qemu-system-x86 curl gzip)",
    timeout=300,
)
nproc = os.cpu_count() or 2
gcc_ver = sh("gcc --version | head -n 1").stdout.strip()
qemu_ver = sh("qemu-system-x86_64 --version | head -n 1").stdout.strip()
cpu_model = sh("lscpu | awk -F: '/Model name/{print $2; exit}' || grep -m1 'model name' /proc/cpuinfo").stdout.strip()
print(f"Colab CPU: {nproc} cores | {cpu_model} | {gcc_ver} | {qemu_ver}", flush=True)

# 3. Fetch real CachyOS/linux 6.12/cachy (tarball first, overlayfs-safe extraction, git fallback)
linux_dir = Path("/tmp/linux_cachyos")
if not (linux_dir / "Makefile").is_file():
    if linux_dir.exists():
        shutil.rmtree(linux_dir)
    t_clone = time.time()
    tarball = Path("/tmp/cachyos-6.12.tar.gz")
    if tarball.exists():
        tarball.unlink()
    dl = sh(
        "curl -fSL --retry 3 --connect-timeout 20 --speed-limit 1024 --speed-time 30 "
        "https://github.com/CachyOS/linux/archive/refs/heads/6.12/cachy.tar.gz -o /tmp/cachyos-6.12.tar.gz",
        check=False,
        timeout=360,
    )
    if dl.returncode == 0 and tarball.is_file():
        extract_root = Path("/tmp/cachyos_extract")
        if extract_root.exists():
            shutil.rmtree(extract_root)
        extract_root.mkdir(parents=True)
        tr = sh(
            "tar -xzf /tmp/cachyos-6.12.tar.gz -C /tmp/cachyos_extract --no-same-owner --no-same-permissions --touch",
            check=False,
            timeout=240,
        )
        candidates = [p for p in extract_root.iterdir() if p.is_dir() and (p / "Makefile").is_file()]
        if not candidates or not (candidates[0] / "lib" / "math" / "gcd.c").is_file():
            print("tar failed or incomplete; trying Python tarfile extraction", flush=True)
            shutil.rmtree(extract_root)
            extract_root.mkdir(parents=True)
            with tarfile.open(tarball, "r:gz") as tf:
                if hasattr(tarfile, "data_filter"):
                    tf.extractall(extract_root, filter="data")
                else:
                    tf.extractall(extract_root)
            candidates = [p for p in extract_root.iterdir() if p.is_dir() and (p / "Makefile").is_file()]
        elif tr.returncode != 0:
            print(f"tar exited {tr.returncode} (overlayfs dir-status quirk), verified tree intact", flush=True)
        assert candidates, "CachyOS tarball did not contain a kernel tree with Makefile"
        shutil.move(str(candidates[0]), str(linux_dir))
        shutil.rmtree(extract_root, ignore_errors=True)
        tarball.unlink(missing_ok=True)
        print(f"Fetched & extracted CachyOS/linux 6.12/cachy tarball in {time.time() - t_clone:.1f}s", flush=True)
    else:
        tarball.unlink(missing_ok=True)
        print("CachyOS tarball failed, falling back to git clone", flush=True)
        sh(
            "GIT_HTTP_LOW_SPEED_LIMIT=1024 GIT_HTTP_LOW_SPEED_TIME=30 "
            "git clone --depth 1 --branch 6.12/cachy https://github.com/CachyOS/linux.git /tmp/linux_cachyos",
            timeout=600,
        )
        print(f"Cloned CachyOS/linux 6.12/cachy in {time.time() - t_clone:.1f}s", flush=True)
else:
    print("Reusing cached /tmp/linux_cachyos", flush=True)

if (linux_dir / ".git").exists():
    cachy_sha = sh("git rev-parse HEAD", cwd=linux_dir).stdout.strip()
else:
    cachy_sha = "github.com/CachyOS/linux:6.12/cachy.tar.gz"
has_bore = (linux_dir / "kernel" / "sched" / "bore.c").is_file()

# 4. Configure CachyOS 6.12/cachy tinyconfig + CachyOS O3/serial options
sh("make tinyconfig", cwd=linux_dir)
cfg_flags = (
    "--enable CONFIG_64BIT "
    "--enable CONFIG_PRINTK "
    "--enable CONFIG_TTY "
    "--enable CONFIG_SERIAL_8250 "
    "--enable CONFIG_SERIAL_8250_CONSOLE "
    "--enable CONFIG_EARLY_PRINTK "
    "--enable CONFIG_CRC32 "
    "--enable CONFIG_GENERIC_HWEIGHT "
    "--enable CONFIG_DEBUG_INFO_NONE "
    "--enable CONFIG_CACHY "
    "--enable CONFIG_CC_OPTIMIZE_FOR_PERFORMANCE_O3 "
    "--disable CONFIG_WERROR "
    "--disable CONFIG_CC_OPTIMIZE_FOR_SIZE "
    '--set-str CONFIG_LOCALVERSION "-cachyos-zc" '
)
sh(f"./scripts/config {cfg_flags}", cwd=linux_dir)
sh("make olddefconfig", cwd=linux_dir)

dot_cfg = (linux_dir / ".config").read_text(encoding="utf-8", errors="replace")
extra_kcflags = []
for sym, default_val in (
    ("CONFIG_ANON_MIN_RATIO", "15"),
    ("CONFIG_CLEAN_LOW_RATIO", "0"),
    ("CONFIG_CLEAN_MIN_RATIO", "15"),
):
    if f"{sym}=" not in dot_cfg:
        extra_kcflags.append(f"-D{sym}={default_val}")
kcflags_arg = f' KCFLAGS="{" ".join(extra_kcflags)}"' if extra_kcflags else ""
if extra_kcflags:
    print(f"Applying mm/vmscan.c KCFLAGS workaround: {extra_kcflags}", flush=True)

# 5. Full bzImage build with CC=bin/zc-kbuild-cc REAL_CC=gcc
telemetry_path = Path("/tmp/zc_cachyos_kbuild_telemetry.jsonl")
if telemetry_path.exists():
    telemetry_path.unlink()

kbuild_env = os.environ.copy()
kbuild_env["ZC_ALLOWLIST"] = ALLOWLIST
kbuild_env["ZC_STRICT_CI"] = os.environ.get("ZC_STRICT_CI", "0")
kbuild_env["ZC_KBUILD_LOG"] = str(telemetry_path)

t_build = time.time()
sh(
    f"make -j{nproc} CC={wrapper} REAL_CC=gcc{kcflags_arg} bzImage",
    cwd=linux_dir,
    timeout=1200,
    env=kbuild_env,
)
build_sec = round(time.time() - t_build, 2)

bzimage = linux_dir / "arch" / "x86" / "boot" / "bzImage"
assert bzimage.is_file(), "bzImage not produced"
bzimage_bytes = bzimage.stat().st_size
print(f"CachyOS bzImage built via zc-kbuild-cc in {build_sec}s ({bzimage_bytes} bytes)", flush=True)

# 6. Snapshot ZC-wrapper .o symbols & .o.cmd fixdep files for every allowlisted TU
tu_records = {}
built_items = []
for rel_c in ALLOWLIST_ITEMS:
    rel_o = rel_c[:-2] + ".o"
    obj = linux_dir / rel_o
    cmd_file = obj.parent / f".{obj.name}.cmd"
    exists = obj.is_file()
    if exists:
        built_items.append(rel_c)
    entry = {
        "tu": rel_c,
        "obj": rel_o,
        "built_by_kbuild": exists,
        "zc_obj_bytes": obj.stat().st_size if exists else 0,
        "o_cmd_exists": cmd_file.is_file(),
        "o_cmd_has_deps": False,
        "zc_nm": {},
        "zc_readelf": {},
    }
    if cmd_file.is_file():
        cmd_txt = cmd_file.read_text(encoding="utf-8", errors="replace")
        entry["o_cmd_has_deps"] = ("deps_" in cmd_txt) or (rel_c in cmd_txt)
        entry["o_cmd_size"] = len(cmd_txt)
    if exists:
        entry["zc_nm"] = parse_nm_symbols(sh(f"nm --defined-only {obj}").stdout)
        entry["zc_readelf"] = parse_readelf_ws(sh(f"readelf -Ws {obj}").stdout)
    tu_records[rel_c] = entry

# 7. Rebuild ONLY the built allowlisted .o files with reference stock gcc
for rel_c in built_items:
    rel_o = rel_c[:-2] + ".o"
    for p in (linux_dir / rel_o, (linux_dir / rel_o).parent / f".{Path(rel_o).name}.cmd"):
        if p.exists():
            p.unlink()

if built_items:
    ref_targets = " ".join(c[:-2] + ".o" for c in built_items)
    sh(f"make -j{nproc} CC=gcc{kcflags_arg} {ref_targets}", cwd=linux_dir, timeout=420)

sym_comparison = {}
for rel_c in ALLOWLIST_ITEMS:
    rec = tu_records[rel_c]
    if not rec["built_by_kbuild"]:
        sym_comparison[rel_c] = {"built_by_kbuild": False}
        continue
    rel_o = rel_c[:-2] + ".o"
    obj = linux_dir / rel_o
    ref_nm = parse_nm_symbols(sh(f"nm --defined-only {obj}").stdout) if obj.is_file() else {}
    ref_re = parse_readelf_ws(sh(f"readelf -Ws {obj}").stdout) if obj.is_file() else {}
    ref_global_defs = {
        k: v for k, v in ref_re.items()
        if v["bind"] in ("GLOBAL", "WEAK") and v["ndx"] != "UND"
    }
    zc_global_defs = {
        k: v for k, v in rec["zc_readelf"].items()
        if v["bind"] in ("GLOBAL", "WEAK") and v["ndx"] != "UND"
    }
    ref_names = set(ref_global_defs.keys())
    zc_names = set(zc_global_defs.keys())
    sym_comparison[rel_c] = {
        "built_by_kbuild": True,
        "ref_obj_bytes": obj.stat().st_size if obj.is_file() else 0,
        "zc_obj_bytes": rec["zc_obj_bytes"],
        "o_cmd_exists": rec["o_cmd_exists"],
        "o_cmd_has_deps": rec["o_cmd_has_deps"],
        "ref_global_symbols": sorted(ref_names),
        "zc_global_symbols": sorted(zc_names),
        "missing_in_zc": sorted(ref_names - zc_names),
        "extra_in_zc": sorted(zc_names - ref_names),
        "global_symbols_exact_match": ref_names == zc_names,
        "ref_nm_defined_count": len(ref_nm),
        "zc_nm_defined_count": len(rec["zc_nm"]),
        "nm_type_mismatches": {
            k: {"ref": ref_nm[k], "zc": rec["zc_nm"][k]}
            for k in sorted(set(ref_nm) & set(rec["zc_nm"]))
            if ref_nm[k] != rec["zc_nm"][k]
        },
    }

# 8. Parse telemetry JSONL
telemetry = []
if telemetry_path.is_file():
    for line in telemetry_path.read_text(encoding="utf-8", errors="replace").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            telemetry.append(json.loads(line))
        except json.JSONDecodeError:
            telemetry.append({"raw": line, "parse_error": True})

lifted_count = sum(1 for t in telemetry if t.get("status") == "lifted")
fallback_count = sum(1 for t in telemetry if t.get("status") == "fallback")
error_count = sum(1 for t in telemetry if t.get("status") == "error_strict")

# 9. Generate Anneal-style verification receipt (JSON + Markdown)
receipt_json = Path("/tmp/colab_cachyos_dropin_receipt.json")
receipt_md = Path("/tmp/colab_cachyos_dropin_receipt.md")
receipt_env = os.environ.copy()
receipt_env["PYTHONPATH"] = str(work)
receipt_r = sh(
    f"python3 -m zclang.verify_receipt "
    f"--out {receipt_json} "
    f"--md-out {receipt_md} "
    f"--kbuild-log {telemetry_path} "
    f"--target x86_64-unknown-linux-gnu "
    f'--flags="-O3 -mcmodel=kernel -mno-sse -mno-avx"',
    check=False,
    timeout=120,
    env=receipt_env,
)
receipt_ok = receipt_r.returncode == 0 and receipt_json.is_file() and receipt_md.is_file()
receipt_summary = {}
if receipt_json.is_file():
    try:
        rdata = json.loads(receipt_json.read_text(encoding="utf-8"))
        receipt_summary = {
            "receipt_sha256": rdata.get("receipt_sha256"),
            "proven_count": len(rdata.get("proven", [])),
            "assumed_count": len(rdata.get("assumed", [])),
            "unverified_count": len(rdata.get("unverified", [])),
        }
    except (OSError, json.JSONDecodeError):
        pass

# 10. Boot the ZC-wrapper-built CachyOS bzImage in QEMU
boot_log_path = Path("/tmp/colab_cachyos_dropin_boot.log")
t_qemu = time.time()
qemu_cmd = [
    "qemu-system-x86_64",
    "-kernel", str(bzimage),
    "-append", "console=ttyS0 earlyprintk=serial panic=-1",
    "-nographic",
    "-no-reboot",
    "-m", "256M",
]
try:
    qr = subprocess.run(
        qemu_cmd,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=35,
    )
    boot_out = qr.stdout or ""
    qemu_rc = qr.returncode
    qemu_timed_out = False
except subprocess.TimeoutExpired as exc:
    boot_out = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
    qemu_rc = -1
    qemu_timed_out = True
qemu_sec = round(time.time() - t_qemu, 2)

boot_log_path.write_text(boot_out, encoding="utf-8")
saw_linux_banner = ("Linux version 6.12" in boot_out) and ("-cachyos-zc" in boot_out)
saw_kernel_init = ("No working init found" in boot_out) or ("Kernel panic - not syncing: VFS" in boot_out) or ("Run /" in boot_out)

report = {
    "kernel_repo": "https://github.com/CachyOS/linux.git",
    "kernel_branch": "6.12/cachy",
    "kernel_sha": cachy_sha,
    "has_bore_file": has_bore,
    "allowlist": ALLOWLIST_ITEMS,
    "built_allowlist_items": built_items,
    "strict_ci_env": kbuild_env["ZC_STRICT_CI"],
    "extra_kcflags_workaround": extra_kcflags,
    "vm": {
        "nproc": nproc,
        "cpu_model": cpu_model,
        "gcc_version": gcc_ver,
        "qemu_version": qemu_ver,
    },
    "build": {
        "command": f"make -j{nproc} CC={wrapper} REAL_CC=gcc{kcflags_arg} bzImage",
        "build_sec": build_sec,
        "bzimage_bytes": bzimage_bytes,
    },
    "telemetry_summary": {
        "total_events": len(telemetry),
        "lifted_count": lifted_count,
        "fallback_count": fallback_count,
        "error_strict_count": error_count,
    },
    "telemetry": telemetry,
    "symbol_comparison": sym_comparison,
    "receipt_ok": receipt_ok,
    "receipt_summary": receipt_summary,
    "qemu_boot": {
        "qemu_sec": qemu_sec,
        "qemu_rc": qemu_rc,
        "timed_out": qemu_timed_out,
        "saw_linux_banner": saw_linux_banner,
        "saw_kernel_init_stage": saw_kernel_init,
        "boot_log_bytes": len(boot_out.encode("utf-8")),
    },
    "total_job_sec": round(time.time() - t_job_start, 2),
}

Path("/tmp/colab_cachyos_dropin_report.json").write_text(
    json.dumps(report, indent=2) + "\n", encoding="utf-8"
)
print(
    f"DONE lifted={lifted_count} fallback={fallback_count} errors={error_count} "
    f"built={len(built_items)}/{len(ALLOWLIST_ITEMS)} receipt_ok={receipt_ok} "
    f"banner={saw_linux_banner} init_stage={saw_kernel_init}",
    flush=True,
)
"""


def run_cmd(cmd: list[str], check: bool = True, timeout: int = 120, stream: bool = False) -> subprocess.CompletedProcess[str]:
    print("$", " ".join(cmd), flush=True)
    if stream:
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        lines: list[str] = []
        assert p.stdout is not None
        try:
            for line in p.stdout:
                sys.stdout.write(line)
                sys.stdout.flush()
                lines.append(line)
            rc = p.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()
            raise
        out = "".join(lines)
        r = subprocess.CompletedProcess(cmd, rc, out, "")
        if check and rc != 0:
            raise RuntimeError(f"Command failed ({rc}): {' '.join(cmd)}")
        return r
    r = subprocess.run(cmd, text=True, capture_output=True, timeout=timeout)
    if r.stdout:
        sys.stdout.write(r.stdout)
    if r.stderr:
        sys.stderr.write(r.stderr)
    if check and r.returncode != 0:
        raise RuntimeError(f"Command failed ({r.returncode}): {' '.join(cmd)}")
    return r


def parse_balance(usage_stdout: str) -> float | None:
    m = re.search(r"Current balance:\s*([0-9]+(?:\.[0-9]+)?)\s*compute units", usage_stdout)
    return float(m.group(1)) if m else None


def main() -> int:
    ap = argparse.ArgumentParser(description="Plain-CPU Colab CachyOS 6.12/cachy Kbuild drop-in + receipt test")
    ap.add_argument("--dry-run-bundle", action="store_true", help="Only build the upload tarball locally, do not start Colab")
    args = ap.parse_args()

    REPORTS_DIR.mkdir(parents=True, exist_ok=True)
    downloads = [
        ("/tmp/colab_cachyos_dropin_report.json", REPORTS_DIR / "colab_cachyos_dropin_report.json"),
        ("/tmp/colab_cachyos_dropin_boot.log", REPORTS_DIR / "colab_cachyos_dropin_boot.log"),
        ("/tmp/colab_cachyos_dropin_receipt.json", REPORTS_DIR / "colab_cachyos_dropin_receipt.json"),
        ("/tmp/colab_cachyos_dropin_receipt.md", REPORTS_DIR / "colab_cachyos_dropin_receipt.md"),
    ]
    report_dst = REPORTS_DIR / "colab_cachyos_dropin_report.json"

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        bundle = tdp / "zc_cachy_bundle.tar.gz"
        with tarfile.open(bundle, "w:gz") as tf:
            for rel in (
                "bin/zc-kbuild-cc",
                "bin/zc",
                "bin/zclang",
                "csrc/zcvid_silicon_dialect_gen.h",
                "csrc/zclang_rt.h",
                "csrc/zc_mmu_arena.h",
                "python/verify_farkas_cert.py",
            ):
                p = ZC_ROOT / rel
                if p.is_file():
                    tf.add(p, arcname=rel)
            stdlib_dir = ZC_ROOT / "stdlib"
            if stdlib_dir.is_dir():
                for p in stdlib_dir.rglob("*"):
                    if p.is_file() and "__pycache__" not in p.parts:
                        tf.add(p, arcname=p.relative_to(ZC_ROOT).as_posix())
            for p in (ZC_ROOT / "zclang").rglob("*"):
                if "__pycache__" in p.parts or p.suffix == ".pyc":
                    continue
                if p.is_file():
                    tf.add(p, arcname=p.relative_to(ZC_ROOT).as_posix())
        print(f"Created bundle {bundle.stat().st_size / 1024:.1f} KiB", flush=True)

        if args.dry_run_bundle:
            return 0

        bal_before_r = run_cmd([COLAB_BIN, "usage"], check=False, timeout=30)
        bal_before = parse_balance(bal_before_r.stdout or "")
        run_cmd([COLAB_BIN, "sessions"], check=False, timeout=30)

        t_wall_start = time.time()
        bal_after: float | None = None

        remote_py = tdp / "remote_cachyos_dropin.py"
        remote_py.write_text(REMOTE_SCRIPT, encoding="utf-8")

        started = False
        try:
            run_cmd([COLAB_BIN, "new", "-s", SESSION], timeout=240)
            started = True
            run_cmd([COLAB_BIN, "upload", "-s", SESSION, str(bundle), "/tmp/zc_cachy_bundle.tar.gz"], timeout=180)
            t_exec = time.time()
            run_cmd([COLAB_BIN, "exec", "-s", SESSION, "--timeout", "1800", "-f", str(remote_py)], timeout=1920, stream=True)
            print(f"Remote CachyOS drop-in job completed in {time.time() - t_exec:.1f}s", flush=True)
            for remote_path, local_path in downloads:
                run_cmd([COLAB_BIN, "download", "-s", SESSION, remote_path, str(local_path)], check=False, timeout=60)
        finally:
            if started:
                run_cmd([COLAB_BIN, "stop", "-s", SESSION], check=False, timeout=120)
            run_cmd([COLAB_BIN, "sessions"], check=False, timeout=30)
            bal_after_r = run_cmd([COLAB_BIN, "usage"], check=False, timeout=30)
            bal_after = parse_balance(bal_after_r.stdout or "")

    wall_sec = round(time.time() - t_wall_start, 2)
    if report_dst.is_file():
        data = json.loads(report_dst.read_text(encoding="utf-8"))
        spend = round(bal_before - bal_after, 4) if (bal_before is not None and bal_after is not None) else None
        data["colab_billing"] = {
            "session_name": SESSION,
            "accelerator": "CPU_ONLY",
            "balance_before": bal_before,
            "balance_after": bal_after,
            "compute_units_spent": spend,
            "wall_time_sec": wall_sec,
        }
        report_dst.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
        print(f"Annotated {report_dst} (wall={wall_sec}s, spend={spend} CU)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
