#!/usr/bin/env python3
"""Google Colab Plain-CPU Driver: Direct Parse & Lift Audit of CachyOS/linux (6.12/cachy).

Runs strictly on a PLAIN CPU Colab VM (NO GPU, NO TPU) and ALWAYS stops the session
in `finally:` so zero compute units can leak even on failure or exception.

Produces ONLY a small JSON report in `projects/zc_linux_turbo/reports/`:
  - `colab_cachyos_612_report.json`
NEVER overwrites `colab_zc_linux_report.json` and NEVER downloads binaries.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path

COLAB_BIN = "/home/kylian/.local/bin/colab"
SESSION = "zc_parse_cachyos"
PROJ_DIR = Path(__file__).resolve().parent
ZC_ROOT = PROJ_DIR.parent.parent
REPORTS_DIR = PROJ_DIR / "reports"
TORVALDS_REPORT_PATH = REPORTS_DIR / "colab_zc_linux_report.json"

REMOTE_SCRIPT = r"""
import collections, concurrent.futures, json, os, shlex, shutil, signal, subprocess, sys, tarfile, time
from pathlib import Path

def sh(cmd, cwd=None, check=True, timeout=900):
    print("+", cmd, flush=True)
    r = subprocess.run(cmd, shell=True, cwd=cwd, text=True, capture_output=True, timeout=timeout)
    if check and r.returncode != 0:
        print("STDOUT:", r.stdout[-2500:], flush=True)
        print("STDERR:", r.stderr[-2500:], flush=True)
        raise RuntimeError(f"cmd failed ({r.returncode}): {cmd}")
    return r

t_job_start = time.time()

# 1. Extract uploaded ZC bundle
work = Path("/tmp/zc_cachyos_work")
if work.exists():
    shutil.rmtree(work)
work.mkdir(parents=True)
with tarfile.open("/tmp/zc_cachyos_bundle.tar.gz", "r:gz") as tf:
    if hasattr(tarfile, "data_filter"):
        tf.extractall(work, filter="data")
    else:
        tf.extractall(work)
sys.path.insert(0, str(work))

# 2. Ensure build deps
sh("which bc bison flex gcc make python3 || (apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq bc bison flex libelf-dev libssl-dev gcc make git)", timeout=240)
nproc = os.cpu_count() or 2
gcc_ver = sh("gcc --version | head -n 1").stdout.strip()
cpu_model = sh("lscpu | awk -F: '/Model name/{print $2; exit}' || grep -m1 'model name' /proc/cpuinfo").stdout.strip()
print(f"Colab CPU: {nproc} cores | {cpu_model} | {gcc_ver}", flush=True)

# 3. Shallow clone real CachyOS/linux branch 6.12/cachy
linux_dir = Path("/tmp/linux_cachyos")
if not (linux_dir / "Makefile").is_file():
    if linux_dir.exists():
        shutil.rmtree(linux_dir)
    t_clone = time.time()
    sh("GIT_HTTP_LOW_SPEED_LIMIT=1024 GIT_HTTP_LOW_SPEED_TIME=30 git clone --depth 1 --branch 6.12/cachy https://github.com/CachyOS/linux.git /tmp/linux_cachyos", timeout=360)
    print(f"Cloned CachyOS/linux 6.12/cachy in {time.time()-t_clone:.1f}s", flush=True)
else:
    print("Reusing cached /tmp/linux_cachyos", flush=True)

cachyos_sha = sh("git rev-parse HEAD", cwd=linux_dir).stdout.strip()
cachyos_last_subject = sh("git log -1 --pretty=%s", cwd=linux_dir).stdout.strip()
has_bore_file = (linux_dir / "kernel" / "sched" / "bore.c").is_file()
print(f"CachyOS SHA={cachyos_sha} | bore.c={has_bore_file} | {cachyos_last_subject}", flush=True)

# 4. Configure tinyconfig + CachyOS Kconfig toggles
sh("make tinyconfig", cwd=linux_dir)
cfg_flags = (
    "--enable CONFIG_64BIT "
    "--enable CONFIG_PRINTK "
    "--enable CONFIG_TTY "
    "--enable CONFIG_SERIAL_8250 "
    "--enable CONFIG_SERIAL_8250_CONSOLE "
    "--enable CONFIG_EARLY_PRINTK "
    "--enable CONFIG_LZ4_DECOMPRESS "
    "--enable CONFIG_CRC32 "
    "--enable CONFIG_DEBUG_INFO_NONE "
    "--disable CONFIG_WERROR "
    "--disable CONFIG_CC_OPTIMIZE_FOR_SIZE "
    "--enable CONFIG_CC_OPTIMIZE_FOR_PERFORMANCE_O3 "
    "--enable CONFIG_SCHED_BORE "
    "--enable CONFIG_CACHY "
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
    print(f"CachyOS tinyconfig workaround (absent Kconfig defaults in mm/vmscan.c): {extra_kcflags}", flush=True)

interesting_kconfigs = [
    "CONFIG_64BIT",
    "CONFIG_LOCALVERSION",
    "CONFIG_CC_OPTIMIZE_FOR_PERFORMANCE_O3",
    "CONFIG_CC_OPTIMIZE_FOR_PERFORMANCE",
    "CONFIG_CC_OPTIMIZE_FOR_SIZE",
    "CONFIG_SCHED_BORE",
    "CONFIG_CACHY",
    "CONFIG_SCHED_CLASS_EXT",
    "CONFIG_X86_64",
    "CONFIG_LZ4_DECOMPRESS",
    "CONFIG_CRC32",
    "CONFIG_ANON_MIN_RATIO",
    "CONFIG_CLEAN_LOW_RATIO",
    "CONFIG_CLEAN_MIN_RATIO",
]
kconfig_status = {}
for k in interesting_kconfigs:
    m_line = next((ln.strip() for ln in dot_cfg.splitlines() if ln.startswith(f"{k}=") or ln.startswith(f"# {k} is not set")), "absent")
    kconfig_status[k] = m_line
print("Kconfig status:", json.dumps(kconfig_status), flush=True)

t_build = time.time()
sh(f"make -j{nproc}{kcflags_arg} bzImage", cwd=linux_dir, timeout=900)
build_sec = round(time.time() - t_build, 2)
bz = linux_dir / "arch" / "x86" / "boot" / "bzImage"
bz_bytes = bz.stat().st_size if bz.is_file() else 0
print(f"Built CachyOS 6.12/cachy bzImage ({bz_bytes} B) in {build_sec}s", flush=True)
sh("python3 scripts/clang-tools/gen_compile_commands.py", cwd=linux_dir)

# ==============================================================================
# Build Unit Lists
# ==============================================================================
cc_db = json.loads((linux_dir / "compile_commands.json").read_text())
prefixes = ("lib/", "mm/", "kernel/", "crypto/", "fs/", "init/")
candidates = []
seen = set()
sched_units = []
seen_sched = set()
for ent in cc_db:
    f = ent.get("file", "")
    if not f:
        continue
    rel = os.path.relpath(f, str(linux_dir)) if os.path.isabs(f) else f
    if rel.startswith("kernel/sched/") and rel.endswith(".c") and ".mod.c" not in rel and rel not in seen_sched:
        seen_sched.add(rel)
        sched_units.append((rel, ent))
    if f in seen:
        continue
    if rel.startswith(prefixes) and rel.endswith(".c") and ".mod.c" not in rel:
        seen.add(f)
        candidates.append((rel, ent))
candidates.sort(key=lambda x: x[0])
sched_units.sort(key=lambda x: x[0])

priority_base = [
    "lib/crc32.c", "lib/rbtree.c", "lib/lz4/lz4_decompress.c", "lib/kfifo.c",
    "lib/string.c", "lib/bsearch.c", "lib/sort.c", "lib/hexdump.c",
]
pri_7 = [
    "lib/bsearch.c", "lib/crc32.c", "lib/hexdump.c", "lib/kfifo.c",
    "lib/rbtree.c", "lib/sort.c", "lib/string.c",
]
orig_10_fails = [
    "fs/d_path.c", "fs/exec.c", "fs/fcntl.c", "fs/file.c", "fs/fsopen.c",
    "fs/ioctl.c", "fs/namei.c", "fs/namespace.c", "fs/open.c", "fs/pipe.c",
]

pri_set = [c for c in candidates if c[0] in priority_base]
rest = [c for c in candidates if c[0] not in priority_base]
ordered_base = pri_set + rest
baseline_40 = ordered_base[:40]
baseline_40_rels = {r for r, _ in baseline_40}

extra_pool = [c for c in rest if c[0] not in baseline_40_rels]
by_dir = collections.defaultdict(list)
for rel, ent in extra_pool:
    by_dir[rel.split("/", 1)[0]].append((rel, ent))

extra_40 = []
target_dirs = ["lib", "kernel", "mm", "fs", "crypto", "init"]
idx_by_dir = {d: 0 for d in target_dirs}
while len(extra_40) < 40:
    progressed = False
    for d in target_dirs:
        arr = by_dir.get(d, [])
        i = idx_by_dir[d]
        if i < len(arr):
            extra_40.append(arr[i])
            idx_by_dir[d] = i + 1
            progressed = True
            if len(extra_40) >= 40:
                break
    if not progressed:
        break

sample_80 = baseline_40 + extra_40
dir_breakdown = collections.Counter(r.split("/", 1)[0] for r, _ in sample_80)
print(f"Audit 1 sample: {len(sample_80)} units | dirs={dict(dir_breakdown)} | compile_commands={len(cc_db)}", flush=True)
print(f"Audit 2 sched units ({len(sched_units)}): {[r for r, _ in sched_units]}", flush=True)

def make_preproc_cmd(ent):
    args = shlex.split(ent["command"]) if "command" in ent else list(ent.get("arguments", []))
    out = []
    skip_next = False
    for tok in args:
        if skip_next:
            skip_next = False
            continue
        if tok in ("-c", "-pipe", "-Werror"):
            continue
        if tok == "-o":
            skip_next = True
            continue
        if tok.startswith("-Wp,-MMD,") or tok.startswith("-Wp,-MD,") or tok in ("-MMD", "-MD"):
            continue
        if tok.startswith("-Wp,-MT,") or tok in ("-MT", "-MF"):
            if tok in ("-MT", "-MF"):
                skip_next = True
            continue
        if tok.startswith(("-fsanitize", "-fplugin", "-fdump", "-fzero-call-used-regs", "-mharden-sls", "-mindirect-branch", "-mfunction-return", "-ftrivial-auto-var-init", "-W", "-g")):
            continue
        out.append(tok)
    out.extend(["-E", "-P"])
    return out

def audit_one_unit(item):
    rel, ent, is_base40, do_lift = item
    sys.path.insert(0, str(work))
    from zclang.c_lift_ast import CAsmStmt
    from zclang.c_lift_parser import parse_c_source
    from zclang.c_lift_flat import FlatLifter, _walk_stmts
    from zclang.silicon_dialect import load_default_dialects

    dialect = load_default_dialects()
    pcmd = make_preproc_cmd(ent)
    cwd = ent.get("directory", str(linux_dir))
    res = {
        "file": rel,
        "is_baseline_40": is_base40,
        "parse_ok": False,
        "error_stage": "",
        "error": "",
        "pre_lines": 0,
        "asm_total": 0,
        "asm_counts": {},
        "func_sections": 0,
        "global_sections": 0,
        "section_names": {},
        "lift": None,
    }
    try:
        pr = subprocess.run(pcmd, cwd=cwd, capture_output=True, text=True, timeout=60)
    except Exception as e:
        res["error_stage"] = "preproc_exc"
        res["error"] = str(e)[:220]
        return res
    if pr.returncode != 0:
        res["error_stage"] = "preproc"
        res["error"] = (pr.stderr or "").strip().splitlines()[-1][:220] if pr.stderr else f"rc={pr.returncode}"
        return res
    src = pr.stdout
    res["pre_lines"] = src.count("\n") + 1
    def _parse_alarm_handler(_signum, _frame):
        raise TimeoutError("parse_c_source exceeded 90s timeout")
    old_parse_handler = signal.signal(signal.SIGALRM, _parse_alarm_handler)
    signal.alarm(90)
    try:
        unit = parse_c_source(src, filename=rel)
        signal.alarm(0)
    except Exception as e:
        signal.alarm(0)
        res["error_stage"] = "parse_timeout" if isinstance(e, TimeoutError) else "parse"
        res["error"] = str(e).splitlines()[0][:220]
        return res
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old_parse_handler)
    res["parse_ok"] = True

    asm_counts = collections.Counter()
    sec_names = collections.Counter()
    f_secs = 0
    g_secs = 0
    for fn in getattr(unit, "functions", []):
        fs = getattr(fn, "link_section", "") or ""
        if fs:
            f_secs += 1
            sec_names[fs] += 1
        if getattr(fn, "body", None) is not None:
            for st in _walk_stmts(fn.body):
                if isinstance(st, CAsmStmt):
                    am = dialect.match_asm_template(st.template, is_volatile=st.is_volatile, is_goto=st.is_goto)
                    asm_counts[am.kind] += 1
    for gv in getattr(unit, "globals", []):
        gs = getattr(gv, "link_section", "") or ""
        if gs:
            g_secs += 1
            sec_names[gs] += 1
    for st in getattr(unit, "top_asms", []):
        am = dialect.match_asm_template(st.template, is_volatile=st.is_volatile, is_goto=st.is_goto)
        asm_counts[am.kind] += 1

    res["asm_total"] = sum(asm_counts.values())
    res["asm_counts"] = dict(asm_counts)
    res["func_sections"] = f_secs
    res["global_sections"] = g_secs
    res["section_names"] = dict(sec_names)

    if do_lift and rel != "kernel/sched/bore.c" and rel.startswith("kernel/sched/") and res["pre_lines"] > 25000:
        res["lift_skipped_reason"] = f"skipped_unity_or_large_sched_unit_pre_lines={res['pre_lines']}"
        do_lift = False

    if do_lift:
        lift_info = {
            "file": rel,
            "parse_ok": True,
            "pre_lines": res["pre_lines"],
            "asm_stmts": res["asm_total"],
            "asm_kinds": dict(asm_counts),
            "flat_lift_ok": False,
            "zc_lines": 0,
            "dialect_rewrites": 0,
            "extern_symbols_bound_count": 0,
            "link_sections_preserved_count": 0,
            "lift_err": "",
            "zc_fmt_ok": False,
            "zc_compile_ok": False,
            "zc_compile_err": "",
            "zc_emitted_c_lines": 0,
        }
        def _alarm_handler(_signum, _frame):
            raise TimeoutError("FlatLifter exceeded 60s timeout")
        old_handler = signal.signal(signal.SIGALRM, _alarm_handler)
        signal.alarm(60)
        try:
            lifter = FlatLifter(unit, extern_mode="abi")
            zc_src = lifter.lift()
            signal.alarm(0)
            lift_info["flat_lift_ok"] = True
            lift_info["zc_lines"] = len(zc_src.splitlines())
            lift_info["dialect_rewrites"] = len(lifter.dialect_rewrites_used)
            ext_b = getattr(lifter, "extern_symbols_bound", []) or []
            ls_p = getattr(lifter, "link_sections_preserved", {}) or {}
            lift_info["extern_symbols_bound_count"] = len(ext_b)
            lift_info["link_sections_preserved_count"] = len(ls_p)
            lifted_dir = Path("/tmp/zc_cachyos_lifted")
            lifted_dir.mkdir(parents=True, exist_ok=True)
            stem = rel.replace("/", "_").replace(".c", "")
            zc_path = lifted_dir / f"{stem}.zc"
            c_path = lifted_dir / f"{stem}_gen.c"
            zc_path.write_text(zc_src, encoding="utf-8")

            fr = subprocess.run(
                [sys.executable, str(work / "bin" / "zc"), "fmt", "--check", str(zc_path)],
                cwd=str(work), capture_output=True, text=True, timeout=60,
            )
            lift_info["zc_fmt_ok"] = (fr.returncode == 0)

            cr = subprocess.run(
                [sys.executable, str(work / "bin" / "zc"), "--strict-syntax", "--emit-lib", "--emit-c", str(c_path), str(zc_path)],
                cwd=str(work), capture_output=True, text=True, timeout=60,
            )
            if cr.returncode == 0 and c_path.is_file():
                lift_info["zc_compile_ok"] = True
                lift_info["zc_emitted_c_lines"] = len(c_path.read_text(encoding="utf-8").splitlines())
            else:
                raw_err = (cr.stderr or cr.stdout or "rc!=0").strip()
                err_txt = [ln.strip() for ln in raw_err.splitlines() if ln.strip()]
                lift_info["zc_compile_err"] = (err_txt[-1] if err_txt else "rc!=0")[:260]
        except Exception as le:
            signal.alarm(0)
            lift_info["lift_err"] = str(le).splitlines()[0][:220]
        finally:
            signal.alarm(0)
            signal.signal(signal.SIGALRM, old_handler)
        res["lift"] = lift_info
    return res

def summarize_subset(rows):
    p_ok = sum(1 for r in rows if r["parse_ok"])
    p_fail = len(rows) - p_ok
    asm_tot = collections.Counter()
    sec_tot = collections.Counter()
    f_sec = 0
    g_sec = 0
    lines = 0
    fails = []
    for r in rows:
        lines += r["pre_lines"]
        for k, v in r["asm_counts"].items():
            asm_tot[k] += v
        for k, v in r["section_names"].items():
            sec_tot[k] += v
        f_sec += r["func_sections"]
        g_sec += r["global_sections"]
        if not r["parse_ok"] and len(fails) < 20:
            fails.append({"file": r["file"], "stage": r["error_stage"], "error": r["error"]})
    total_asm = sum(asm_tot.values())
    opaque = asm_tot.get("opaque_asm", 0) + asm_tot.get("opaque_asm_goto", 0)
    return {
        "units": len(rows),
        "parse_ok": p_ok,
        "parse_fail": p_fail,
        "parse_ok_pct": round(100.0 * p_ok / max(1, len(rows)), 2),
        "preproc_total_lines": lines,
        "asm_total": total_asm,
        "asm_stmts_classified": dict(asm_tot),
        "opaque_asm_total": opaque,
        "opaque_asm_pct": round(100.0 * opaque / max(1, total_asm), 2),
        "link_sections_functions": f_sec,
        "link_sections_globals": g_sec,
        "link_sections_total": f_sec + g_sec,
        "link_sections_unique": len(sec_tot),
        "link_sections_top15": dict(sec_tot.most_common(15)),
        "fail_examples": fails,
    }

# Run Audit 1 (80 units + priority_lib7)
work_items = [(rel, ent, rel in baseline_40_rels, rel in set(pri_7)) for rel, ent in sample_80]
t_a1 = time.time()
unit_results = []
with concurrent.futures.ProcessPoolExecutor(max_workers=max(1, min(nproc, 4))) as ex:
    for r in ex.map(audit_one_unit, work_items):
        unit_results.append(r)
        tag = "OK" if r["parse_ok"] else f"FAIL({r['error_stage']})"
        extra_s = ""
        if r["lift"] is not None:
            li = r["lift"]
            extra_s = f" | lift={li['flat_lift_ok']} fmt={li['zc_fmt_ok']} zc_cc={li['zc_compile_ok']}"
        print(f"  [A1] {r['file']:<32} {tag:<12} lines={r['pre_lines']:>6} asm={r['asm_total']:>4}{extra_s}", flush=True)
a1_sec = round(time.time() - t_a1, 2)

base40_rows = [r for r in unit_results if r["is_baseline_40"]]
orig_10_status = {
    r["file"]: {"parse_ok": r["parse_ok"], "error": r["error"]}
    for r in unit_results if r["file"] in set(orig_10_fails)
}
lib7_trials = []
for rel in pri_7:
    r = next((x for x in unit_results if x["file"] == rel), None)
    if r and r["lift"] is not None:
        lib7_trials.append(r["lift"])
    elif r:
        lib7_trials.append({"file": rel, "parse_ok": r["parse_ok"], "flat_lift_ok": False, "lift_err": r["error"], "zc_fmt_ok": False, "zc_compile_ok": False})

# Checkpoint Audit 1 immediately before starting Audit 2
_checkpoint = {
    "status": "audit1_complete",
    "repo": "https://github.com/CachyOS/linux.git",
    "branch": "6.12/cachy",
    "commit_sha": cachyos_sha,
    "last_commit_subject": cachyos_last_subject,
    "has_bore_c_file": has_bore_file,
    "kconfig_status": kconfig_status,
    "tinyconfig_kcflags_workaround": extra_kcflags,
    "colab_cpus": nproc,
    "cpu_model": cpu_model,
    "gcc_version": gcc_ver,
    "build_sec": build_sec,
    "bzimage_bytes": bz_bytes,
    "compile_commands_total": len(cc_db),
    "audit1_elapsed_sec": a1_sec,
    "dir_breakdown_80": dict(dir_breakdown),
    "baseline_40": summarize_subset(base40_rows),
    "expanded_80": summarize_subset(unit_results),
    "orig_10_syscall_define_files": orig_10_status,
    "orig_10_fixed_count": sum(1 for v in orig_10_status.values() if v["parse_ok"]),
    "priority_lib7_abi_lift": lib7_trials,
    "priority_lib7_flat_lift_ok_count": sum(1 for x in lib7_trials if x.get("flat_lift_ok")),
    "priority_lib7_fmt_ok_count": sum(1 for x in lib7_trials if x.get("zc_fmt_ok")),
    "priority_lib7_zc_compile_ok_count": sum(1 for x in lib7_trials if x.get("zc_compile_ok")),
}
Path("/tmp/colab_cachyos_612_report.json").write_text(json.dumps(_checkpoint, indent=2), encoding="utf-8")
print("AUDIT1_CHECKPOINT_WRITTEN", flush=True)

# Run Audit 2 (all kernel/sched/*.c in compile_commands.json; lift bore.c or small <=25k-line sched units)
bore_in_cc = any(r == "kernel/sched/bore.c" for r, _ in sched_units)
lift_sched_target = "kernel/sched/bore.c" if bore_in_cc else "small_sched_units_le_25k"
sched_items = [(rel, ent, False, (rel == "kernel/sched/bore.c") if bore_in_cc else True) for rel, ent in sched_units]
t_a2 = time.time()
sched_results = []
with concurrent.futures.ProcessPoolExecutor(max_workers=max(1, min(nproc, 4))) as ex:
    for r in ex.map(audit_one_unit, sched_items):
        sched_results.append(r)
        tag = "OK" if r["parse_ok"] else f"FAIL({r['error_stage']})"
        extra_s = ""
        if r["lift"] is not None:
            li = r["lift"]
            extra_s = f" | lift={li['flat_lift_ok']} fmt={li['zc_fmt_ok']} zc_cc={li['zc_compile_ok']}"
        elif r.get("lift_skipped_reason"):
            extra_s = f" | {r['lift_skipped_reason']}"
        print(f"  [A2] {r['file']:<36} {tag:<12} lines={r['pre_lines']:>6} asm={r['asm_total']:>4}{extra_s}", flush=True)
a2_sec = round(time.time() - t_a2, 2)

# Check if bore.c is unity-included from build_policy.c or fair.c
bore_refs = sh("grep -rn 'bore\\.c' kernel/sched/ || true", cwd=linux_dir, check=False).stdout.strip().splitlines()

report = {
    "repo": "https://github.com/CachyOS/linux.git",
    "branch": "6.12/cachy",
    "commit_sha": cachyos_sha,
    "last_commit_subject": cachyos_last_subject,
    "has_bore_c_file": has_bore_file,
    "bore_in_compile_commands": bore_in_cc,
    "bore_refs": bore_refs[:10],
    "kconfig_status": kconfig_status,
    "tinyconfig_kcflags_workaround": extra_kcflags,
    "colab_cpus": nproc,
    "cpu_model": cpu_model,
    "gcc_version": gcc_ver,
    "build_sec": build_sec,
    "bzimage_bytes": bz_bytes,
    "compile_commands_total": len(cc_db),
    "total_remote_sec": round(time.time() - t_job_start, 2),
    "audit1_elapsed_sec": a1_sec,
    "dir_breakdown_80": dict(dir_breakdown),
    "baseline_40": summarize_subset(base40_rows),
    "expanded_80": summarize_subset(unit_results),
    "orig_10_syscall_define_files": orig_10_status,
    "orig_10_fixed_count": sum(1 for v in orig_10_status.values() if v["parse_ok"]),
    "priority_lib7_abi_lift": lib7_trials,
    "priority_lib7_flat_lift_ok_count": sum(1 for x in lib7_trials if x.get("flat_lift_ok")),
    "priority_lib7_fmt_ok_count": sum(1 for x in lib7_trials if x.get("zc_fmt_ok")),
    "priority_lib7_zc_compile_ok_count": sum(1 for x in lib7_trials if x.get("zc_compile_ok")),
    "audit2_elapsed_sec": a2_sec,
    "audit2_lift_target": lift_sched_target,
    "kernel_sched_summary": summarize_subset(sched_results),
    "kernel_sched_units": sched_results,
}

print("CACHYOS BASELINE-40:", json.dumps(report["baseline_40"]), flush=True)
print("CACHYOS EXPANDED-80:", json.dumps(report["expanded_80"]), flush=True)
print("CACHYOS LIB7 COUNTS:", report["priority_lib7_flat_lift_ok_count"], report["priority_lib7_fmt_ok_count"], report["priority_lib7_zc_compile_ok_count"], flush=True)
for lt in lib7_trials:
    print("  LIB7:", json.dumps(lt), flush=True)
print("CACHYOS SCHED SUMMARY:", json.dumps(report["kernel_sched_summary"]), flush=True)

Path("/tmp/colab_cachyos_612_report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
print("CACHYOS_REPORT_WRITTEN_OK", flush=True)
"""


def run_cmd(cmd: list[str], *, check: bool = True, timeout: int = 1800, stream: bool = False) -> subprocess.CompletedProcess[str]:
    print("+", " ".join(cmd), flush=True)
    if stream:
        r = subprocess.run(cmd, text=True, timeout=timeout)
    else:
        r = subprocess.run(cmd, text=True, capture_output=True, timeout=timeout)
        if r.stdout:
            print(r.stdout[-12000:], flush=True)
        if r.stderr and r.returncode != 0:
            print("STDERR:", r.stderr[-3000:], flush=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"Command failed ({r.returncode}): {' '.join(cmd)}")
    return r


def parse_balance(usage_stdout: str) -> float | None:
    m = re.search(r"Current balance:\s*([0-9]+(?:\.[0-9]+)?)\s*compute units", usage_stdout)
    return float(m.group(1)) if m else None


def main() -> int:
    REPORTS_DIR.mkdir(parents=True, exist_ok=True)
    report_dst = REPORTS_DIR / "colab_cachyos_612_report.json"

    bal_before_r = run_cmd([COLAB_BIN, "usage"], check=False, timeout=30)
    bal_before = parse_balance(bal_before_r.stdout or "")
    run_cmd([COLAB_BIN, "sessions"], check=False, timeout=30)

    t_wall_start = time.time()
    bal_after: float | None = None

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        bundle = tdp / "zc_cachyos_bundle.tar.gz"
        with tarfile.open(bundle, "w:gz") as tf:
            for rel in ("csrc/zcvid_silicon_dialect_gen.h", "csrc/zclang_rt.h", "csrc/zc_mmu_arena.h", "python/verify_farkas_cert.py", "bin/zc"):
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

        remote_py = tdp / "remote_cachyos.py"
        remote_py.write_text(REMOTE_SCRIPT, encoding="utf-8")

        started = False
        try:
            run_cmd([COLAB_BIN, "new", "-s", SESSION], timeout=240)
            started = True
            run_cmd([COLAB_BIN, "upload", "-s", SESSION, str(bundle), "/tmp/zc_cachyos_bundle.tar.gz"], timeout=180)
            t_exec = time.time()
            run_cmd([COLAB_BIN, "exec", "-s", SESSION, "--timeout", "1200", "-f", str(remote_py)], timeout=1320, stream=True)
            print(f"Remote CachyOS job completed in {time.time() - t_exec:.1f}s", flush=True)
            run_cmd([COLAB_BIN, "download", "-s", SESSION, "/tmp/colab_cachyos_612_report.json", str(report_dst)], timeout=60)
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
        if TORVALDS_REPORT_PATH.is_file():
            tv = json.loads(TORVALDS_REPORT_PATH.read_text(encoding="utf-8"))
            tv_pa = tv.get("part_a", {})
            tv_e80 = tv_pa.get("expanded_80", {})
            c_e80 = data.get("expanded_80", {})
            data["comparison_vs_torvalds_v612"] = {
                "torvalds_report": str(TORVALDS_REPORT_PATH.relative_to(ZC_ROOT)),
                "torvalds_build_sec": tv.get("baseline_build_sec"),
                "cachyos_build_sec": data.get("build_sec"),
                "torvalds_parse_ok": tv_e80.get("parse_ok"),
                "cachyos_parse_ok": c_e80.get("parse_ok"),
                "torvalds_preproc_lines": tv_e80.get("preproc_total_lines"),
                "cachyos_preproc_lines": c_e80.get("preproc_total_lines"),
                "torvalds_opaque_asm_pct": tv_e80.get("opaque_asm_pct"),
                "cachyos_opaque_asm_pct": c_e80.get("opaque_asm_pct"),
                "torvalds_link_sections_total": tv_e80.get("link_sections_total"),
                "cachyos_link_sections_total": c_e80.get("link_sections_total"),
                "torvalds_lib7_flat_lift_ok": tv_pa.get("priority_lib7_flat_lift_ok_count"),
                "cachyos_lib7_flat_lift_ok": data.get("priority_lib7_flat_lift_ok_count"),
                "torvalds_lib7_zc_compile_ok": tv_pa.get("priority_lib7_zc_compile_ok_count"),
                "cachyos_lib7_zc_compile_ok": data.get("priority_lib7_zc_compile_ok_count"),
            }
        report_dst.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
        print(f"Annotated {report_dst} (wall={wall_sec}s, spend={spend} CU)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
