#!/usr/bin/env python3
"""Google Colab Plain-CPU Driver: Real torvalds/linux v6.12 Kbuild + ZC-in-vmlinux Proof.

Runs strictly on a PLAIN CPU Colab VM (NO GPU, NO TPU) and ALWAYS stops the session
in `finally:` so zero compute units are leaked.

Produces ONLY text/JSON artifacts in `projects/zc_os2/reports/`:
  - `colab_linux_dialect_report.json` (100% honest Kbuild-preprocessed Linux parse/dialect/lift audit)
  - `colab_linux_boot.log`            (real Linux v6.12 bzImage QEMU serial boot log with [ZC_IN_LINUX_VMLINUX_OK])
"""

from __future__ import annotations

import json
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path

COLAB_BIN = "/home/kylian/.local/bin/colab"
SESSION = "zc_linux_kbuild"
PROJ_DIR = Path(__file__).resolve().parent
ZC_ROOT = PROJ_DIR.parent.parent
REPORTS_DIR = PROJ_DIR / "reports"

ZC_LINUX_PROBE_SRC = """#[silicon_op(effects = "pure", laws = "assoc,comm", arch = "any", aara_pages = 0)]
fn zc_lk_mix_assoc(a: u32, b: u32) -> u32 {
    return a ^ b
}

#[silicon_op(effects = "pure", laws = "pure", arch = "any", aara_pages = 0)]
fn zc_lk_crc32_byte(acc: u32, b: u8) -> u32 {
    c: u32 := acc ^ (b as u32)
    for _k in 0..8 {
        if (c & 1u32) != 0u32 {
            c = (c >> 1u32) ^ 0xEDB88320u32
        } else {
            c = c >> 1u32
        }
    }
    return c
}

fn zc_lk_sum_squares(n: u32) -> u32 {
    s: u32 := 0u32
    for i in 1u32..n {
        s = s +% (i *% i)
    }
    return s
}

fn main() -> i32 {
    if zc_lk_mix_assoc(0x1234u32, 0x00FFu32) != 0x12CBu32 { return 1 }
    if zc_lk_sum_squares(6u32) != 55u32 { return 2 }
    return 0
}
"""

REMOTE_SCRIPT = r"""
import collections, json, os, re, shlex, shutil, subprocess, sys, tarfile, time
from pathlib import Path

def sh(cmd, cwd=None, check=True, timeout=600):
    print("+", cmd, flush=True)
    r = subprocess.run(cmd, shell=True, cwd=cwd, text=True, capture_output=True, timeout=timeout)
    if check and r.returncode != 0:
        print("STDOUT:", r.stdout[-2000:], flush=True)
        print("STDERR:", r.stderr[-2000:], flush=True)
        raise RuntimeError(f"cmd failed ({r.returncode}): {cmd}")
    return r

# 1. Extract uploaded ZC bundle
work = Path("/tmp/zc_linux_work")
if work.exists():
    shutil.rmtree(work)
work.mkdir(parents=True)
with tarfile.open("/tmp/zc_colab_bundle.tar.gz", "r:gz") as tf:
    tf.extractall(work)
sys.path.insert(0, str(work))

# 2. Ensure build dependencies & QEMU
sh("which bc bison flex qemu-system-x86_64 gcc make python3 || (apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq bc bison flex libelf-dev libssl-dev qemu-system-x86 gcc make git)")
nproc = os.cpu_count() or 2
print(f"Colab CPU cores: {nproc}", flush=True)

# 3. Shallow clone real upstream torvalds/linux v6.12
linux_dir = Path("/tmp/linux")
if not (linux_dir / "Makefile").is_file():
    if linux_dir.exists():
        shutil.rmtree(linux_dir)
    t_clone = time.time()
    sh("git clone --depth 1 --branch v6.12 https://github.com/torvalds/linux.git /tmp/linux", timeout=600)
    print(f"Cloned Linux v6.12 in {time.time()-t_clone:.1f}s", flush=True)

# 4. Configure minimal bootable x86-64 kernel with serial console + CRC32 + LZ4
t_cfg = time.time()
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
)
sh(f"./scripts/config {cfg_flags}", cwd=linux_dir)
sh("make olddefconfig", cwd=linux_dir)
# Build baseline bzImage and generate REAL Kbuild compile_commands.json
t_build = time.time()
sh(f"make -j{nproc} bzImage", cwd=linux_dir, timeout=900)
print(f"Built baseline Linux v6.12 bzImage in {time.time()-t_build:.1f}s", flush=True)
sh("python3 scripts/clang-tools/gen_compile_commands.py", cwd=linux_dir)

# 5. Experiment A: Real Kbuild-preprocessed Linux parse + Open Dialect audit
from zclang.c_lift_ast import CAsmStmt
from zclang.c_lift_parser import parse_c_source
from zclang.c_lift_flat import FlatLifter, _walk_stmts
from zclang.silicon_dialect import load_default_dialects

dialect = load_default_dialects()
cc_db = json.loads((linux_dir / "compile_commands.json").read_text())
prefixes = ("lib/", "mm/", "kernel/", "crypto/", "fs/", "init/")
candidates = []
seen = set()
for ent in cc_db:
    f = ent.get("file", "")
    if not f or f in seen:
        continue
    rel = os.path.relpath(f, str(linux_dir)) if os.path.isabs(f) else f
    if rel.startswith(prefixes) and rel.endswith(".c") and ".mod.c" not in rel:
        seen.add(f)
        candidates.append((rel, ent))
candidates.sort(key=lambda x: x[0])

# Prioritize key library primitives first, then cap at 120 real Kbuild units
priority = ["lib/crc32.c", "lib/rbtree.c", "lib/lz4/lz4_decompress.c", "lib/kfifo.c", "lib/string.c", "lib/bsearch.c", "lib/sort.c", "lib/hexdump.c"]
pri_set = [c for c in candidates if c[0] in priority]
rest = [c for c in candidates if c[0] not in priority]
sample_units = (pri_set + rest)[:40]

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
        if tok.startswith("-Wp,-MMD,") or tok.startswith("-Wp,-MD,") or tok == "-MMD" or tok == "-MD":
            continue
        if tok.startswith("-Wp,-MT,") or tok == "-MT" or tok == "-MF":
            if tok in ("-MT", "-MF"):
                skip_next = True
            continue
        if tok.startswith(("-fsanitize", "-fplugin", "-fdump", "-fzero-call-used-regs", "-mharden-sls", "-mindirect-branch", "-mfunction-return", "-ftrivial-auto-var-init", "-W", "-g")):
            continue
        out.append(tok)
    out.extend(["-E", "-P"])
    return out

parse_ok = 0
parse_fail = 0
total_pre_lines = 0
asm_counts = collections.Counter()
fail_cats = collections.Counter()
ok_examples = []
fail_examples = []
lift_trials = []
priority_set = set(priority)

t_audit = time.time()
for rel, ent in sample_units:
    pcmd = make_preproc_cmd(ent)
    cwd = ent.get("directory", str(linux_dir))
    pr = subprocess.run(pcmd, cwd=cwd, capture_output=True, text=True, timeout=30)
    if pr.returncode != 0:
        parse_fail += 1
        fail_cats["kbuild_preproc_error"] += 1
        if len(fail_examples) < 10:
            fail_examples.append({"file": rel, "stage": "preproc", "error": (pr.stderr or "").splitlines()[0][:140] if pr.stderr else "rc!=0"})
        continue
    pre_src = pr.stdout
    total_pre_lines += pre_src.count("\n") + 1
    try:
        unit = parse_c_source(pre_src, filename=rel)
        parse_ok += 1
        if len(ok_examples) < 20:
            ok_examples.append(rel)
        file_asm = 0
        for fn in unit.functions:
            if fn.body is None:
                continue
            for st in _walk_stmts(fn.body):
                if isinstance(st, CAsmStmt):
                    file_asm += 1
                    am = dialect.match_asm_template(st.template, is_volatile=st.is_volatile, is_goto=st.is_goto)
                    asm_counts[am.kind] += 1
        if rel in priority_set:
            lift_ok = False
            lift_err = ""
            zc_lines = 0
            rewrites = 0
            try:
                lifter = FlatLifter(unit)
                zc_src = lifter.lift()
                lift_ok = True
                zc_lines = len(zc_src.splitlines())
                rewrites = len(lifter.dialect_rewrites_used)
            except Exception as le:
                lift_err = str(le).splitlines()[0][:160]
            lift_trials.append({
                "file": rel, "parse_ok": True, "pre_lines": pre_src.count("\n") + 1,
                "asm_stmts": file_asm, "flat_lift_ok": lift_ok, "zc_lines": zc_lines,
                "dialect_rewrites": rewrites, "lift_err": lift_err,
            })
    except Exception as pe:
        parse_fail += 1
        msg = str(pe).splitlines()[0][:140]
        if "Expected" in msg:
            fail_cats["expected_token"] += 1
        elif "Unexpected" in msg:
            fail_cats["unexpected_token"] += 1
        elif "recursion" in msg.lower():
            fail_cats["recursion_limit"] += 1
        else:
            fail_cats[msg[:48]] += 1
        if len(fail_examples) < 10:
            fail_examples.append({"file": rel, "stage": "parse", "error": msg})
        if rel in priority_set:
            lift_trials.append({"file": rel, "parse_ok": False, "pre_lines": pre_src.count("\n") + 1, "flat_lift_ok": False, "lift_err": msg})

audit_sec = round(time.time() - t_audit, 2)
print(f"Kbuild parse audit: {parse_ok}/{len(sample_units)} OK ({total_pre_lines} preproc lines) in {audit_sec}s; asm={dict(asm_counts)}", flush=True)
print("FAIL_CATS:", dict(fail_cats.most_common(10)), flush=True)
for fe in fail_examples[:6]:
    print("  FAIL:", fe, flush=True)
for lt in lift_trials[:8]:
    print("  LIFT:", lt, flush=True)
# Save snippet around the first parse failure so exact Linux v6.12 header construct is visible
first_fail_ctx = ""
if fail_examples and fail_examples[0].get("stage") == "parse":
    ff_rel = fail_examples[0]["file"]
    ff_err = fail_examples[0]["error"]
    m_ln = re.search(r":(\d+):(\d+):", ff_err)
    ent0 = next((e for r, e in sample_units if r == ff_rel), None)
    if ent0 and m_ln:
        pr0 = subprocess.run(make_preproc_cmd(ent0), cwd=ent0.get("directory", str(linux_dir)), capture_output=True, text=True, timeout=30)
        lines0 = pr0.stdout.splitlines()
        ln_i = int(m_ln.group(1))
        lo = max(0, ln_i - 5); hi = min(len(lines0), ln_i + 4)
        first_fail_ctx = "\n".join(f"{k+1}: {lines0[k]}" for k in range(lo, hi))
        print(f"FIRST_FAIL_CONTEXT ({ff_rel}:{ln_i}):\n{first_fail_ctx}", flush=True)

# Persist Experiment A report immediately before building Experiment B
pre_report = {
    "linux_tag": "v6.12",
    "colab_cpus": nproc,
    "compile_commands_total": len(cc_db),
    "sampled_kbuild_units": len(sample_units),
    "kbuild_preproc_total_lines": total_pre_lines,
    "parse_ok": parse_ok,
    "parse_fail": parse_fail,
    "parse_ok_pct": round(100.0 * parse_ok / max(1, len(sample_units)), 2),
    "audit_elapsed_sec": audit_sec,
    "asm_stmts_classified": dict(asm_counts),
    "fail_categories": dict(fail_cats.most_common(10)),
    "ok_examples": ok_examples,
    "fail_examples": fail_examples,
    "first_fail_context": first_fail_ctx,
    "priority_lift_trials": lift_trials,
}
Path("/tmp/colab_linux_dialect_report.json").write_text(json.dumps(pre_report, indent=2))

# 6. Experiment B: Link REAL ZC-compiled module + Lean 4 validator DIRECTLY inside Linux vmlinux & boot QEMU!
init_dir = linux_dir / "init"
shutil.copy2(work / "csrc" / "zcvid_silicon_dialect_gen.h", init_dir / "zcvid_silicon_dialect_gen.h")
shutil.copy2(work / "zc_linux_probe_gen.c", init_dir / "zc_linux_probe_gen.c")

# Under Linux Kbuild `-nostdinc`, provide forwarding stddef.h/stdint.h mapped to <linux/types.h>
(init_dir / "stddef.h").write_text("#include <linux/stddef.h>\n#include <linux/types.h>\n", encoding="utf-8")
(init_dir / "stdint.h").write_text(
    '''#ifndef ZC_KBUILD_STDINT_SHIM_H
#define ZC_KBUILD_STDINT_SHIM_H
#include <linux/types.h>
#ifndef UINT8_C
#  define UINT8_C(x)  ((uint8_t)(x))
#  define UINT16_C(x) ((uint16_t)(x))
#  define UINT32_C(x) (x##U)
#  define UINT64_C(x) (x##ULL)
#  define INT32_C(x)  (x)
#  define INT64_C(x)  (x##LL)
#endif
typedef u8  uint8_t;
typedef u16 uint16_t;
typedef u32 uint32_t;
typedef u64 uint64_t;
typedef s8  int8_t;
typedef s16 int16_t;
typedef s32 int32_t;
typedef s64 int64_t;
#endif
''',
    encoding="utf-8",
)

(init_dir / "zclang_rt.h").write_text(
    '''/* Freestanding Linux-kernel shim for ZC-compiled C11 output (zero libc, zero malloc) */
#ifndef ZCLANG_RT_LINUX_KBUILD_H
#define ZCLANG_RT_LINUX_KBUILD_H
#include <linux/types.h>
#include <linux/string.h>
#include <linux/limits.h>
#include "stdint.h"
typedef struct ZcRegionStack { uint8_t *base; size_t cap; size_t used; } ZcRegionStack;
#ifndef ZC_RT_LIKELY
#  define ZC_RT_LIKELY(x)   __builtin_expect(!!(x), 1)
#  define ZC_RT_UNLIKELY(x) __builtin_expect(!!(x), 0)
#endif
#endif
''',
    encoding="utf-8",
)

(init_dir / "zc_linux_probe_kbuild.c").write_text(
    '''#include <linux/kernel.h>
#include <linux/types.h>
#include "zcvid_silicon_dialect_gen.h"

#ifdef noinline
#  undef noinline
#endif
#ifdef always_inline
#  undef always_inline
#endif
#define main zc_probe_unused_main
int zc_probe_unused_main(void);
#include "zc_linux_probe_gen.c"
#undef main

void zc_linux_kernel_selftest(void);

void zc_linux_kernel_selftest(void)
{
    ZcSiliconOpDesc d;
    const char *msg = "ZC-OS-2.0";
    uint32_t crc = UINT32_C(0xFFFFFFFF);
    uint32_t mix = zc_fn_zc_lk_mix_assoc(UINT32_C(0x1234), UINT32_C(0x00FF));
    uint32_t sq  = zc_fn_zc_lk_sum_squares(UINT32_C(6));
    int i, vr, dr;

    for (i = 0; msg[i] != '\\0'; ++i)
        crc = zc_fn_zc_lk_crc32_byte(crc, (uint8_t)msg[i]);
    crc = ~crc;

    d.magic = ZC_SILICON_MAGIC;
    d.version = ZC_SILICON_VERSION;
    d.op_id = UINT32_C(3001);
    d.arch_id = ZC_ARCH_X86_64;
    d.effect_mask = ZC_EFF_PURE;
    d.law_mask = ZC_SLAW_PURE | ZC_SLAW_ASSOC | ZC_SLAW_COMM;
    d.reads_bytes = UINT32_C(1);
    d.writes_bytes = UINT32_C(0);
    d.aara_pages = UINT32_C(0);
    d.priv_required = UINT32_C(0);
    d.flags = UINT32_C(0);
    d.seal = zc_silicon_op_seal(&d);

    vr = zc_silicon_op_validate(&d, ZC_EFF_PURE, UINT32_C(4));
    dr = zc_silicon_frame_disjoint(UINT32_C(0), UINT32_C(64), UINT32_C(64), UINT32_C(64));

    if (vr == 0 && dr == 1 && mix == UINT32_C(0x12CB) && sq == UINT32_C(55)) {
        pr_info("[ZC_IN_LINUX_VMLINUX_OK] lean_seal=0x%08x valid=%d disj=%d mix=0x%x sum_sq=%u crc32=0x%08x\\n",
                d.seal, vr, dr, mix, sq, crc);
    } else {
        pr_err("[ZC_IN_LINUX_VMLINUX_FAIL] valid=%d disj=%d mix=0x%x sum_sq=%u\\n",
               vr, dr, mix, sq);
    }
}
''',
    encoding="utf-8",
)

# Patch init/Makefile cleanly (idempotent)
mk_p = init_dir / "Makefile"
mk_txt = mk_p.read_text()
if "zc_linux_probe_kbuild.o" not in mk_txt:
    mk_txt += (
        "\nobj-y += zc_linux_probe_kbuild.o\n"
        "CFLAGS_zc_linux_probe_kbuild.o := -Wno-declaration-after-statement "
        "-Wno-unused-function -Wno-missing-prototypes -Wno-missing-declarations -Wno-unused-variable "
        "-Wno-unused-label -I$(srctree)/init\n"
    )
    mk_p.write_text(mk_txt)

# Patch init/main.c cleanly right after `pr_notice("%s", linux_banner);`
main_p = init_dir / "main.c"
main_txt = main_p.read_text()
if "zc_linux_kernel_selftest();" not in main_txt:
    target = 'pr_notice("%s", linux_banner);'
    assert target in main_txt, "linux_banner call not found in init/main.c"
    main_txt = main_txt.replace(
        target,
        target + "\n\t{ extern void zc_linux_kernel_selftest(void); zc_linux_kernel_selftest(); }",
        1,
    )
    main_p.write_text(main_txt)

sh(f"make -j{nproc} bzImage", cwd=linux_dir, timeout=900)
bz = linux_dir / "arch" / "x86" / "boot" / "bzImage"
assert bz.is_file(), "bzImage missing after ZC link!"

# 7. Boot REAL Linux v6.12 bzImage containing ZC code in QEMU!
boot_log = Path("/tmp/colab_linux_boot.log")
q_cmd = [
    "qemu-system-x86_64", "-kernel", str(bz), "-m", "256M",
    "-nographic", "-no-reboot",
    "-append", "console=ttyS0 earlyprintk=serial panic=-1",
]
qp = subprocess.Popen(q_cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
try:
    out, _ = qp.communicate(timeout=18)
except subprocess.TimeoutExpired:
    qp.kill()
    out, _ = qp.communicate()
boot_log.write_text(out or "")
has_banner = "Linux version 6.12" in (out or "")
has_zc_ok = "[ZC_IN_LINUX_VMLINUX_OK]" in (out or "")
print(f"QEMU Linux boot: banner={has_banner}, zc_ok={has_zc_ok}", flush=True)
for ln in (out or "").splitlines():
    if "Linux version" in ln or "ZC_IN_LINUX" in ln:
        print("  BOOT>", ln, flush=True)

report = {
    "linux_tag": "v6.12",
    "colab_cpus": nproc,
    "compile_commands_total": len(cc_db),
    "sampled_kbuild_units": len(sample_units),
    "kbuild_preproc_total_lines": total_pre_lines,
    "parse_ok": parse_ok,
    "parse_fail": parse_fail,
    "parse_ok_pct": round(100.0 * parse_ok / max(1, len(sample_units)), 2),
    "audit_elapsed_sec": audit_sec,
    "asm_stmts_classified": dict(asm_counts),
    "fail_categories": dict(fail_cats.most_common(10)),
    "ok_examples": ok_examples,
    "fail_examples": fail_examples,
    "first_fail_context": first_fail_ctx,
    "priority_lift_trials": lift_trials,
    "vmlinux_bzimage_bytes": bz.stat().st_size,
    "qemu_boot_has_linux_banner": has_banner,
    "qemu_boot_has_zc_ok": has_zc_ok,
    "qemu_zc_line": next((ln for ln in (out or "").splitlines() if "ZC_IN_LINUX" in ln), ""),
}
Path("/tmp/colab_linux_dialect_report.json").write_text(json.dumps(report, indent=2))
print("REPORT_WRITTEN_OK", flush=True)
"""


def run_cmd(cmd: list[str], *, check: bool = True, timeout: int = 1200) -> subprocess.CompletedProcess[str]:
    print("+", " ".join(cmd), flush=True)
    r = subprocess.run(cmd, text=True, capture_output=True, timeout=timeout)
    if r.stdout:
        print(r.stdout[-8000:], flush=True)
    if r.stderr and r.returncode != 0:
        print("STDERR:", r.stderr[-2000:], flush=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"Command failed ({r.returncode}): {' '.join(cmd)}")
    return r


def main() -> int:
    REPORTS_DIR.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        # 1. Compile canonical ZC Linux probe locally first
        probe_zc = tdp / "zc_linux_probe.zc"
        probe_c = tdp / "zc_linux_probe_gen.c"
        probe_zc.write_text(ZC_LINUX_PROBE_SRC, encoding="utf-8")
        run_cmd([sys.executable, str(ZC_ROOT / "bin" / "zc"), "fmt", "--check", str(probe_zc)])
        run_cmd([sys.executable, str(ZC_ROOT / "bin" / "zc"), "--strict-syntax", "--emit-c", str(probe_c), str(probe_zc)])

        # 2. Pack minimal tarball of upgraded zclang + generated probe + Lean header
        bundle = tdp / "zc_colab_bundle.tar.gz"
        with tarfile.open(bundle, "w:gz") as tf:
            tf.add(probe_c, arcname="zc_linux_probe_gen.c")
            tf.add(ZC_ROOT / "csrc" / "zcvid_silicon_dialect_gen.h", arcname="csrc/zcvid_silicon_dialect_gen.h")
            for p in (ZC_ROOT / "zclang").rglob("*"):
                if "__pycache__" in p.parts or p.suffix == ".pyc":
                    continue
                if p.is_file():
                    tf.add(p, arcname=p.relative_to(ZC_ROOT).as_posix())

        remote_py = tdp / "remote_job.py"
        remote_py.write_text(REMOTE_SCRIPT, encoding="utf-8")

        # 3. Create PLAIN CPU Colab session (NO GPU / NO TPU!)
        started = False
        try:
            run_cmd([COLAB_BIN, "new", "-s", SESSION], timeout=180)
            started = True
            run_cmd([COLAB_BIN, "upload", "-s", SESSION, str(bundle), "/tmp/zc_colab_bundle.tar.gz"], timeout=180)
            t0 = time.time()
            run_cmd([COLAB_BIN, "exec", "-s", SESSION, "--timeout", "900", "-f", str(remote_py)], timeout=1200)
            print(f"Remote Linux Kbuild + ZC-in-vmlinux completed in {time.time()-t0:.1f}s", flush=True)
            run_cmd([COLAB_BIN, "download", "-s", SESSION, "/tmp/colab_linux_dialect_report.json", str(REPORTS_DIR / "colab_linux_dialect_report.json")], timeout=60)
            run_cmd([COLAB_BIN, "download", "-s", SESSION, "/tmp/colab_linux_boot.log", str(REPORTS_DIR / "colab_linux_boot.log")], timeout=60)
        finally:
            if started:
                run_cmd([COLAB_BIN, "stop", "-s", SESSION], check=False, timeout=120)
            run_cmd([COLAB_BIN, "sessions"], check=False, timeout=30)
            run_cmd([COLAB_BIN, "usage"], check=False, timeout=30)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
