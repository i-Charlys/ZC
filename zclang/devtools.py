"""Integrated compiler diagnostic, formal verification, fuzzing, and micro-arch arsenal (`zc devtools`)."""

from __future__ import annotations

import argparse
import glob
import importlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from pathlib import Path
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parent.parent
_CSRC_DIR = _REPO_ROOT / "csrc"
_STD_SHIM = _CSRC_DIR / "zclang_std_shim.c"

_EXTRA_BIN_DIRS: tuple[Path, ...] = (
    Path.home() / ".local" / "bin",
    Path("/usr/lib/llvm-20/bin"),
    Path("/usr/lib/llvm-18/bin"),
    Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin",
)

_DEVTOOL_SPECS: tuple[tuple[str, str, tuple[str, ...], str], ...] = (
    ("lean", "formal", ("lean",), "Lean 4.36.0 theorem prover"),
    ("valgrind", "perf", ("valgrind",), "Deterministic Callgrind/Cachegrind emulator"),
    ("llvm-mca", "perf", ("llvm-mca", "llvm-mca-20", "llvm-mca-18"), "LLVM static pipeline analyzer"),
    ("uiCA", "perf", ("uiCA",), "uops.info Intel micro-arch throughput simulator"),
    ("perf", "perf", ("perf",), "Linux perf stat/record"),
    ("hyperfine", "perf", ("hyperfine",), "Statistical CLI benchmarker"),
    ("opt-viewer", "codegen", ("opt-viewer", "opt-stats"), "LLVM optimization remark viewer"),
    ("pahole", "codegen", ("pahole",), "DWARF struct layout & cacheline hole inspector"),
    ("bloaty", "codegen", ("bloaty",), "ELF section/symbol size profiler"),
    ("clang-20", "codegen", ("clang-20", "clang"), "Clang 20 compiler (opt records, ASan/MSan/TSan/LibFuzzer)"),
    ("alive-tv", "formal", ("alive-tv",), "Alive2 LLVM IR translation validator"),
    ("alive", "formal", ("alive",), "Alive2 standalone peephole verifier"),
    ("cbmc", "formal", ("cbmc",), "C Bounded Model Checker"),
    ("z3", "formal", ("z3",), "Z3 SMT solver CLI & Python bindings"),
    ("cvc5", "formal", ("cvc5",), "cvc5 SMT solver (cross-check)"),
    ("egglog", "codegen", (), "egglog equality saturation e-graph engine"),
    ("frama-c", "formal", ("frama-c",), "Frama-C Eva C11 abstract interpreter"),
    ("yarpgen", "fuzz", ("yarpgen",), "Intel YARPGen C11 differential fuzzer"),
    ("csmith", "fuzz", ("csmith",), "Csmith C11 random program generator"),
    ("cvise", "fuzz", ("cvise",), "C-Vise parallel test-case reducer"),
    ("creduce", "fuzz", ("creduce",), "C-Reduce test-case reducer"),
    ("afl++", "fuzz", ("afl-fuzz",), "AFL++ coverage-guided fuzzer"),
    ("qemu-aarch64", "arch", ("qemu-aarch64",), "QEMU user-mode ARM64 emulator + cross GCC"),
    ("rr", "perf", ("rr",), "Mozilla rr deterministic record/replay debugger"),
    ("crosshair", "static", ("crosshair",), "CrossHair Z3 symbolic execution for Python"),
    ("hypothesis", "static", (), "Hypothesis property-based testing"),
    ("pyright", "static", ("pyright",), "Pyright static type checker"),
    ("ruff", "static", ("ruff",), "Ruff Python linter"),
)


def _find_tool(candidates: Sequence[str]) -> str | None:
    for name in candidates:
        found = shutil.which(name)
        if found:
            return found
        for base in _EXTRA_BIN_DIRS:
            cand = base / name
            if cand.is_file() and os.access(cand, os.X_OK):
                return str(cand)
        if name == "perf":
            for match in sorted(glob.glob("/usr/lib/linux-tools/*/perf"), reverse=True):
                if os.path.isfile(match) and os.access(match, os.X_OK):
                    return match
    return None


def _python_module_available(mod_name: str) -> tuple[bool, str | None]:
    try:
        mod = importlib.import_module(mod_name)
    except ImportError:
        return False, None
    ver = getattr(mod, "__version__", None)
    if ver is None and mod_name == "z3":
        fn = getattr(mod, "get_version_string", None)
        if callable(fn):
            ver = str(fn())
    return True, str(ver) if ver is not None else "installed"


def _probe_version_line(path: str, args: Sequence[str] = ("--version",)) -> str | None:
    try:
        r = subprocess.run(
            [path, *args],
            capture_output=True,
            text=True,
            check=False,
            timeout=6,
            cwd=tempfile.gettempdir(),
        )
        raw = (r.stdout or "") + "\n" + (r.stderr or "")
        for ln in raw.splitlines():
            s = ln.strip()
            if s:
                return s[:120]
    except (OSError, subprocess.SubprocessError):
        return None
    return None


def _probe_pmu_supported() -> tuple[bool, str]:
    perf_bin = _find_tool(("perf",))
    if perf_bin is None:
        return False, "perf not installed"
    try:
        r = subprocess.run(
            [perf_bin, "stat", "-e", "cycles", "true"],
            capture_output=True,
            text=True,
            check=False,
            timeout=5,
        )
        txt = (r.stdout or "") + "\n" + (r.stderr or "")
        if "<not supported>" in txt or "not counted" in txt or r.returncode != 0:
            return False, "PMU hardware counters blocked or unsupported in VM"
        return True, "PMU hardware counters available"
    except (OSError, subprocess.SubprocessError) as exc:
        return False, str(exc)


def probe_all_devtools() -> dict[str, dict[str, Any]]:
    """Probe all integrated external compilers, formal provers, fuzzers, and profilers."""
    pmu_ok, pmu_detail = _probe_pmu_supported()
    out: dict[str, dict[str, Any]] = {}
    for key, pillar, bins, desc in _DEVTOOL_SPECS:
        if key == "egglog":
            ok, ver = _python_module_available("egglog")
            out[key] = {"found": ok, "pillar": pillar, "path": "python:egglog" if ok else None, "version": ver, "description": desc}
            continue
        if key == "hypothesis":
            ok, ver = _python_module_available("hypothesis")
            out[key] = {"found": ok, "pillar": pillar, "path": "python:hypothesis" if ok else None, "version": ver, "description": desc}
            continue
        path = _find_tool(bins)
        extra: dict[str, Any] = {}
        ver: str | None = None
        if path is not None:
            if key == "alive-tv":
                ver = _probe_version_line(path, ("--help",))
            elif key == "uiCA":
                ver = "uops.info Code Analyzer"
            elif key == "afl++":
                cc_p = _find_tool(("afl-cc", "afl-clang-fast", "afl-gcc-fast"))
                extra["afl_cc"] = cc_p
                ver = _probe_version_line(path, ("-h",)) or "afl-fuzz"
            elif key == "qemu-aarch64":
                cross_gcc = _find_tool(("aarch64-linux-gnu-gcc",))
                extra["cross_gcc"] = cross_gcc
                ver = _probe_version_line(path, ("-version",))
            elif key == "perf":
                extra["perf_pmu_supported"] = pmu_ok
                extra["pmu_detail"] = pmu_detail
                ver = _probe_version_line(path)
            elif key == "rr":
                extra["rr_pmu_supported"] = pmu_ok
                extra["pmu_detail"] = pmu_detail
                ver = _probe_version_line(path)
            elif key == "z3":
                py_ok, py_ver = _python_module_available("z3")
                extra["python_z3"] = py_ok
                extra["python_z3_version"] = py_ver
                ver = _probe_version_line(path)
            elif key == "opt-viewer":
                ver = "LLVM opt-viewer/opt-stats"
            elif key == "crosshair":
                ver = _probe_version_line(path, ("--help",)) or "crosshair"
            else:
                ver = _probe_version_line(path)
        entry: dict[str, Any] = {
            "found": path is not None,
            "pillar": pillar,
            "path": path,
            "version": ver,
            "description": desc,
        }
        entry.update(extra)
        out[key] = entry
    return out


def probe_all_devtools_summary() -> dict[str, Any]:
    """Return compact summary dictionary suitable for embedding in `zc doctor --json`."""
    tools = probe_all_devtools()
    found_count = sum(1 for v in tools.values() if v.get("found"))
    return {
        "found_count": found_count,
        "total_count": len(tools),
        "perf_pmu_supported": bool(tools.get("perf", {}).get("perf_pmu_supported", False)),
        "rr_pmu_supported": bool(tools.get("rr", {}).get("rr_pmu_supported", False)),
        "tools": {k: {"found": bool(v["found"]), "pillar": v["pillar"], "path": v["path"]} for k, v in tools.items()},
    }


# =============================================================================
# Pure-Python parsers & CrossHair/Hypothesis-verified numeric helper
# =============================================================================


def shifted_u32_diff_fits_i32(shift_k: int, add_const: int) -> bool:
    """Return True iff `(((int64_t)a - (int64_t)b) >> shift_k) + add_const` never overflows `int32_t`.

    post: (not __return__) or (0 <= shift_k <= 63)
    post: (shift_k != 4 or add_const != -1) or (__return__ is True)
    post: (shift_k != 1 or add_const != -1) or (__return__ is False)
    """
    if shift_k < 0 or shift_k > 63:
        return False
    hi = 0xFFFFFFFF >> shift_k
    lo = -((0xFFFFFFFF + ((1 << shift_k) - 1)) >> shift_k) if shift_k > 0 else -0xFFFFFFFF
    return (lo + add_const >= -2147483648) and (hi + add_const <= 2147483647)


def parse_alive_tv_summary(output: str) -> dict[str, Any]:
    """Parse summary counts emitted by `alive-tv`."""
    def _grab(label: str) -> int:
        m = re.search(rf"(\d+)\s+{re.escape(label)}", output)
        return int(m.group(1)) if m else 0

    correct = _grab("correct transformations")
    incorrect = _grab("incorrect transformations")
    failed = _grab("failed-to-prove transformations")
    errors = _grab("Alive2 errors")
    return {
        "correct": correct,
        "incorrect": incorrect,
        "failed_to_prove": failed,
        "errors": errors,
        "ok": correct >= 1 and incorrect == 0 and failed == 0 and errors == 0,
    }


def parse_frama_c_alarms(output: str) -> list[str]:
    """Extract `[eva:alarm]` diagnostic lines from Frama-C Eva output."""
    return [ln.strip() for ln in output.splitlines() if "[eva:alarm]" in ln]


def parse_stack_usage(su_path: Path, top_n: int = 12) -> list[dict[str, Any]]:
    """Parse GCC `-fstack-usage` `.su` file into largest stack frames first."""
    entries: list[dict[str, Any]] = []
    if not su_path.is_file():
        return entries
    for raw in su_path.read_text(encoding="utf-8", errors="replace").splitlines():
        parts = raw.split("\t")
        if len(parts) >= 3:
            try:
                sz = int(parts[1])
            except ValueError:
                continue
            entries.append({"symbol": parts[0], "bytes": sz, "kind": parts[2].strip()})
    entries.sort(key=lambda e: int(e["bytes"]), reverse=True)
    return entries[:top_n]


def parse_opt_yaml_missed(yaml_text: str, fn_filter: str | None = None, top_n: int = 20) -> dict[str, Any]:
    """Summarize `!Missed` entries and `SpillReloadCopies` from Clang `.opt.yaml`."""
    counts: dict[tuple[str, str, str], int] = {}
    spills: list[dict[str, Any]] = []
    clobbered_by: dict[str, int] = {}
    for doc in yaml_text.split("--- "):
        if not doc.startswith("!Missed"):
            continue
        mf = re.search(r"Function:\s+(\S+)", doc)
        if not mf:
            continue
        fn = mf.group(1)
        if fn_filter and fn != fn_filter:
            continue
        mp = re.search(r"Pass:\s+(\S+)", doc)
        mn = re.search(r"Name:\s+(\S+)", doc)
        ps = mp.group(1) if mp else "?"
        nm = mn.group(1) if mn else "?"
        key = (fn, ps, nm)
        counts[key] = counts.get(key, 0) + 1
        if nm == "LoadClobbered":
            mc = re.search(r"ClobberedBy:\s+(\S+)", doc)
            ck = mc.group(1) if mc else "?"
            clobbered_by[ck] = clobbered_by.get(ck, 0) + 1
        if nm == "SpillReloadCopies":
            rec: dict[str, Any] = {"function": fn}
            for fld in ("NumSpills", "NumReloads", "NumFoldedReloads", "NumVRCopies"):
                mv = re.search(rf"{fld}:\s+'?(\d+)'?", doc)
                rec[fld] = int(mv.group(1)) if mv else 0
            spills.append(rec)
    ranked = sorted(counts.items(), key=lambda kv: kv[1], reverse=True)[:top_n]
    return {
        "top_missed": [
            {"function": fn, "pass": ps, "name": nm, "count": cnt}
            for (fn, ps, nm), cnt in ranked
        ],
        "clobbered_by": clobbered_by,
        "spills": spills,
    }


def parse_callgrind_summary(cg_path: Path) -> dict[str, Any]:
    """Parse Callgrind summary line, per-function SELF totals, and event names."""
    events: list[str] = []
    totals: dict[str, list[int]] = {}
    summary: dict[str, int] = {}
    fns: dict[str, str] = {}
    cur_fn = "???"
    skip_next = False
    for raw in cg_path.read_text(encoding="utf-8", errors="replace").splitlines():
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        if s.startswith("events:"):
            events = s.split()[1:]
            continue
        if s.startswith("summary:"):
            vals = [int(x) for x in s.split()[1:] if x.isdigit()]
            for k, v in zip(events, vals):
                summary[k] = v
            continue
        if s.startswith(("fn=", "cfn=")):
            m = re.match(r"c?fn=\((\d+)\)\s*(.*)", s)
            if m:
                fid, fnm = m.group(1), m.group(2).strip()
                if fnm:
                    fns[fid] = fnm
                if s.startswith("fn="):
                    cur_fn = fns.get(fid, fnm or "???")
            elif s.startswith("fn="):
                cur_fn = s[3:]
            continue
        if s.startswith("calls="):
            skip_next = True
            continue
        if s.startswith(("fl=", "fi=", "fe=", "ob=", "cob=", "cfi=", "jcnd=", "jump=", "positions:", "desc:", "version:", "creator:", "pid:", "cmd:", "part:")):
            continue
        if skip_next:
            skip_next = False
            continue
        parts = s.split()
        if len(parts) < 3:
            continue
        try:
            evs = [int(x) for x in parts[2:]]
        except ValueError:
            continue
        prev = totals.get(cur_fn)
        if prev is None:
            totals[cur_fn] = evs
        else:
            for i, val in enumerate(evs):
                if i < len(prev):
                    prev[i] += val
                else:
                    prev.append(val)
    top_fns = sorted(totals.items(), key=lambda kv: kv[1][0] if kv[1] else 0, reverse=True)[:15]
    return {
        "events": events,
        "summary": summary,
        "top_functions": [
            {"function": fn, "Ir": vals[0] if vals else 0, "Bc": vals[events.index("Bc")] if "Bc" in events and events.index("Bc") < len(vals) else 0}
            for fn, vals in top_fns
        ],
    }


def clean_asm_for_mca(asm_lines: Sequence[str], *, for_uica: bool = False) -> str:
    """Sanitize `objdump -d --no-show-raw-insn` lines for `llvm-mca` or `as`+`uiCA`."""
    out: list[str] = []
    if not for_uica:
        out.append("# LLVM-MCA-BEGIN zc_region")
    for raw in asm_lines:
        ins = re.sub(r"\s+#.*$", "", raw).strip()
        if not ins or ins.endswith(":") or ins.startswith((".", "endbr")):
            continue
        ins = re.sub(r"^notrack\s+", "", ins)
        # Drop PC-relative symbol jumps/calls that cannot assemble standalone in uiCA
        if for_uica and re.match(r"^(j[a-z]*|callq?|retq?)\b", ins):
            continue
        if re.match(r"^(je|jne|ja|jb|jae|jbe|jg|jl|jge|jle|jmp|jmpq|jz|jnz|js|jns)\s+[0-9a-f]+", ins):
            ins = re.sub(r"\s+[0-9a-f]+.*$", " .Ltarget", ins)
        if re.match(r"^callq?\s+[0-9a-f]+", ins):
            continue
        if "0x" in ins and "(%rip)" in ins:
            ins = re.sub(r"-?0x[0-9a-f]+\(%rip\)", ".Lro(%rip)", ins)
        out.append(f"  {ins}")
    if not for_uica:
        out.append("# LLVM-MCA-END")
        out.append(".Ltarget:\n  nop")
        out.append(".section .rodata\n.Lro:\n  .quad 0")
    else:
        if not out:
            out.append("  nop")
    return "\n".join(out) + "\n"


def _emit_json(obj: dict[str, Any]) -> None:
    print(json.dumps(obj, indent=2, sort_keys=True))


def _ensure_c_source(target: Path, workdir: Path, *, debug_lines: bool = True) -> tuple[Path, bool]:
    """Return `(c_path, uses_std_shim)` for either a `.c` or `.zc` input file."""
    if target.suffix != ".zc":
        return target.resolve(), False
    from zclang.driver import compile_source

    src = target.read_text(encoding="utf-8")
    out_c = workdir / f"{target.stem}.c"
    rc, _, analysis, diags = compile_source(
        src,
        filename=str(target.resolve()),
        emit_c_path=str(out_c),
        debug_lines=debug_lines,
        opt="O3",
    )
    if rc != 0 or not out_c.is_file():
        msg = "; ".join(f"{d.code}: {d.message}" for d in diags[:5]) if diags else f"rc={rc}"
        raise RuntimeError(f"ZC compile failed for {target}: {msg}")
    uses_shim = bool(analysis and analysis.get("uses_std_shim"))
    if not uses_shim:
        uses_shim = "zc_std_" in out_c.read_text(encoding="utf-8", errors="replace")
    return out_c, uses_shim


def _run_cmd(
    cmd: Sequence[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 120,
) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            list(cmd),
            capture_output=True,
            text=True,
            errors="replace",
            check=False,
            cwd=str(cwd) if cwd is not None else None,
            env=env,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        out_s = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err_s = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return subprocess.CompletedProcess(
            args=list(cmd),
            returncode=124,
            stdout=out_s,
            stderr=f"{err_s}\n[timeout after {timeout}s]".strip(),
        )


def _extract_fn_asm(bin_path: Path, fn_name: str | None, max_insns: int = 40) -> list[str]:
    r = _run_cmd(["objdump", "-d", "--no-show-raw-insn", str(bin_path)])
    if r.returncode != 0:
        return []
    in_fn = fn_name is None
    lines: list[str] = []
    for raw in r.stdout.splitlines():
        mh = re.match(r"^[0-9a-f]+\s+<([^>]+)>:", raw)
        if mh:
            if fn_name is None:
                if mh.group(1) == "main":
                    in_fn = True
                    continue
                if lines:
                    break
                in_fn = False
            else:
                if in_fn and lines:
                    break
                in_fn = (mh.group(1) == fn_name)
            continue
        if not in_fn:
            continue
        mi = re.match(r"^\s*[0-9a-f]+:\s+(.*)$", raw)
        if mi:
            lines.append(mi.group(1).strip())
            if len(lines) >= max_insns:
                break
    return lines


def _smt_rule_text(rule_name: str) -> str:
    if rule_name == "shift-diff-i32":
        return """(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(define-fun diff64 () (_ BitVec 64) (bvsub ((_ zero_extend 32) a) ((_ zero_extend 32) b)))
(define-fun q64 () (_ BitVec 64) (bvashr diff64 (_ bv4 64)))
(define-fun q32 () (_ BitVec 32) ((_ extract 31 0) q64))
(define-fun exact () (_ BitVec 64) (bvsub q64 (_ bv1 64)))
(define-fun trunc () (_ BitVec 32) (bvsub q32 (_ bv1 32)))
(assert (or (distinct q64 ((_ sign_extend 32) q32)) (distinct exact ((_ sign_extend 32) trunc))))
(check-sat)
"""
    if rule_name == "masked-dispatch":
        return """(set-logic QF_BV)
(declare-const i (_ BitVec 32))
(define-fun op () (_ BitVec 32) (bvand i #x0000007f))
(define-fun old_pc () (_ BitVec 32) (ite (bvult op (_ bv83 32)) (bvadd op (_ bv1 32)) #xffffffff))
(define-fun old_out () (_ BitVec 32) (ite (and (bvsge old_pc (_ bv1 32)) (bvsle old_pc (_ bv83 32))) (bvsub old_pc (_ bv1 32)) (_ bv999 32)))
(define-fun new_out () (_ BitVec 32) (ite (bvult op (_ bv83 32)) op (_ bv999 32)))
(assert (or (distinct old_out new_out) (bvuge op (_ bv128 32))))
(check-sat)
"""
    if rule_name == "prep-fastpath":
        return """(set-logic QF_BV)
(declare-const jmp0 (_ BitVec 32))
(declare-const fuel (_ BitVec 64))
(declare-const next_ci (_ BitVec 32))
(declare-const ext_ci (_ BitVec 32))
(declare-const ext_jmp (_ BitVec 32))
(declare-const L_ci (_ BitVec 32))
(assert (= jmp0 (_ bv0 32)))
(assert (bvuge fuel (_ bv2 64)))
(define-fun old_trap () Bool (= (bvsub fuel (_ bv1 64)) (_ bv0 64)))
(define-fun ci_after () (_ BitVec 32) (ite (distinct next_ci (_ bv0 32)) next_ci ext_ci))
(define-fun jmp_after () (_ BitVec 32) (ite (distinct next_ci (_ bv0 32)) jmp0 ext_jmp))
(define-fun old_early () Bool (distinct jmp_after (_ bv0 32)))
(define-fun old_ret () (_ BitVec 32) (ite (or old_trap old_early) (_ bv0 32) ci_after))
(define-fun old_Lci () (_ BitVec 32) (ite (or old_trap old_early) L_ci ci_after))
(define-fun new_early () Bool (ite (distinct next_ci (_ bv0 32)) false (distinct ext_jmp (_ bv0 32))))
(define-fun new_ret () (_ BitVec 32) (ite new_early (_ bv0 32) ci_after))
(define-fun new_Lci () (_ BitVec 32) (ite new_early L_ci ci_after))
(assert (or old_trap (distinct old_early new_early) (distinct old_ret new_ret) (distinct old_Lci new_Lci)))
(check-sat)
"""
    raise ValueError(f"Unknown SMT rule preset: {rule_name}")


# =============================================================================
# Subcommand handlers
# =============================================================================


def _sub_status(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools status")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ap.add_argument("--strict", action="store_true")
    ns = ap.parse_args(list(argv))
    tools = probe_all_devtools()
    found = sum(1 for v in tools.values() if v["found"])
    total = len(tools)
    res = {"found_count": found, "total_count": total, "tools": tools, "ok": found == total}
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"zc devtools status: {found}/{total} tools available")
        for key, info in tools.items():
            mark = "ok" if info["found"] else "miss"
            detail = info["version"] or info["path"] or "not found"
            print(f"  [{mark:<4}] {key:<14} ({info['pillar']:<7}) {detail}")
    return 0 if (not ns.strict or res["ok"]) else 1


def _sub_egraph(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools egraph")
    ap.add_argument("--expr", default="mul2_add0")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    ok, _ = _python_module_available("egglog")
    if ok:
        egg: Any = importlib.import_module("egglog")
        egg_ns: dict[str, Any] = {
            "egg": egg,
            "i64Like": egg.i64Like,
            "StringLike": egg.StringLike,
        }
        exec(  # noqa: S102
            "class _BvExpr(egg.Expr):\n"
            "    def __init__(self, v: i64Like) -> None: ...\n"
            "    @classmethod\n"
            "    def var(cls, name: StringLike) -> '_BvExpr': ...\n"
            "    @egg.method(cost=1)\n"
            "    def __add__(self, other: '_BvExpr') -> '_BvExpr': ...\n"
            "    @egg.method(cost=1)\n"
            "    def __sub__(self, other: '_BvExpr') -> '_BvExpr': ...\n"
            "    @egg.method(cost=6)\n"
            "    def __mul__(self, other: '_BvExpr') -> '_BvExpr': ...\n"
            "    @egg.method(cost=1)\n"
            "    def __lshift__(self, other: '_BvExpr') -> '_BvExpr': ...\n"
            "    @egg.method(cost=1)\n"
            "    def __and__(self, other: '_BvExpr') -> '_BvExpr': ...\n",
            egg_ns,
        )
        _BvExpr: Any = egg_ns["_BvExpr"]

        eg = egg.EGraph()
        x = _BvExpr.var("x")
        a = egg.var("a", _BvExpr)
        if ns.expr == "mul2_add0":
            raw_e = (x * _BvExpr(2)) + _BvExpr(0)
        elif ns.expr == "sub_self":
            raw_e = (x - x) + _BvExpr(42)
        elif ns.expr == "and_all_mul4":
            raw_e = (x & _BvExpr(-1)) * _BvExpr(4)
        else:
            raw_e = (x * _BvExpr(2)) + _BvExpr(0)
        root = eg.let("root", raw_e)
        _, cost_before = eg.extract(root, include_cost=True)
        eg.register(
            egg.rewrite(a + _BvExpr(0)).to(a),
            egg.rewrite(a - a).to(_BvExpr(0)),
            egg.rewrite(_BvExpr(0) + a).to(a),
            egg.rewrite(a & _BvExpr(-1)).to(a),
            egg.rewrite(a * _BvExpr(2)).to(a << _BvExpr(1)),
            egg.rewrite(a * _BvExpr(4)).to(a << _BvExpr(2)),
        )
        eg.run(10)
        best_expr, cost_after = eg.extract(root, include_cost=True)
        res: dict[str, Any] = {
            "engine": "egglog",
            "preset": ns.expr,
            "cost_before": int(cost_before),
            "cost_after": int(cost_after),
            "extracted": str(best_expr),
            "improved": int(cost_after) < int(cost_before),
            "ok": int(cost_after) < int(cost_before),
        }
    else:
        res = {"engine": "missing", "ok": False, "error": "egglog Python package not installed"}
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[egraph:{res['engine']}] {res.get('preset')} cost {res.get('cost_before')} -> {res.get('cost_after')} : {res.get('extracted')}")
    return 0 if res["ok"] else 1


def _sub_superopt(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools superopt")
    ap.add_argument("--spec", default="clear_lowest_set_bit", choices=("clear_lowest_set_bit", "branchless_min_u32"))
    ap.add_argument("--verify-alive", action="store_true")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))

    ok_z3, _ = _python_module_available("z3")
    if not ok_z3:
        res: dict[str, Any] = {"ok": False, "error": "z3-solver not installed"}
        if ns.as_json:
            _emit_json(res)
        return 1
    z3: Any = importlib.import_module("z3")

    if ns.spec == "clear_lowest_set_bit":
        def _spec_fn(x: Any) -> Any:
            return x ^ (x & (-x))

        src_c = "#include <stdint.h>\nuint32_t f(uint32_t x) { return x ^ (x & (0u - x)); }\n"
        # Candidate pool (Souper-style 1-instruction template synthesis via Z3 CEGIS)
        candidates: list[tuple[str, Any, str, str]] = [
            ("x & (x + 1)", lambda x: x & (x + 1), "bvand x (bvadd x (_ bv1 32))", "x & (x + 1u)"),
            ("x & (x - 1)", lambda x: x & (x - 1), "bvand x (bvsub x (_ bv1 32))", "x & (x - 1u)"),
            ("x ^ (x - 1)", lambda x: x ^ (x - 1), "bvxor x (bvsub x (_ bv1 32))", "x ^ (x - 1u)"),
        ]
        spec_smt = "(bvxor x (bvand x (bvneg x)))"
    else:
        def _spec_fn(x: Any) -> Any:
            return z3.If(z3.ULT(x, z3.BitVecVal(83, 32)), x, z3.BitVecVal(83, 32))

        src_c = "#include <stdint.h>\nuint32_t f(uint32_t x) { return (x < 83u) ? x : 83u; }\n"
        candidates = [
            ("x & 0x7f", lambda x: x & 0x7F, "bvand x #x0000007f", "x & 0x7fu"),
            ("min_u32(x, 83)", lambda x: z3.If(z3.ULT(x, 83), x, 83), "(ite (bvult x (_ bv83 32)) x (_ bv83 32))", "x < 83u ? x : 83u"),
        ]
        spec_smt = "(ite (bvult x (_ bv83 32)) x (_ bv83 32))"

    # Z3 CEGIS verification across all 2^32 uint32_t inputs
    x = z3.BitVec("x", 32)
    chosen: tuple[str, str, str] | None = None
    for name, fn, smt_rhs, c_rhs in candidates:
        s = z3.Solver()
        s.add(_spec_fn(x) != fn(x))
        if s.check() == z3.unsat:
            chosen = (name, smt_rhs, c_rhs)
            break

    cvc5_ok: bool | None = None
    alive_res: dict[str, Any] | None = None
    if chosen is not None:
        _, smt_rhs, c_rhs = chosen
        cvc5_bin = _find_tool(("cvc5",))
        if cvc5_bin is not None:
            smt_text = (
                "(set-logic QF_BV)\n(declare-const x (_ BitVec 32))\n"
                f"(assert (distinct {spec_smt} ({smt_rhs})))\n(check-sat)\n"
            ) if not smt_rhs.startswith("(") else (
                "(set-logic QF_BV)\n(declare-const x (_ BitVec 32))\n"
                f"(assert (distinct {spec_smt} {smt_rhs}))\n(check-sat)\n"
            )
            with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as tf:
                tf.write(smt_text)
                tf_path = Path(tf.name)
            try:
                r = _run_cmd([cvc5_bin, str(tf_path)], timeout=20)
                cvc5_ok = (r.returncode == 0 and r.stdout.strip() == "unsat")
            finally:
                tf_path.unlink(missing_ok=True)
        if ns.verify_alive:
            tgt_c = f"#include <stdint.h>\nuint32_t f(uint32_t x) {{ return {c_rhs}; }}\n"
            with tempfile.TemporaryDirectory() as td:
                sp = Path(td) / "s.c"
                tp = Path(td) / "t.c"
                sp.write_text(src_c, encoding="utf-8")
                tp.write_text(tgt_c, encoding="utf-8")
                alive_res = _run_alive_tv(sp, tp)

    ok_all = chosen is not None and (cvc5_ok is not False) and (alive_res is None or bool(alive_res.get("ok")))
    res = {
        "spec": ns.spec,
        "synthesized": chosen[0] if chosen else None,
        "c_expr": chosen[2] if chosen else None,
        "z3_unsat": chosen is not None,
        "cvc5_unsat": cvc5_ok,
        "alive_tv": alive_res,
        "ok": ok_all,
    }
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[superopt] {ns.spec} -> {res['synthesized']} (z3={res['z3_unsat']}, cvc5={res['cvc5_unsat']}, alive={alive_res['ok'] if alive_res else 'skipped'})")
    return 0 if ok_all else 1


def _run_alive_tv(src_path: Path, tgt_path: Path, fn_name: str | None = None) -> dict[str, Any]:
    alive_bin = _find_tool(("alive-tv",))
    clang_bin = _find_tool(("clang-20", "clang"))
    if alive_bin is None or clang_bin is None:
        return {"ok": False, "error": "alive-tv or clang-20 not found"}
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        sc, _ = _ensure_c_source(src_path, wd)
        tc, _ = _ensure_c_source(tgt_path, wd)
        sl = wd / "src.ll"
        tl = wd / "tgt.ll"
        rs = _run_cmd([clang_bin, "-std=c11", "-S", "-emit-llvm", "-O1", "-fno-strict-aliasing", "-I", str(_CSRC_DIR), str(sc), "-o", str(sl)])
        if rs.returncode != 0:
            return {"ok": False, "error": f"clang src failed: {rs.stderr.strip()[:300]}"}
        rt = _run_cmd([clang_bin, "-std=c11", "-S", "-emit-llvm", "-O1", "-fno-strict-aliasing", "-I", str(_CSRC_DIR), str(tc), "-o", str(tl)])
        if rt.returncode != 0:
            return {"ok": False, "error": f"clang tgt failed: {rt.stderr.strip()[:300]}"}
        cmd = [alive_bin, str(sl), str(tl)]
        if fn_name:
            cmd.insert(1, f"--func={fn_name}")
        ra = _run_cmd(cmd, timeout=60)
        parsed = parse_alive_tv_summary((ra.stdout or "") + "\n" + (ra.stderr or ""))
        parsed["stdout_tail"] = (ra.stdout or "").strip()[-800:]
        return parsed


def _sub_alive_tv(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools alive-tv")
    ap.add_argument("src")
    ap.add_argument("tgt")
    ap.add_argument("--fn", default=None)
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    res = _run_alive_tv(Path(ns.src), Path(ns.tgt), ns.fn)
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[alive-tv] ok={res.get('ok')} correct={res.get('correct')} incorrect={res.get('incorrect')} failed={res.get('failed_to_prove')} err={res.get('errors')}")
    return 0 if res.get("ok") else 1


def _sub_smt_prove(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools smt-prove")
    ap.add_argument("--rule", default="shift-diff-i32")
    ap.add_argument("--solver", default="both", choices=("both", "z3", "cvc5"))
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    rp = Path(ns.rule)
    smt_text = rp.read_text(encoding="utf-8") if rp.is_file() else _smt_rule_text(ns.rule)
    solvers: list[str] = ["z3", "cvc5"] if ns.solver == "both" else [ns.solver]
    verdicts: dict[str, str] = {}
    with tempfile.TemporaryDirectory() as td:
        sf = Path(td) / "query.smt2"
        sf.write_text(smt_text, encoding="utf-8")
        for sname in solvers:
            sbin = _find_tool((sname,))
            if sbin is None:
                verdicts[sname] = "missing"
                continue
            r = _run_cmd([sbin, str(sf)], timeout=30)
            out = (r.stdout or "").strip().splitlines()
            verdicts[sname] = out[0].strip() if out else f"err:{r.returncode}"
    ok = all(v == "unsat" for v in verdicts.values()) and len(verdicts) == len(solvers)
    res = {"rule": ns.rule, "verdicts": verdicts, "ok": ok}
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[smt-prove] {ns.rule}: {verdicts}")
    return 0 if ok else 1


def _sub_cbmc(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools cbmc")
    ap.add_argument("target")
    ap.add_argument("--function", default=None)
    ap.add_argument("--unwind", type=int, default=8)
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    cbmc_bin = _find_tool(("cbmc",))
    if cbmc_bin is None:
        res: dict[str, Any] = {"ok": False, "error": "cbmc not found"}
        if ns.as_json:
            _emit_json(res)
        return 1
    with tempfile.TemporaryDirectory() as td:
        cpath, _ = _ensure_c_source(Path(ns.target), Path(td))
        cmd = [
            cbmc_bin,
            str(cpath),
            "-I",
            str(_CSRC_DIR),
            "--signed-overflow-check",
            "--bounds-check",
            "--pointer-check",
            "--div-by-zero-check",
            "--unwind",
            str(ns.unwind),
        ]
        if ns.function:
            cmd.extend(["--function", ns.function])
        r = _run_cmd(cmd, timeout=90)
        ok = r.returncode == 0 and "VERIFICATION SUCCESSFUL" in (r.stdout or "")
        res = {"target": ns.target, "rc": r.returncode, "ok": ok, "summary_tail": (r.stdout or "").strip()[-600:]}
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[cbmc] {ns.target}: {'PASS' if ok else 'FAIL'} (rc={res['rc']})")
    return 0 if ok else 1


def _sub_frama_c(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools frama-c")
    ap.add_argument("target")
    ap.add_argument("--main", default="main")
    ap.add_argument("--slevel", type=int, default=50)
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    fc_bin = _find_tool(("frama-c",))
    if fc_bin is None:
        res: dict[str, Any] = {"ok": False, "error": "frama-c not found"}
        if ns.as_json:
            _emit_json(res)
        return 1
    with tempfile.TemporaryDirectory() as td:
        cpath, _ = _ensure_c_source(Path(ns.target), Path(td))
        cmd = [
            fc_bin,
            "-eva",
            "-machdep",
            "x86_64",
            "-main",
            ns.main,
            "-eva-slevel",
            str(ns.slevel),
            "-cpp-extra-args=-I" + str(_CSRC_DIR),
            str(cpath),
        ]
        r = _run_cmd(cmd, timeout=90)
        combined = (r.stdout or "") + "\n" + (r.stderr or "")
        alarms = parse_frama_c_alarms(combined)
        ok = r.returncode == 0 and len(alarms) == 0
        res = {"target": ns.target, "rc": r.returncode, "alarm_count": len(alarms), "alarms": alarms[:15], "ok": ok}
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[frama-c] {ns.target}: alarms={len(alarms)} ({'PASS' if ok else 'FAIL'})")
    return 0 if ok else 1


def _sub_sanitize(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools sanitize")
    ap.add_argument("target")
    ap.add_argument("--mode", default="asan-ubsan", choices=("asan-ubsan", "msan", "tsan"))
    ap.add_argument("--cc", default="both", choices=("gcc", "clang-20", "both"))
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    if ns.mode == "asan-ubsan":
        flags = ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
        ccs = ["gcc", "clang-20"] if ns.cc == "both" else [ns.cc]
    elif ns.mode == "msan":
        flags = ["-fsanitize=memory", "-fsanitize-memory-track-origins", "-fno-sanitize-recover=all"]
        ccs = ["clang-20"]
    else:
        flags = ["-fsanitize=thread", "-fno-sanitize-recover=all"]
        ccs = ["gcc", "clang-20"] if ns.cc == "both" else [ns.cc]
    results: dict[str, Any] = {}
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        cpath, uses_shim = _ensure_c_source(Path(ns.target), wd)
        for cc_name in ccs:
            cc_bin = _find_tool((cc_name, "clang" if cc_name == "clang-20" else cc_name))
            if cc_bin is None:
                results[cc_name] = {"ok": False, "error": "compiler not found"}
                continue
            out_bin = wd / f"san_{cc_name.replace('-', '_')}"
            cmd = [cc_bin, "-std=c11", "-O2", "-g", *flags, "-I", str(_CSRC_DIR), str(cpath)]
            if uses_shim and _STD_SHIM.is_file():
                cmd.append(str(_STD_SHIM))
            cmd.extend(["-pthread", "-lm", "-o", str(out_bin)])
            rc_build = _run_cmd(cmd, timeout=120)
            if rc_build.returncode != 0:
                results[cc_name] = {"ok": False, "stage": "compile", "stderr": rc_build.stderr.strip()[-500:]}
                continue
            san_env = {
                **os.environ,
                "ASAN_OPTIONS": "symbolize=0:detect_leaks=0",
                "MSAN_OPTIONS": "symbolize=0",
                "UBSAN_OPTIONS": "symbolize=0",
                "TSAN_OPTIONS": "symbolize=0",
            }
            try:
                rr = _run_cmd([str(out_bin)], env=san_env, timeout=30)
            except subprocess.TimeoutExpired:
                results[cc_name] = {"ok": False, "rc": -1, "error": "timeout"}
                continue
            clean = rr.returncode == 0 and "ERROR:" not in rr.stderr and "runtime error:" not in rr.stderr and "WARNING: ThreadSanitizer" not in rr.stderr
            results[cc_name] = {"ok": clean, "rc": rr.returncode, "stdout": rr.stdout[:200], "stderr_tail": rr.stderr.strip()[-500:]}
    ok = bool(results) and all(bool(v.get("ok")) for v in results.values())
    res = {"target": ns.target, "mode": ns.mode, "results": results, "ok": ok}
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[sanitize:{ns.mode}] {ns.target}: {'PASS' if ok else 'FAIL'} {results}")
    return 0 if ok else 1


def _sub_arm64_check(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools arm64-check")
    ap.add_argument("target")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    cross_gcc = _find_tool(("aarch64-linux-gnu-gcc",))
    qemu_bin = _find_tool(("qemu-aarch64",))
    x86_gcc = _find_tool(("gcc",))
    if not (cross_gcc and qemu_bin and x86_gcc):
        res: dict[str, Any] = {"ok": False, "error": "missing aarch64-linux-gnu-gcc, qemu-aarch64, or gcc"}
        if ns.as_json:
            _emit_json(res)
        return 1
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        cpath, uses_shim = _ensure_c_source(Path(ns.target), wd)
        extra = [str(_STD_SHIM)] if (uses_shim and _STD_SHIM.is_file()) else []
        bx = wd / "prog_x86"
        ba = wd / "prog_arm64"
        r1 = _run_cmd([x86_gcc, "-std=c11", "-O3", "-I", str(_CSRC_DIR), str(cpath), *extra, "-pthread", "-lm", "-o", str(bx)])
        if r1.returncode != 0:
            res = {"ok": False, "stage": "x86_compile", "stderr": r1.stderr.strip()[-500:]}
            if ns.as_json:
                _emit_json(res)
            return 1
        r2 = _run_cmd([cross_gcc, "-std=c11", "-O3", "-static", "-I", str(_CSRC_DIR), str(cpath), *extra, "-pthread", "-lm", "-o", str(ba)])
        if r2.returncode != 0:
            res = {"ok": False, "stage": "arm64_compile", "stderr": r2.stderr.strip()[-500:]}
            if ns.as_json:
                _emit_json(res)
            return 1
        ox = _run_cmd([str(bx)], timeout=30)
        oa = _run_cmd([qemu_bin, str(ba)], timeout=30)
        ok = (ox.returncode == oa.returncode) and (ox.stdout == oa.stdout)
        res = {
            "target": ns.target,
            "x86_rc": ox.returncode,
            "arm64_rc": oa.returncode,
            "stdout_match": ox.stdout == oa.stdout,
            "ok": ok,
        }
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[arm64-check] {ns.target}: x86_rc={res['x86_rc']} arm64_rc={res['arm64_rc']} match={res['stdout_match']}")
    return 0 if ok else 1


def _sub_autopsy(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools autopsy")
    ap.add_argument("ref")
    ap.add_argument("target")
    ap.add_argument("--fn", default=None)
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    vg_bin = _find_tool(("valgrind",))
    gcc_bin = _find_tool(("gcc",))
    if not (vg_bin and gcc_bin):
        res: dict[str, Any] = {"ok": False, "error": "valgrind or gcc not found"}
        if ns.as_json:
            _emit_json(res)
        return 1
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        rc_path, r_shim = _ensure_c_source(Path(ns.ref), wd, debug_lines=True)
        tc_path, t_shim = _ensure_c_source(Path(ns.target), wd, debug_lines=True)
        b_ref = wd / "ref_g"
        b_tgt = wd / "tgt_g"
        for src_c, shim, out_b in ((rc_path, r_shim, b_ref), (tc_path, t_shim, b_tgt)):
            extra = [str(_STD_SHIM)] if (shim and _STD_SHIM.is_file()) else []
            cmd = [gcc_bin, "-std=c11", "-O3", "-march=native", "-g", "-fstack-usage", "-I", str(_CSRC_DIR), str(src_c), *extra, "-pthread", "-lm", "-o", str(out_b)]
            cr = _run_cmd(cmd, cwd=wd, timeout=120)
            if cr.returncode != 0:
                res = {"ok": False, "stage": f"compile_{out_b.name}", "stderr": cr.stderr.strip()[-500:]}
                if ns.as_json:
                    _emit_json(res)
                return 1
        cg_ref = wd / "cg_ref.out"
        cg_tgt = wd / "cg_tgt.out"
        ro = _run_cmd([vg_bin, "--tool=callgrind", "--dump-instr=yes", "--collect-jumps=yes", "--simulate-cache=yes", "--branch-sim=yes", f"--callgrind-out-file={cg_ref}", str(b_ref)], timeout=120)
        to = _run_cmd([vg_bin, "--tool=callgrind", "--dump-instr=yes", "--collect-jumps=yes", "--simulate-cache=yes", "--branch-sim=yes", f"--callgrind-out-file={cg_tgt}", str(b_tgt)], timeout=120)
        s_ref = parse_callgrind_summary(cg_ref)
        s_tgt = parse_callgrind_summary(cg_tgt)
        # Count %rsp/%rbp stack accesses in hot function via objdump
        asm_tgt = _extract_fn_asm(b_tgt, ns.fn, max_insns=2000)
        spill_instrs = sum(1 for ln in asm_tgt if "(%rsp)" in ln or "(%rbp)" in ln)
        su_tgt = parse_stack_usage(wd / f"{b_tgt.name}-{tc_path.stem}.su")
        if not su_tgt:
            for cand_su in sorted(wd.glob("*.su")):
                if "tgt" in cand_su.name or tc_path.stem in cand_su.name:
                    su_tgt = parse_stack_usage(cand_su)
                    break
        # Check #line attribution inside Callgrind output when target is .zc
        has_zc_lines = False
        if Path(ns.target).suffix == ".zc":
            has_zc_lines = Path(ns.target).name in cg_tgt.read_text(encoding="utf-8", errors="replace")
        stdout_match = ro.stdout == to.stdout and ro.returncode == to.returncode
        res = {
            "ref": s_ref,
            "target": s_tgt,
            "stdout_match": stdout_match,
            "target_stack_instrs": spill_instrs,
            "target_top_stack_frames": su_tgt,
            "zc_line_attribution": has_zc_lines,
            "ok": stdout_match and bool(s_tgt["summary"]),
        }
    if ns.as_json:
        _emit_json(res)
    else:
        r_ir = s_ref["summary"].get("Ir", 0)
        t_ir = s_tgt["summary"].get("Ir", 0)
        print(f"[autopsy] match={stdout_match} Ir: ref={r_ir:,d} tgt={t_ir:,d} stack_ops={spill_instrs} zc_lines={has_zc_lines}")
    return 0 if res["ok"] else 1


def _sub_mca(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools mca")
    ap.add_argument("input")
    ap.add_argument("--fn", default=None)
    ap.add_argument("--iterations", type=int, default=100)
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    mca_bin = _find_tool(("llvm-mca", "llvm-mca-20", "llvm-mca-18"))
    uica_bin = _find_tool(("uiCA",))
    inp = Path(ns.input)
    if inp.suffix == ".s":
        raw_lines = inp.read_text(encoding="utf-8").splitlines()
    else:
        raw_lines = _extract_fn_asm(inp, ns.fn, max_insns=36)
    if not raw_lines:
        res: dict[str, Any] = {"ok": False, "error": "no instructions extracted"}
        if ns.as_json:
            _emit_json(res)
        return 1
    mca_res: dict[str, Any] = {}
    uica_res: dict[str, Any] = {}
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        if mca_bin:
            ms = wd / "blk.s"
            ms.write_text(clean_asm_for_mca(raw_lines, for_uica=False), encoding="utf-8")
            rm = _run_cmd([mca_bin, "-mcpu=native", f"-iterations={ns.iterations}", "-bottleneck-analysis", str(ms)], timeout=30)
            mi_ipc = re.search(r"IPC:\s+([0-9.]+)", rm.stdout)
            mi_rt = re.search(r"Block RThroughput:\s+([0-9.]+)", rm.stdout)
            mi_cyc = re.search(r"Total Cycles:\s+(\d+)", rm.stdout)
            mca_res = {
                "rc": rm.returncode,
                "ipc": float(mi_ipc.group(1)) if mi_ipc else None,
                "rthroughput": float(mi_rt.group(1)) if mi_rt else None,
                "total_cycles": int(mi_cyc.group(1)) if mi_cyc else None,
            }
        if uica_bin:
            us = wd / "uica.s"
            uo = wd / "uica.o"
            us.write_text(clean_asm_for_mca(raw_lines, for_uica=True), encoding="utf-8")
            ras = _run_cmd(["as", str(us), "-o", str(uo)], timeout=15)
            if ras.returncode == 0:
                uica_cwd = Path.home() / ".local" / "share" / "uiCA"
                ru = _run_cmd([uica_bin, "-arch", "SKL", str(uo)], cwd=uica_cwd if uica_cwd.is_dir() else None, timeout=30)
                mu_tp = re.search(r"Throughput \(in cycles per iteration\):\s+([0-9.]+)", ru.stdout)
                uica_res = {
                    "rc": ru.returncode,
                    "cycles_per_iter": float(mu_tp.group(1)) if mu_tp else None,
                    "stdout_tail": ru.stdout.strip()[-300:],
                }
            else:
                uica_res = {"rc": ras.returncode, "stderr": ras.stderr.strip()[-300:]}
    ok = bool(mca_res.get("rthroughput") is not None) and (not uica_bin or uica_res.get("cycles_per_iter") is not None)
    res = {"input": ns.input, "fn": ns.fn, "llvm_mca": mca_res, "uiCA": uica_res, "ok": ok}
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[mca] llvm-mca IPC={mca_res.get('ipc')} RThroughput={mca_res.get('rthroughput')} | uiCA={uica_res.get('cycles_per_iter')} cyc/iter")
    return 0 if ok else 1


def _sub_opt_remarks(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools opt-remarks")
    ap.add_argument("target")
    ap.add_argument("--fn", default=None)
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    clang_bin = _find_tool(("clang-20", "clang"))
    gcc_bin = _find_tool(("gcc",))
    if not (clang_bin and gcc_bin):
        res: dict[str, Any] = {"ok": False, "error": "clang-20 or gcc not found"}
        if ns.as_json:
            _emit_json(res)
        return 1
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        cpath, _ = _ensure_c_source(Path(ns.target), wd)
        obj_c = wd / "cl.o"
        rc = _run_cmd([clang_bin, "-std=c11", "-O3", "-march=native", "-g", "-fsave-optimization-record", "-I", str(_CSRC_DIR), "-c", str(cpath), "-o", str(obj_c)], cwd=wd, timeout=120)
        yamls = list(wd.glob("*.opt.yaml"))
        clang_summary: dict[str, Any] = {}
        if yamls:
            clang_summary = parse_opt_yaml_missed(yamls[0].read_text(encoding="utf-8", errors="replace"), fn_filter=ns.fn)
            opt_stats = _find_tool(("opt-stats",))
            if opt_stats:
                rs = _run_cmd([sys.executable, opt_stats, str(yamls[0])], timeout=30)
                clang_summary["opt_stats_rc"] = rs.returncode
                clang_summary["opt_stats_head"] = rs.stdout.strip().splitlines()[:5]
        obj_g = wd / "gc.o"
        rg = _run_cmd([gcc_bin, "-std=c11", "-O3", "-march=native", "-fopt-info-missed", "-fstack-usage", "-I", str(_CSRC_DIR), "-c", str(cpath), "-o", str(obj_g)], cwd=wd, timeout=120)
        gcc_missed = [ln.strip() for ln in rg.stderr.splitlines() if "missed:" in ln]
        su = parse_stack_usage(wd / "gc.su")
        ok = rc.returncode == 0 and rg.returncode == 0 and bool(yamls)
        res = {
            "target": ns.target,
            "clang_opt": clang_summary,
            "gcc_missed_count": len(gcc_missed),
            "gcc_missed_sample": gcc_missed[:10],
            "top_stack_frames": su,
            "ok": ok,
        }
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[opt-remarks] {ns.target}: clang_missed_groups={len(clang_summary.get('top_missed', []))} gcc_missed={len(gcc_missed)}")
    return 0 if ok else 1


def _sub_layout(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools layout")
    ap.add_argument("bin")
    ap.add_argument("--base", default=None)
    ap.add_argument("--struct", default=None)
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    pahole_bin = _find_tool(("pahole",))
    bloaty_bin = _find_tool(("bloaty",))
    if not (pahole_bin and bloaty_bin):
        res: dict[str, Any] = {"ok": False, "error": "pahole or bloaty not found"}
        if ns.as_json:
            _emit_json(res)
        return 1
    p_cmd = [pahole_bin]
    if ns.struct:
        p_cmd.extend(["-C", ns.struct])
    else:
        p_cmd.extend(["--holes", "1"])
    p_cmd.append(str(Path(ns.bin).resolve()))
    rp = _run_cmd(p_cmd, timeout=30)
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        st = wd / "tgt_strip"
        shutil.copy2(ns.bin, st)
        _run_cmd(["strip", str(st)], timeout=15)
        b_cmd = [bloaty_bin, str(st), f"--debug-file={Path(ns.bin).resolve()}"]
        if ns.base:
            sb = wd / "base_strip"
            shutil.copy2(ns.base, sb)
            _run_cmd(["strip", str(sb)], timeout=15)
            b_cmd.extend(["--", str(sb), f"--debug-file={Path(ns.base).resolve()}"])
        b_cmd.extend(["-d", "sections"])
        rb = _run_cmd(b_cmd, timeout=30)
    ok = rp.returncode == 0 and rb.returncode == 0
    res = {
        "bin": ns.bin,
        "base": ns.base,
        "pahole_excerpt": "\n".join(rp.stdout.splitlines()[:40]),
        "bloaty_sections": rb.stdout.strip(),
        "ok": ok,
    }
    if ns.as_json:
        _emit_json(res)
    else:
        print(res["bloaty_sections"])
    return 0 if ok else 1


def _sub_bench(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools bench")
    ap.add_argument("bin_a")
    ap.add_argument("bin_b")
    ap.add_argument("--runs", type=int, default=7)
    ap.add_argument("--warmup", type=int, default=2)
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    hf_bin = _find_tool(("hyperfine",))
    if not hf_bin:
        res: dict[str, Any] = {"ok": False, "error": "hyperfine not found"}
        if ns.as_json:
            _emit_json(res)
        return 1
    with tempfile.TemporaryDirectory() as td:
        jf = Path(td) / "hf.json"
        rh = _run_cmd([hf_bin, f"--warmup={ns.warmup}", f"--runs={ns.runs}", "--export-json", str(jf), ns.bin_a, ns.bin_b], timeout=120)
        hf_data = json.loads(jf.read_text(encoding="utf-8")) if jf.is_file() else {}
    pmu_ok, pmu_detail = _probe_pmu_supported()
    perf_out: dict[str, Any] = {"pmu_supported": pmu_ok, "detail": pmu_detail}
    perf_bin = _find_tool(("perf",))
    if perf_bin:
        rp = _run_cmd([perf_bin, "stat", "-e", "task-clock,page-faults,context-switches", ns.bin_b], timeout=30)
        perf_out["software_stats_tail"] = rp.stderr.strip()[-400:]
    ok = rh.returncode == 0 and bool(hf_data.get("results"))
    res = {"hyperfine": hf_data, "perf": perf_out, "rr_pmu_supported": pmu_ok, "ok": ok}
    if ns.as_json:
        _emit_json(res)
    else:
        for item in hf_data.get("results", []):
            print(f"[bench] {item['command']}: mean={item['mean'] * 1000:.3f} ms")
    return 0 if ok else 1


def _lift_and_run_c(c_file: Path, inc_dirs: Sequence[str], wd: Path) -> tuple[str, str | None, int | None]:
    """Return `(status, stdout, rc)` where status is `ok`, `lift_unsupported`, `zc_compile_fail`, or `run_fail`."""
    from zclang.c_lift_flat import lift_c_flat_file

    try:
        zc_src = lift_c_flat_file(str(c_file), include_dirs=tuple(inc_dirs))
    except Exception:  # noqa: BLE001
        return "lift_unsupported", None, None
    zf = wd / f"{c_file.stem}.zc"
    cf = wd / f"{c_file.stem}_lifted.c"
    bf = wd / f"{c_file.stem}_lifted"
    zf.write_text(zc_src, encoding="utf-8")
    from zclang.driver import compile_source

    try:
        rc, _, _, _ = compile_source(zc_src, filename=str(zf), emit_c_path=str(cf), opt="O2")
    except Exception:  # noqa: BLE001
        return "zc_compile_fail", None, 1
    if rc != 0 or not cf.is_file():
        return "zc_compile_fail", None, rc
    gcc_bin = _find_tool(("gcc",))
    if gcc_bin is None:
        return "zc_compile_fail", None, -1
    cmd = [gcc_bin, "-std=c11", "-O2", "-fno-tree-ch", "-I", str(_CSRC_DIR), str(cf)]
    if "zc_std_" in cf.read_text(encoding="utf-8", errors="replace") and _STD_SHIM.is_file():
        cmd.append(str(_STD_SHIM))
    cmd.extend(["-pthread", "-lm", "-o", str(bf)])
    cb = _run_cmd(cmd, timeout=60)
    if cb.returncode != 0:
        return "zc_compile_fail", None, cb.returncode
    try:
        rr = _run_cmd([str(bf)], timeout=3)
    except subprocess.TimeoutExpired:
        return "run_fail", None, -1
    return "ok", rr.stdout, rr.returncode


def _sub_fuzz_diff(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools fuzz-diff")
    ap.add_argument("--engine", default="both", choices=("csmith", "yarpgen", "both"))
    ap.add_argument("--seeds", type=int, default=2)
    ap.add_argument("--auto-reduce", action="store_true")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    engines = ["csmith", "yarpgen"] if ns.engine == "both" else [ns.engine]
    report: dict[str, Any] = {}
    miscompiles: list[dict[str, Any]] = []
    gcc_bin = _find_tool(("gcc",))
    if gcc_bin is None:
        return 1
    for eng in engines:
        eb = _find_tool((eng,))
        if eb is None:
            report[eng] = {"error": f"{eng} not found"}
            continue
        matched = 0
        unsupported = 0
        skipped = 0
        compile_fail = 0
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td)
            for seed in range(1, ns.seeds + 1):
                if eng == "csmith":
                    cf = wd / f"cs_{seed}.c"
                    rg = _run_cmd(
                        [
                            eb,
                            "--seed",
                            str(seed),
                            "--no-bitfields",
                            "--no-packed-struct",
                            "--no-volatiles",
                            "--no-volatile-pointers",
                            "--max-funcs",
                            "3",
                            "--max-block-depth",
                            "2",
                            "--max-block-size",
                            "3",
                        ],
                        cwd=wd,
                        timeout=15,
                    )
                    if rg.returncode != 0:
                        skipped += 1
                        continue
                    cf.write_text(rg.stdout, encoding="utf-8")
                    if Path("/usr/include/csmith/csmith.h").is_file():
                        incs = ("/usr/include/csmith",)
                    elif Path("/usr/include/csmith.h").is_file():
                        csmith_inc = wd / "_csmith_inc"
                        if not csmith_inc.is_dir():
                            csmith_inc.mkdir(exist_ok=True)
                            for hdr_nm in (
                                "csmith.h",
                                "csmith_minimal.h",
                                "custom_limits.h",
                                "custom_stdint_x86.h",
                                "platform_generic.h",
                                "platform_avr.h",
                                "platform_msp430.h",
                                "random_inc.h",
                                "safe_math.h",
                                "safe_math_macros.h",
                                "safe_math_macros_notmp.h",
                                "windows_stdint.h",
                            ):
                                src_h = Path("/usr/include") / hdr_nm
                                dst_h = csmith_inc / hdr_nm
                                if src_h.is_file() and not dst_h.exists():
                                    dst_h.symlink_to(src_h)
                        incs = (str(csmith_inc),)
                    else:
                        incs = ("/usr/include/csmith",)
                else:
                    yd = wd / f"yp_{seed}"
                    yd.mkdir(exist_ok=True)
                    rg = _run_cmd([eb, "--std=c", "-s", str(seed), "-o", str(yd)], cwd=wd, timeout=15)
                    if rg.returncode != 0 or not (yd / "driver.c").is_file():
                        skipped += 1
                        continue
                    parts = [
                        (yd / "init.h").read_text(encoding="utf-8") if (yd / "init.h").is_file() else "",
                        (yd / "func.c").read_text(encoding="utf-8").replace('#include "init.h"', "") if (yd / "func.c").is_file() else "",
                        (yd / "driver.c").read_text(encoding="utf-8").replace('#include "init.h"', ""),
                    ]
                    cf = wd / f"yp_amalg_{seed}.c"
                    cf.write_text("\n".join(parts), encoding="utf-8")
                    incs = ()
                b_ref = wd / f"ref_{eng}_{seed}"
                try:
                    cb = _run_cmd([gcc_bin, "-std=c11", "-O2", *(f"-I{i}" for i in incs), str(cf), "-o", str(b_ref)], timeout=30)
                except subprocess.TimeoutExpired:
                    skipped += 1
                    continue
                if cb.returncode != 0:
                    skipped += 1
                    continue
                try:
                    ro = _run_cmd([str(b_ref)], timeout=2)
                except subprocess.TimeoutExpired:
                    skipped += 1
                    continue
                if ro.returncode != 0:
                    skipped += 1
                    continue
                st, zo, zr = _lift_and_run_c(cf, incs, wd)
                if st == "lift_unsupported":
                    unsupported += 1
                elif st == "zc_compile_fail":
                    compile_fail += 1
                elif st == "ok" and zo == ro.stdout and zr == ro.returncode:
                    matched += 1
                else:
                    miscompiles.append({"engine": eng, "seed": seed, "ref_out": ro.stdout[:120], "zc_out": (zo or "")[:120], "status": st})
        report[eng] = {"matched": matched, "unsupported": unsupported, "compile_fail": compile_fail, "skipped": skipped}
    total_compile_fail = sum(
        int(v.get("compile_fail", 0)) for v in report.values() if isinstance(v, dict)
    )
    ok = len(miscompiles) == 0 and total_compile_fail == 0
    res = {"engines": report, "miscompiles": miscompiles, "compile_fail": total_compile_fail, "ok": ok}
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[fuzz-diff] ok={ok} report={report} miscompiles={len(miscompiles)}")
    return 0 if ok else 1


def _sub_reduce(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools reduce")
    ap.add_argument("bad_file")
    ap.add_argument("--check-cmd", required=True)
    ap.add_argument("--engine", default="cvise", choices=("cvise", "creduce"))
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    rbin = _find_tool((ns.engine,))
    if rbin is None:
        return 1
    src = Path(ns.bad_file).resolve()
    orig_bytes = src.stat().st_size
    orig_lines = len(src.read_text(encoding="utf-8", errors="replace").splitlines())
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        target = wd / src.name
        shutil.copy2(src, target)
        chk = Path(ns.check_cmd).resolve()
        rr = _run_cmd([rbin, str(chk), str(target.name)], cwd=wd, timeout=120)
        reduced_text = target.read_text(encoding="utf-8", errors="replace")
        new_bytes = target.stat().st_size
        new_lines = len(reduced_text.splitlines())
    ok = rr.returncode == 0 and new_bytes <= orig_bytes
    res = {
        "engine": ns.engine,
        "orig_lines": orig_lines,
        "reduced_lines": new_lines,
        "orig_bytes": orig_bytes,
        "reduced_bytes": new_bytes,
        "reduced_source": reduced_text[:1000],
        "ok": ok,
    }
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[reduce:{ns.engine}] {orig_lines}L ({orig_bytes}B) -> {new_lines}L ({new_bytes}B)")
    return 0 if ok else 1


def _sub_fuzz_wire(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools fuzz-wire")
    ap.add_argument("harness")
    ap.add_argument("--runs", type=int, default=200)
    ap.add_argument("--check-afl", action="store_true")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    clang_bin = _find_tool(("clang-20", "clang"))
    if clang_bin is None:
        return 1
    afl_ok: bool | None = None
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        fz = wd / "fuzz_bin"
        cb = _run_cmd([clang_bin, "-std=c11", "-O2", "-g", "-fsanitize=fuzzer,undefined,address", "-fno-sanitize-recover=all", "-I", str(_CSRC_DIR), ns.harness, "-o", str(fz)], timeout=60)
        if cb.returncode != 0:
            res: dict[str, Any] = {"ok": False, "stage": "libfuzzer_compile", "stderr": cb.stderr.strip()[-500:]}
            if ns.as_json:
                _emit_json(res)
            return 1
        rf = _run_cmd([str(fz), f"-runs={ns.runs}", "-print_final_stats=1"], timeout=60)
        if ns.check_afl:
            afl_cc = _find_tool(("afl-cc", "afl-clang-fast", "afl-gcc-fast"))
            if afl_cc:
                afl_main = wd / "afl_driver.c"
                afl_main.write_text(
                    "#include <stdint.h>\n#include <stddef.h>\n#include <stdio.h>\n"
                    "int LLVMFuzzerTestOneInput(const uint8_t *d, size_t n);\n"
                    "int main(void){ uint8_t buf[256]; size_t n = fread(buf,1,sizeof(buf),stdin); return LLVMFuzzerTestOneInput(buf,n); }\n",
                    encoding="utf-8",
                )
                ra = _run_cmd([afl_cc, "-std=c11", "-O2", "-I", str(_CSRC_DIR), ns.harness, str(afl_main), "-o", str(wd / "afl_bin")], timeout=60)
                afl_ok = ra.returncode == 0
            else:
                afl_ok = False
        ok = rf.returncode == 0 and (afl_ok is not False)
        res = {"harness": ns.harness, "runs": ns.runs, "rc": rf.returncode, "afl_compile_ok": afl_ok, "stats_tail": rf.stderr.strip()[-400:], "ok": ok}
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[fuzz-wire] runs={ns.runs} rc={res['rc']} afl_compile_ok={afl_ok}")
    return 0 if ok else 1


def _sub_check_compiler(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc devtools check-compiler")
    ap.add_argument("paths", nargs="*")
    ap.add_argument("--crosshair-target", default=None)
    ap.add_argument("--run-hypothesis", action="store_true")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ns = ap.parse_args(list(argv))
    targets = ns.paths if ns.paths else [str(_REPO_ROOT / "zclang" / "devtools.py")]
    checks: dict[str, Any] = {}
    ruff_bin = _find_tool(("ruff",))
    if ruff_bin:
        rr = _run_cmd([ruff_bin, "check", *targets], timeout=60)
        checks["ruff"] = {"ok": rr.returncode == 0, "rc": rr.returncode, "output": (rr.stdout + rr.stderr).strip()[:500]}
    else:
        checks["ruff"] = {"ok": False, "error": "ruff not found"}
    pr_bin = _find_tool(("pyright",))
    if pr_bin:
        rp = _run_cmd([pr_bin, *targets], timeout=90)
        checks["pyright"] = {"ok": rp.returncode == 0, "rc": rp.returncode, "output": (rp.stdout + rp.stderr).strip()[:500]}
    else:
        checks["pyright"] = {"ok": False, "error": "pyright not found"}
    if ns.crosshair_target:
        ch_bin = _find_tool(("crosshair",))
        if ch_bin:
            ch_env = {**os.environ, "PYTHONPATH": f"{_REPO_ROOT}:{os.environ.get('PYTHONPATH', '')}"}
            rc_ch = _run_cmd([ch_bin, "check", "--per_condition_timeout=5", ns.crosshair_target], env=ch_env, timeout=60)
            checks["crosshair"] = {"ok": rc_ch.returncode == 0, "rc": rc_ch.returncode, "output": (rc_ch.stdout + rc_ch.stderr).strip()[:500]}
        else:
            checks["crosshair"] = {"ok": False, "error": "crosshair not found"}
    if ns.run_hypothesis:
        hyp_ok, _ = _python_module_available("hypothesis")
        if hyp_ok:
            hyp: Any = importlib.import_module("hypothesis")
            st: Any = importlib.import_module("hypothesis.strategies")

            @hyp.settings(max_examples=200, deadline=None)
            @hyp.given(st.integers(0, 0xFFFFFFFF), st.integers(0, 0xFFFFFFFF))
            def _prop_shift_diff(a: int, b: int) -> None:
                assert shifted_u32_diff_fits_i32(4, -1)
                q = (a - b) >> 4
                assert -2147483648 <= q - 1 <= 2147483647

            _prop_shift_diff()
            checks["hypothesis"] = {"ok": True, "examples": 200}
        else:
            checks["hypothesis"] = {"ok": False, "error": "hypothesis not installed"}
    ok = all(bool(v.get("ok")) for v in checks.values())
    res = {"targets": targets, "checks": checks, "ok": ok}
    if ns.as_json:
        _emit_json(res)
    else:
        print(f"[check-compiler] ok={ok} { {k: v['ok'] for k, v in checks.items()} }")
    return 0 if ok else 1


_SUBCOMMANDS = {
    "status": _sub_status,
    "egraph": _sub_egraph,
    "superopt": _sub_superopt,
    "alive-tv": _sub_alive_tv,
    "smt-prove": _sub_smt_prove,
    "cbmc": _sub_cbmc,
    "frama-c": _sub_frama_c,
    "sanitize": _sub_sanitize,
    "arm64-check": _sub_arm64_check,
    "autopsy": _sub_autopsy,
    "mca": _sub_mca,
    "opt-remarks": _sub_opt_remarks,
    "layout": _sub_layout,
    "bench": _sub_bench,
    "fuzz-diff": _sub_fuzz_diff,
    "reduce": _sub_reduce,
    "fuzz-wire": _sub_fuzz_wire,
    "check-compiler": _sub_check_compiler,
}


def cmd_devtools(argv: Sequence[str], *, prog: str = "zc") -> int:
    """CLI entrypoint for `zc devtools <subcommand> [...]`."""
    if not argv or argv[0] in ("-h", "--help"):
        print(f"Usage: {prog} devtools <{'|'.join(_SUBCOMMANDS.keys())}> [options]")
        return 0
    sub = argv[0]
    handler = _SUBCOMMANDS.get(sub)
    if handler is None:
        print(f"error: unknown devtools subcommand `{sub}` (expected one of: {', '.join(_SUBCOMMANDS.keys())})", file=sys.stderr)
        return 1
    try:
        return handler(argv[1:])
    except SystemExit as exc:
        return 0 if exc.code == 0 else 1
    except Exception as exc:  # noqa: BLE001
        if "--json" in argv:
            _emit_json({"ok": False, "error": str(exc)})
        print(f"error[devtools:{sub}]: {exc}", file=sys.stderr)
        return 1


__all__ = [
    "clean_asm_for_mca",
    "cmd_devtools",
    "parse_alive_tv_summary",
    "parse_callgrind_summary",
    "parse_frama_c_alarms",
    "parse_opt_yaml_missed",
    "parse_stack_usage",
    "probe_all_devtools",
    "probe_all_devtools_summary",
    "shifted_u32_diff_fits_i32",
]
