#!/usr/bin/env python3
"""
scripts/zc_ci_verify.py - Auto-Discovering Honest CI Gatekeeper for ZC.

Stdlib-only unified verification runner designed so GitHub Actions CI never
drifts silently as new headers, Lean 4 proofs, or test suites are added.

Supported gates (combine any flags, or pass --all):
  --zero-malloc-audit   Auto-discover ALL csrc/*.h + csrc/zclang_std_shim.c +
                        native_zc/zc_native.c, strip C comments, and fail if
                        ANY malloc/calloc/realloc/free call exists.
  --wrap-malloc-test    On Linux GCC/Clang, compile a --wrap=malloc/calloc/
                        realloc/free -> abort() linker trap (with negative
                        self-check) and run core zero-malloc C11 test binaries
                        to runtime-prove strictly 0 heap allocations.
  --lean-strict         Auto-discover ALL lean4/*.lean, run
                        `lean -DwarningAsError=true`, reject any warning,
                        reject any non-comment sorry/sorryAx, and verify every
                        `#print axioms` output is strictly within
                        {propext, Classical.choice, Quot.sound}.
  --run-tests-dir       Auto-discover and run ALL tests/test_*.py (0 skips on
                        Linux; optional --portable-only filter for macOS/Win).
  --check-rustc-bridge  Generate real Rust bindings via `bin/zc bridge` for
                        both `.zc` and `.h` inputs (`inproc` + `shm-untrusted`)
                        and compile every emitted `.rs` file with real
                        `rustc --crate-type=lib --edition=2021` when present
                        (pass --require-rustc to fail if rustc is missing).
  --check-docs-truth    Verify README.md reported module counts match the real
                        repo and that the README hero snippet uses canonical
                        zero-`mut` ZC syntax and passes strict ZC parsing.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"
LEAN_DIR = REPO_ROOT / "lean4"
STDLIB_DIR = REPO_ROOT / "stdlib" / "std"
TESTS_DIR = REPO_ROOT / "tests"
README_PATH = REPO_ROOT / "README.md"
BIN_ZC = REPO_ROOT / "bin" / "zc"

ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

# Core zero-malloc C11 test suites verified at runtime via ld `--wrap=malloc` trap.
WRAP_MALLOC_TARGETS = [
    "test_boot_arena",
    "test_packed_compact",
    "test_vm_graph",
    "test_cldms",
    "test_quorum_spectral",
    "test_ultra_mem",
    "test_subbit_codec",
    "test_ai_infer",
    "test_ai_fabric",
    "test_sim_dst",
    "test_dbsp_table",
    "test_ebpf_gen",
    "test_gguf_llm",
    "test_jev_mor",
    "test_sparse_sdf",
    "test_spectral_cert",
    "test_supercore",
    "test_tree_monoid",
    "test_trop_lens",
    "test_clifford_vq",
    "test_frame_sync_v1",
    "test_late_reproj_v2",
]

# Tests that require Linux-specific kernel APIs / POSIX fork / ELF tooling.
LINUX_ONLY_TESTS = frozenset({
    "test_runtime_engines.py",
    "test_memory_arenas.py",
    "test_bridge_runtime.py",
    "test_kkrieger_demo.py",
})


def strip_c_comments(text: str) -> str:
    """Strip C comments AND string/char literals while preserving newlines (avoids false positives)."""
    pat = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        flags=re.S,
    )
    return pat.sub(lambda m: "\n" * m.group(0).count("\n"), text)


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip Lean 4 nested `/- ... -/` block comments, `--` line comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == '"':
            in_string = True
            out.append('""')
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def find_lean_binary() -> str | None:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    pinned_unix = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / "lean"
    )
    if pinned_unix.is_file():
        return str(pinned_unix)
    pinned_win = pinned_unix.with_suffix(".exe")
    if pinned_win.is_file():
        return str(pinned_win)
    return shutil.which("lean")


def find_c_compiler(preferred: str | None = None) -> str:
    candidates = [preferred] if preferred else [os.environ.get("CC"), "gcc", "clang", "cc"]
    for c in candidates:
        if c and shutil.which(c):
            return c
    raise RuntimeError("No C11 compiler (gcc/clang/cc) found on PATH")


# =============================================================================
# Gate 1: Static Zero-Malloc Audit across ALL csrc/*.h + core C runtime/compiler
# =============================================================================

def gate_zero_malloc_audit() -> bool:
    headers = sorted(CSRC_DIR.glob("*.h"))
    core_c = [
        CSRC_DIR / "zclang_std_shim.c",
        CSRC_DIR / "zclang_ffi_helpers.c",
        REPO_ROOT / "native_zc" / "zc_native.c",
    ]
    files = headers + [p for p in core_c if p.is_file()]
    if not headers:
        print("[FAIL] --zero-malloc-audit: no csrc/*.h headers discovered!", file=sys.stderr)
        return False

    pat = re.compile(r"\b(malloc|calloc|realloc|free)\s*\(")
    violations: list[str] = []
    for path in files:
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_c_comments(raw)
        for m in pat.finditer(cleaned):
            line_no = cleaned[: m.start()].count("\n") + 1
            rel = path.relative_to(REPO_ROOT)
            violations.append(f"  {rel}:{line_no}: forbidden heap call `{m.group(0)}`")

    if violations:
        print(
            f"[FAIL] --zero-malloc-audit: found {len(violations)} forbidden heap call(s):",
            file=sys.stderr,
        )
        print("\n".join(violations), file=sys.stderr)
        return False

    print(
        f"[PASS] --zero-malloc-audit: 0 heap calls across ALL {len(headers)} csrc/*.h "
        f"headers + {len(files) - len(headers)} core C files ({len(files)} total)."
    )
    return True


# =============================================================================
# Gate 2: Runtime Linker Trap (--wrap=malloc,calloc,realloc,free -> abort())
# =============================================================================

WRAP_TRAP_C = r"""
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

static void zc_wrap_die(const char *msg, size_t len) {
    ssize_t ignored = write(2, msg, len);
    (void)ignored;
    abort();
}

/* Disable glibc lazy stdio buffer malloc() when stdout/stderr is piped. */
__attribute__((constructor))
static void zc_wrap_disable_stdio_buf(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);
}

void *__wrap_malloc(size_t sz) {
    (void)sz;
    static const char m[] = "FATAL [zc_wrap_malloc]: forbidden malloc()!\n";
    zc_wrap_die(m, sizeof(m) - 1u);
    return NULL;
}

void *__wrap_calloc(size_t n, size_t sz) {
    (void)n; (void)sz;
    static const char m[] = "FATAL [zc_wrap_malloc]: forbidden calloc()!\n";
    zc_wrap_die(m, sizeof(m) - 1u);
    return NULL;
}

void *__wrap_realloc(void *p, size_t sz) {
    (void)p; (void)sz;
    static const char m[] = "FATAL [zc_wrap_malloc]: forbidden realloc()!\n";
    zc_wrap_die(m, sizeof(m) - 1u);
    return NULL;
}

void __wrap_free(void *p) {
    if (p != NULL) {
        static const char m[] = "FATAL [zc_wrap_malloc]: forbidden free()!\n";
        zc_wrap_die(m, sizeof(m) - 1u);
    }
}

void *__wrap_sbrk(intptr_t inc) {
    if (inc != 0) {
        static const char m[] = "FATAL [zc_wrap_malloc]: forbidden sbrk()!\n";
        zc_wrap_die(m, sizeof(m) - 1u);
    }
    return (void *)(-1);
}

int __wrap_brk(void *addr) {
    (void)addr;
    static const char m[] = "FATAL [zc_wrap_malloc]: forbidden brk()!\n";
    zc_wrap_die(m, sizeof(m) - 1u);
    return -1;
}
"""

WRAP_NEGATIVE_PROBE_C = r"""
#include <stdlib.h>
int main(void) {
    volatile void *p = malloc(16u);
    return p == NULL ? 1 : 0;
}
"""

WRAP_NEGATIVE_STRDUP_PROBE_C = r"""
#define _POSIX_C_SOURCE 200809L
#include <string.h>
int main(void) {
    volatile char *p = strdup("zc-heap-probe");
    return p == NULL ? 1 : 0;
}
"""

WRAP_NEGATIVE_SBRK_PROBE_C = r"""
#define _DEFAULT_SOURCE
#include <unistd.h>
int main(void) {
    volatile void *p = sbrk(4096);
    return p == (void *)(-1) ? 1 : 0;
}
"""


def gate_wrap_malloc_test(cc_pref: str | None = None) -> bool:
    if not sys.platform.startswith("linux"):
        print(f"[SKIP] --wrap-malloc-test: ld `--wrap` trap requires Linux ELF (platform={sys.platform}).")
        return True

    cc = find_c_compiler(cc_pref)
    wrap_flags = ["-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free,--wrap=sbrk,--wrap=brk"]
    t0 = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="zc_wrap_malloc_") as td:
        tdp = Path(td)
        trap_c = tdp / "wrap_trap.c"
        trap_o = tdp / "wrap_trap.o"
        trap_c.write_text(WRAP_TRAP_C, encoding="utf-8")

        r = subprocess.run(
            [cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(trap_c), "-o", str(trap_o)],
            capture_output=True,
            text=True,
        )
        if r.returncode != 0:
            print(f"[FAIL] --wrap-malloc-test: failed to compile trap.o:\n{r.stderr}", file=sys.stderr)
            return False

        # Negative self-checks: prove direct malloc() and sbrk() traps abort.
        for label, src_text, needle, link_extra in [
            ("malloc", WRAP_NEGATIVE_PROBE_C, "forbidden malloc()", []),
            ("sbrk", WRAP_NEGATIVE_SBRK_PROBE_C, "forbidden sbrk()", []),
        ]:
            probe_c = tdp / f"neg_{label}.c"
            probe_bin = tdp / f"neg_{label}"
            probe_c.write_text(src_text, encoding="utf-8")
            r = subprocess.run(
                [cc, "-std=c11", "-O0", str(probe_c), str(trap_o), *wrap_flags, *link_extra, "-o", str(probe_bin)],
                capture_output=True,
                text=True,
            )
            if r.returncode != 0:
                print(f"[FAIL] --wrap-malloc-test: failed to link negative {label} probe:\n{r.stderr}", file=sys.stderr)
                return False
            rp = subprocess.run([str(probe_bin)], capture_output=True, text=True)
            if rp.returncode == 0 or needle not in rp.stderr:
                print(
                    f"[FAIL] --wrap-malloc-test: negative {label} probe did NOT abort as expected! "
                    f"rc={rp.returncode} stderr={rp.stderr!r}",
                    file=sys.stderr,
                )
                return False

        # Optional -static probe catching libc-internal malloc (strdup).
        static_status = "NOT TESTED (no static libc)"
        strdup_c = tdp / "neg_strdup.c"
        strdup_bin = tdp / "neg_strdup_static"
        strdup_c.write_text(WRAP_NEGATIVE_STRDUP_PROBE_C, encoding="utf-8")
        rs = subprocess.run(
            [cc, "-std=c11", "-O0", "-static", str(strdup_c), str(trap_o), *wrap_flags, "-o", str(strdup_bin)],
            capture_output=True,
            text=True,
        )
        if rs.returncode == 0:
            rps = subprocess.run([str(strdup_bin)], capture_output=True, text=True)
            if rps.returncode == 0 or "forbidden malloc()" not in rps.stderr:
                print(
                    f"[FAIL] --wrap-malloc-test: -static strdup probe did NOT abort as expected! "
                    f"rc={rps.returncode} stderr={rps.stderr!r}",
                    file=sys.stderr,
                )
                return False
            static_status = "PASS (-static strdup trapped via write(2))"
        print(f"  [INFO] static libc probe: {static_status}")

        passed = 0
        for name in WRAP_MALLOC_TARGETS:
            src = CSRC_DIR / f"{name}.c"
            if not src.is_file():
                print(f"[FAIL] --wrap-malloc-test: missing {src}", file=sys.stderr)
                return False
            out_bin = tdp / name
            cmd = [
                cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-UNDEBUG",
                "-pthread",
                f"-I{CSRC_DIR}", str(src), str(trap_o), *wrap_flags, "-lm", "-o", str(out_bin),
            ]
            rc = subprocess.run(cmd, capture_output=True, text=True)
            if rc.returncode != 0:
                print(f"[FAIL] --wrap-malloc-test: build failed for {name}:\n{rc.stderr}", file=sys.stderr)
                return False
            rr = subprocess.run([str(out_bin)], capture_output=True, text=True, timeout=60)
            if rr.returncode != 0:
                print(
                    f"[FAIL] --wrap-malloc-test: {name} triggered heap trap or failed (rc={rr.returncode}):\n"
                    f"{rr.stderr}\n{rr.stdout}",
                    file=sys.stderr,
                )
                return False
            passed += 1
            print(f"  [OK] {name} (0 dynamic heap/brk allocations runtime-verified)")

    dt = time.monotonic() - t0
    print(
        f"[PASS] --wrap-malloc-test: {passed}/{len(WRAP_MALLOC_TARGETS)} binaries + "
        f"negative probes (malloc, sbrk; static={static_status}) passed with {cc} in {dt:.2f}s."
    )
    return True


# =============================================================================
# Gate 3: Strict Lean 4.36.0 Verification (-DwarningAsError=true, 0 sorry, axioms)
# =============================================================================

FORBIDDEN_LEAN_TOKEN_RE = re.compile(
    r"\b(sorry|sorryAx|native_decide|bv_decide|nativeEqTrue|trustEvalAsAxioms|admit)\b"
)


def check_lean_forbidden_tokens(raw: str) -> str | None:
    """Return the first forbidden Lean proof-bypass token in executable code, or None."""
    code_only = strip_lean_comments_and_strings(raw)
    m = FORBIDDEN_LEAN_TOKEN_RE.search(code_only)
    if m is not None:
        return m.group(1)
    return None


def _verify_one_lean_file(lean_bin: str, path: Path) -> tuple[str, bool, float, int, str]:
    t0 = time.monotonic()
    raw = path.read_text(encoding="utf-8")
    bad_tok = check_lean_forbidden_tokens(raw)
    if bad_tok is not None:
        return (path.name, False, time.monotonic() - t0, 0, f"forbidden `{bad_tok}` found in Lean source")

    r = subprocess.run(
        [lean_bin, "-DwarningAsError=true", str(path)],
        capture_output=True,
        text=True,
        cwd=str(REPO_ROOT),
    )
    dt = time.monotonic() - t0
    combined = (r.stdout or "") + ("\n" + r.stderr if r.stderr else "")

    if r.returncode != 0:
        return (path.name, False, dt, 0, f"lean exited {r.returncode}:\n{combined.strip()[:1200]}")

    if "sorryAx" in combined or "declaration uses 'sorry'" in combined:
        return (path.name, False, dt, 0, f"sorryAx detected in Lean output:\n{combined.strip()[:800]}")

    axiom_checks = 0
    for line in combined.splitlines():
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if m:
            axiom_checks += 1
            axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
            disallowed = axioms - ALLOWED_LEAN_AXIOMS
            if disallowed:
                return (
                    path.name,
                    False,
                    dt,
                    axiom_checks,
                    f"disallowed axioms {sorted(disallowed)} in `{line.strip()}`",
                )

    if axiom_checks == 0:
        return (
            path.name,
            False,
            dt,
            0,
            "0 `#print axioms` checks found (every Lean module must audit its theorems)",
        )

    return (path.name, True, dt, axiom_checks, "")


def gate_lean_strict(jobs: int | None = None) -> bool:
    lean_bin = find_lean_binary()
    if not lean_bin:
        print("[FAIL] --lean-strict: Lean 4.36.0 binary not found (set LEAN_BIN or install elan).", file=sys.stderr)
        return False

    lean_files = sorted(LEAN_DIR.glob("*.lean"))
    if not lean_files:
        print("[FAIL] --lean-strict: no lean4/*.lean files discovered!", file=sys.stderr)
        return False

    workers = jobs if jobs and jobs > 0 else min(4, max(1, (os.cpu_count() or 2)))
    print(f"[INFO] --lean-strict: checking {len(lean_files)} lean4/*.lean modules with `-DwarningAsError=true` (workers={workers})...")
    t0 = time.monotonic()

    results: list[tuple[str, bool, float, int, str]] = []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        fut_map = {ex.submit(_verify_one_lean_file, lean_bin, f): f for f in lean_files}
        for fut in as_completed(fut_map):
            results.append(fut.result())

    results.sort(key=lambda x: x[0])
    failures = [res for res in results if not res[1]]
    total_axioms = sum(res[3] for res in results)

    for name, ok, dt, ax_cnt, msg in results:
        if ok:
            print(f"  [OK] {name:42s} ({dt:.2f}s, {ax_cnt} axiom checks)")
        else:
            print(f"  [FAIL] {name:40s} ({dt:.2f}s): {msg}", file=sys.stderr)

    # Verify SHA-256 generator header parity for ALL THREE *Gen.lean modules
    gen_pairs = [
        ("ZcZeroCopyValidatorGen.lean", "zc_zerocopy_validator_gen.h"),
        ("ZcFarkasCertGen.lean", "zc_farkas_cert_gen.h"),
        ("ZcMagicDivGen.lean", "zc_magic_div_gen.h"),
    ]
    for gen_lean_name, gen_hdr_name in gen_pairs:
        gen_file = LEAN_DIR / gen_lean_name
        gen_hdr = CSRC_DIR / gen_hdr_name
        if not gen_file.is_file() or not gen_hdr.is_file():
            print(
                f"[FAIL] --lean-strict: missing generator pair ({gen_lean_name} / {gen_hdr_name})",
                file=sys.stderr,
            )
            return False
        rg = subprocess.run(
            [lean_bin, "--run", str(gen_file), "--check", str(gen_hdr)],
            capture_output=True,
            text=True,
            cwd=str(REPO_ROOT),
        )
        if rg.returncode != 0:
            print(
                f"[FAIL] --lean-strict: {gen_lean_name} --check failed:\n{rg.stdout}\n{rg.stderr}",
                file=sys.stderr,
            )
            return False

    dt_all = time.monotonic() - t0
    if failures:
        print(
            f"[FAIL] --lean-strict: {len(failures)}/{len(lean_files)} Lean modules failed in {dt_all:.2f}s.",
            file=sys.stderr,
        )
        return False

    print(
        f"[PASS] --lean-strict: ALL {len(lean_files)}/{len(lean_files)} Lean 4.36.0 modules "
        f"clean (-DwarningAsError=true, 0 sorry, {total_axioms} axiom checks <= std axioms) in {dt_all:.2f}s."
    )
    return True


# =============================================================================
# Gate 4: Auto-Discover & Run ALL tests/test_*.py
# =============================================================================

def _classify_portable_skip(test_file: Path, lean_available: bool) -> str | None:
    """Return skip reason under --portable-only, or None if the test should run."""
    name = test_file.name
    if sys.platform != "linux" and name in LINUX_ONLY_TESTS:
        return f"Linux-only runtime/kernel harness on {sys.platform}"

    txt = test_file.read_text(encoding="utf-8")
    if not lean_available and (
        "find_lean(" in txt or "leanprover--lean4" in txt or "LEAN_DIR" in txt and "subprocess" in txt
    ):
        return "requires Lean 4.36.0 toolchain (verified in lean4-parity job)"

    if sys.platform == "win32":
        if "import resource" in txt:
            return "needs POSIX rlimits (verified on Linux/macOS CI)"
        if "fsanitize" in txt or '"gcc"' in txt or "'gcc'" in txt or '"cc"' in txt or "'cc'" in txt:
            return "invokes POSIX cc/gcc sanitizer flags (verified on Linux/macOS CI)"
    return None


def gate_run_tests_dir(portable_only: bool = False, timeout_s: int = 180) -> bool:
    test_files = sorted(TESTS_DIR.glob("test_*.py"))
    if not test_files:
        print("[FAIL] --run-tests-dir: no tests/test_*.py files discovered!", file=sys.stderr)
        return False

    lean_available = find_lean_binary() is not None
    if not portable_only and not sys.platform.startswith("linux"):
        print(
            f"[WARN] --run-tests-dir running full suite on non-Linux platform ({sys.platform}); "
            "pass --portable-only if OS-specific tests should be filtered."
        )

    passed = 0
    skipped = 0
    failed: list[tuple[str, int, str]] = []
    t0_all = time.monotonic()

    for tf in test_files:
        if portable_only:
            reason = _classify_portable_skip(tf, lean_available)
            if reason:
                skipped += 1
                print(f"  [SKIP] {tf.name:36s} ({reason})")
                continue

        t0 = time.monotonic()
        try:
            r = subprocess.run(
                [sys.executable, "-B", str(tf)],
                capture_output=True,
                text=True,
                cwd=str(REPO_ROOT),
                timeout=timeout_s,
            )
            dt = time.monotonic() - t0
            if r.returncode == 0:
                passed += 1
                print(f"  [OK]   {tf.name:36s} ({dt:.2f}s)")
            else:
                out = ((r.stdout or "") + "\n" + (r.stderr or "")).strip()
                err = (r.stderr or "").strip()
                # An assertion often quotes a whole source file: its first lines say what failed.
                at = err.find("Traceback (most recent call last)")
                head = err[at:at + 2500] + "\n[...]\n" if at >= 0 and len(out) > 1200 else ""
                named = [ln for ln in err.splitlines() if ln.startswith(("FAIL: ", "ERROR: "))]
                head = "".join(ln + "\n" for ln in named[:20]) + head
                tail = head + out[-1200:]
                failed.append((tf.name, r.returncode, tail))
                print(f"  [FAIL] {tf.name:36s} (rc={r.returncode}, {dt:.2f}s)", file=sys.stderr)
        except subprocess.TimeoutExpired:
            dt = time.monotonic() - t0
            failed.append((tf.name, -1, f"Timed out after {timeout_s}s"))
            print(f"  [FAIL] {tf.name:36s} (TIMEOUT after {dt:.1f}s)", file=sys.stderr)

    dt_total = time.monotonic() - t0_all
    if failed:
        print(f"\n[FAIL] --run-tests-dir: {len(failed)} test suite(s) failed:", file=sys.stderr)
        for name, rc, tail in failed:
            print(f"--- {name} (rc={rc}) ---\n{tail}\n", file=sys.stderr)
        return False

    if not portable_only and skipped > 0:
        print(f"[FAIL] --run-tests-dir: unexpected {skipped} skip(s) in strict mode!", file=sys.stderr)
        return False

    print(
        f"[PASS] --run-tests-dir: {passed} passed, {skipped} skipped, 0 failed "
        f"(out of {len(test_files)} tests/test_*.py) in {dt_total:.2f}s."
    )
    return True


# =============================================================================
# Gate 5: Real `rustc` Compilation Check on `zc bridge` Generated `.rs` Bindings
# =============================================================================

BRIDGE_SAMPLE_ZC = """\
pub enum Status: u8 {
    Ok = 0,
    BadLen = 1,
    BadTag = 2,
}

pub flags Perms: u8 {
    Read = 1,
    Write = 2,
    Exec = 4,
}

pub extern struct PacketHdr {
    seq: u64,
    len: u32,
    status: u32,
    vals: [u32; 4],
}

pub packed struct WireTag {
    ver: u8,
    kind: u8,
    port: u16,
}

pub linear struct Lease {
    fd: i64,
}

pub fn process_packet(
    inp: const u8[],
    scratch: u8[],
    hdr: &PacketHdr,
    perms: Perms,
    st: Status,
) -> u64 ! i32 {
    if perms.bits() == 0u8 {
        return Err(-1i32)
    }
    if st == Status.BadLen {
        return Err(-2i32)
    }
    if inp.len == 0 || scratch.len == 0 {
        return Err(-3i32)
    }
    hdr.len = u32(inp.len)
    scratch[0] = inp[0]
    return Ok(hdr.seq + u64(inp.len))
}

pub fn find_seq(hdr: PacketHdr) -> ?u64 {
    if hdr.seq == 0u64 {
        return None
    }
    return Some(hdr.seq)
}

pub fn transfer_lease(own l: Lease) -> Lease {
    return l
}
"""

BRIDGE_SAMPLE_H = """\
#ifndef ZC_CI_DSP_H
#define ZC_CI_DSP_H
#include <stddef.h>
#include <stdint.h>

typedef struct DspCfg {
    uint32_t rate;
    uint32_t channels;
} DspCfg;

int32_t dsp_mix(
    float * restrict out_buf,
    size_t out_len,
    const float * restrict in_buf,
    size_t in_len,
    int64_t * restrict out_energy
);

int32_t validate_stream(
    const uint8_t * restrict data,
    size_t data_len,
    const DspCfg * restrict cfg
);
#endif
"""


def gate_check_rustc_bridge(require_rustc: bool = False) -> bool:
    rustc = shutil.which("rustc")
    if require_rustc and not rustc:
        print("[FAIL] --check-rustc-bridge: `rustc` not found on PATH (--require-rustc set).", file=sys.stderr)
        return False

    cases = [
        ("zc_inproc", "packet.zc", BRIDGE_SAMPLE_ZC, "inproc"),
        ("zc_shm_untrusted", "packet.zc", BRIDGE_SAMPLE_ZC, "shm-untrusted"),
        ("h_inproc", "dsp.h", BRIDGE_SAMPLE_H, "inproc"),
        ("h_shm_untrusted", "dsp.h", BRIDGE_SAMPLE_H, "shm-untrusted"),
    ]

    compiled_count = 0
    with tempfile.TemporaryDirectory(prefix="zc_rustc_bridge_") as td:
        tdp = Path(td)
        for label, fname, content, mode in cases:
            in_path = tdp / fname
            in_path.write_text(content, encoding="utf-8")
            out_rs = tdp / f"{label}.rs"
            out_cert = tdp / f"{label}_cert.json"

            cmd = [
                sys.executable, "-B", str(BIN_ZC), "bridge", str(in_path),
                "--mode", mode,
                "--emit-rust", str(out_rs),
                "--emit-cert", str(out_cert),
            ]
            r = subprocess.run(cmd, capture_output=True, text=True, cwd=str(REPO_ROOT))
            if r.returncode != 0:
                print(
                    f"[FAIL] --check-rustc-bridge: `zc bridge` failed for {label} (rc={r.returncode}):\n"
                    f"{r.stdout}\n{r.stderr}",
                    file=sys.stderr,
                )
                return False

            if not out_rs.is_file() or out_rs.stat().st_size < 64:
                print(f"[FAIL] --check-rustc-bridge: empty Rust output for {label}", file=sys.stderr)
                return False

            cert = json.loads(out_cert.read_text(encoding="utf-8"))
            if cert.get("status") != "VERIFIED":
                print(f"[FAIL] --check-rustc-bridge: cert status != VERIFIED for {label}: {cert}", file=sys.stderr)
                return False

            if rustc:
                out_rlib = tdp / f"lib{label}.rlib"
                rr = subprocess.run(
                    [
                        rustc,
                        "--crate-type=lib",
                        "--edition=2021",
                        "--crate-name", label,
                        str(out_rs),
                        "-o", str(out_rlib),
                    ],
                    capture_output=True,
                    text=True,
                )
                if rr.returncode != 0:
                    print(
                        f"[FAIL] --check-rustc-bridge: `rustc` rejected {label}.rs:\n{rr.stderr}",
                        file=sys.stderr,
                    )
                    return False
                compiled_count += 1
                print(f"  [OK] {label:18s} -> zc bridge VERIFIED + rustc --edition=2021 PASS")
            else:
                print(f"  [OK] {label:18s} -> zc bridge VERIFIED (rustc not installed locally)")

    if rustc:
        ver = subprocess.run([rustc, "--version"], capture_output=True, text=True).stdout.strip()
        print(f"[PASS] --check-rustc-bridge: {compiled_count}/{len(cases)} generated Rust bindings compiled cleanly with `{ver}`.")
    else:
        print(
            f"[PASS] --check-rustc-bridge: {len(cases)}/{len(cases)} bridge bindings generated & certified "
            "(real `rustc` compile skipped locally because `rustc` is not on PATH)."
        )
    return True


# =============================================================================
# Gate 6: Documentation Truth & Canonical Zero-`mut` Hero Snippet Audit
# =============================================================================

def gate_check_docs_truth() -> bool:
    if not README_PATH.is_file():
        print("[FAIL] --check-docs-truth: README.md missing!", file=sys.stderr)
        return False

    readme = README_PATH.read_text(encoding="utf-8")
    actual_lean = len(list(LEAN_DIR.glob("*.lean")))
    actual_hdrs = len(list(CSRC_DIR.glob("*.h")))
    actual_stdlib = len(list(STDLIB_DIR.glob("*.zc")))
    actual_gen = sum(
        1
        for p in CSRC_DIR.glob("*_gen.h")
        if "AUTO-GENERATED BY LEAN" in p.read_text(encoding="utf-8")[:512]
    )

    errors: list[str] = []

    def check_count(label: str, pattern: str, actual: int) -> None:
        matches = re.findall(pattern, readme)
        if not matches:
            errors.append(f"README.md missing explicit count matching `{pattern}` for {label} (actual={actual})")
            return
        for raw_num in matches:
            reported = int(raw_num)
            if reported != actual:
                errors.append(f"README.md reports {reported} {label}, but actual repo has {actual}!")

    check_count("Lean 4.36.0 modules", r"\b(\d+)\s+standalone\s+pure\s+Lean\s+4\.36\.0\s+Core\s+(?:proof\s+)?modules", actual_lean)
    check_count("C11 runtime headers", r"\b(\d+)\s+header-only\s+C11\s+runtime\s+(?:engines|headers)", actual_hdrs)
    check_count("stdlib .zc modules", r"\b(\d+)\s+zero-malloc\s+standard\s+library\s+modules", actual_stdlib)
    check_count("SHA-256 generated headers", r"\b(\d+)\s+SHA-256\s+verified\s+Lean-generated\s+C11\s+headers", actual_gen)

    # Check README hero ```zc ... ``` snippet: zero `mut`, zero legacy syntax, passes zclang strict syntax!
    zc_blocks = re.findall(r"```zc\s*\n(.*?)```", readme, flags=re.S)
    if not zc_blocks:
        errors.append("README.md missing ```zc``` hero code block!")
    else:
        hero = zc_blocks[0]
        legacy_checks = [
            (r"\bmut\b", "legacy `mut` keyword"),
            (r"\blet\b", "legacy `let` keyword"),
            (r"\bSlice<", "legacy `Slice<T>`"),
            (r"\bMutSlice<", "legacy `MutSlice<T>`"),
            (r"\bResult<", "legacy `Result<T, E>`"),
            (r"\bptr<", "legacy `ptr<T>`"),
            (r"\bmatch\b", "legacy `match` keyword"),
            (r"\bbreak\b", "legacy `break` keyword"),
            (r"\bcontinue\b", "legacy `continue` keyword"),
            (r"::", "legacy `::` operator"),
        ]
        for pat, desc in legacy_checks:
            if re.search(pat, hero):
                errors.append(f"README.md hero ```zc``` snippet contains {desc}!")

        # Full frontend compile check (strict-syntax, import resolution, typecheck, QTT, AARA) on the hero snippet!
        sys.path.insert(0, str(REPO_ROOT))
        try:
            from zclang.driver import compile_source

            rc_hero, _, _, _ = compile_source(
                hero,
                filename="README.md#hero",
                check_only=True,
                strict_syntax=True,
            )
            if rc_hero != 0:
                errors.append(f"README.md hero ```zc``` snippet failed compile_source(check_only=True): rc={rc_hero}")
        except Exception as exc:
            errors.append(f"README.md hero ```zc``` snippet failed zclang full frontend check: {exc}")

    # Verify reported Windows MSVC target count matches `.github/workflows/zc_ci.yml`
    ci_yml = REPO_ROOT / ".github" / "workflows" / "zc_ci.yml"
    if ci_yml.is_file():
        ci_txt = ci_yml.read_text(encoding="utf-8")
        m_msvc = re.search(r"\$msvcTargets\s*=\s*@\(([^)]*)\)", ci_txt, flags=re.S)
        if m_msvc:
            actual_msvc_targets = len(re.findall(r'"([^"]+)"', m_msvc.group(1)))
            m_readme_msvc = re.findall(r"\b(\d+)\s+portable\s+C11\s+targets\s+on\s+Windows\s+MSVC", readme)
            for raw_n in m_readme_msvc:
                if int(raw_n) != actual_msvc_targets:
                    errors.append(
                        f"README.md reports {raw_n} portable C11 targets on Windows MSVC, "
                        f"but .github/workflows/zc_ci.yml has {actual_msvc_targets} in $msvcTargets!"
                    )

    # Honest trust boundary check: README must explicitly state frontend is tested, not formally verified.
    if "not formally verified" not in readme.lower():
        errors.append("README.md must explicitly state that the ZC compiler frontend is tested, not formally verified.")

    if errors:
        print("[FAIL] --check-docs-truth:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return False

    print(
        f"[PASS] --check-docs-truth: README.md exact counts verified "
        f"(lean4={actual_lean}, csrc_h={actual_hdrs}, gen_h={actual_gen}, stdlib={actual_stdlib}) "
        "+ hero snippet zero-`mut` & strict-syntax parsed!"
    )
    return True


def strip_lean_comments_keep_strings(text: str) -> str:
    """Strip Lean 4 nested `/- ... -/` and `--` comments while preserving string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == '"':
            in_string = True
        out.append(ch)
        i += 1
    return "".join(out)


def _git_list_dir(ref: str, directory: str) -> list[str]:
    r = subprocess.run(
        ["git", "ls-tree", "-r", "--name-only", ref, directory],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        return []
    return sorted(line.strip() for line in r.stdout.splitlines() if line.strip())


def _git_show_file(ref: str, rel_path: str) -> bytes | None:
    r = subprocess.run(
        ["git", "show", f"{ref}:{rel_path}"],
        cwd=str(REPO_ROOT),
        capture_output=True,
    )
    if r.returncode != 0:
        return None
    return r.stdout


def gate_lean_env_diff(base_ref: str, head_ref: str) -> bool:
    """Fail closed if Lean toolchain, comment-stripped Lean code, or csrc/*_gen.h changed."""
    import hashlib

    diffs: list[str] = []

    base_tc = _git_show_file(base_ref, "lean-toolchain")
    head_tc = _git_show_file(head_ref, "lean-toolchain")
    if base_tc != head_tc:
        diffs.append("lean-toolchain changed or added/removed")

    lean_paths = sorted(
        set(p for p in _git_list_dir(base_ref, "lean4") if p.endswith(".lean"))
        | set(p for p in _git_list_dir(head_ref, "lean4") if p.endswith(".lean"))
    )
    for rel in lean_paths:
        b = _git_show_file(base_ref, rel)
        h = _git_show_file(head_ref, rel)
        if b is None or h is None:
            diffs.append(f"{rel}: added or removed")
            continue
        bn = "\n".join(ln.rstrip() for ln in strip_lean_comments_keep_strings(b.decode("utf-8")).splitlines() if ln.strip())
        hn = "\n".join(ln.rstrip() for ln in strip_lean_comments_keep_strings(h.decode("utf-8")).splitlines() if ln.strip())
        if hashlib.sha256(bn.encode("utf-8")).digest() != hashlib.sha256(hn.encode("utf-8")).digest():
            diffs.append(f"{rel}: executable Lean source or string literal changed")

    gen_paths = sorted(
        set(p for p in _git_list_dir(base_ref, "csrc") if p.endswith("_gen.h"))
        | set(p for p in _git_list_dir(head_ref, "csrc") if p.endswith("_gen.h"))
    )
    for rel in gen_paths:
        b = _git_show_file(base_ref, rel)
        h = _git_show_file(head_ref, rel)
        if b != h:
            diffs.append(f"{rel}: generated header changed")

    if diffs:
        print(f"[FAIL] --lean-env-diff {base_ref} {head_ref}: {len(diffs)} change(s):", file=sys.stderr)
        for d in diffs:
            print(f"  - {d}", file=sys.stderr)
        return False

    print(
        f"[PASS] --lean-env-diff {base_ref} {head_ref}: 0 changes across "
        f"lean-toolchain, {len(lean_paths)} lean4/*.lean, and {len(gen_paths)} csrc/*_gen.h."
    )
    return True


def main() -> int:
    ap = argparse.ArgumentParser(description="ZC auto-discovering honest CI gatekeeper.")
    ap.add_argument("--zero-malloc-audit", action="store_true", help="Static zero-malloc audit across all csrc/*.h + core C files.")
    ap.add_argument("--wrap-malloc-test", action="store_true", help="Runtime --wrap=malloc abort trap on core C11 test binaries (Linux).")
    ap.add_argument("--lean-strict", action="store_true", help="Strict Lean 4.36.0 verification across all lean4/*.lean.")
    ap.add_argument("--lean-env-diff", nargs=2, metavar=("BASE", "HEAD"), default=None, help="Fail closed if lean-toolchain, lean4/*.lean (comment-stripped), or csrc/*_gen.h changed.")
    ap.add_argument("--run-tests-dir", action="store_true", help="Auto-discover and run all tests/test_*.py.")
    ap.add_argument("--check-rustc-bridge", action="store_true", help="Generate & rustc-compile `zc bridge` Rust bindings.")
    ap.add_argument("--check-docs-truth", action="store_true", help="Verify README.md counts, trust boundaries & zero-mut hero snippet.")
    ap.add_argument("--all", action="store_true", help="Run all verification gates.")
    ap.add_argument("--portable-only", action="store_true", help="With --run-tests-dir: filter out Linux/Lean-only tests on macOS/Windows.")
    ap.add_argument("--require-rustc", action="store_true", help="With --check-rustc-bridge: fail if `rustc` is not installed.")
    ap.add_argument("--cc", default=None, help="C11 compiler for --wrap-malloc-test (default: gcc/clang/cc).")
    ap.add_argument("--jobs", type=int, default=None, help="Worker count for --lean-strict.")
    ap.add_argument("--timeout", type=int, default=180, help="Per-test timeout in seconds for --run-tests-dir.")
    args = ap.parse_args()

    selected = any([
        args.zero_malloc_audit,
        args.wrap_malloc_test,
        args.lean_strict,
        args.lean_env_diff is not None,
        args.run_tests_dir,
        args.check_rustc_bridge,
        args.check_docs_truth,
        args.all,
    ])
    if not selected:
        ap.print_help()
        return 2

    ok = True
    if args.all or args.zero_malloc_audit:
        ok = gate_zero_malloc_audit() and ok
    if args.all or args.wrap_malloc_test:
        ok = gate_wrap_malloc_test(cc_pref=args.cc) and ok
    if args.all or args.lean_strict:
        ok = gate_lean_strict(jobs=args.jobs) and ok
    if args.lean_env_diff is not None:
        ok = gate_lean_env_diff(args.lean_env_diff[0], args.lean_env_diff[1]) and ok
    if args.all or args.run_tests_dir:
        ok = gate_run_tests_dir(portable_only=args.portable_only, timeout_s=args.timeout) and ok
    if args.all or args.check_rustc_bridge:
        ok = gate_check_rustc_bridge(require_rustc=args.require_rustc) and ok
    if args.all or args.check_docs_truth:
        ok = gate_check_docs_truth() and ok

    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
