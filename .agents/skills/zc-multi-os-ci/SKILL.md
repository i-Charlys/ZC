---
name: zc-multi-os-ci
description: >-
  Run and debug ZC's multi-OS portability and CI verification matrix (Linux GCC/Clang,
  macOS ARM64 XNU, Windows MSVC/MinGW, Lean 4.36.0). Use when editing zclang codegen,
  C11 shims/headers, CMakeLists.txt, Python E2E tests, or diagnosing live GitHub Actions CI runs.
---

# ZC Multi-OS Portability & CI Runbook

## 1. GitHub Actions Inspection & Workflow Scope
- **Workflow edits (`workflow` OAuth scope):** if the local Git credential token lacks `workflow` scope, GitHub rejects pushing edits to `.github/workflows/*.yml`; provide the exact YAML for the user to commit via GitHub Web UI, then `git pull --rebase`.
- **Inspecting live CI logs via REST API:** GitHub's `/actions/jobs/<id>/logs` returns a `302` redirect to Azure Blob Storage. Strip `Authorization: Bearer ...` on redirect (forwarding the token causes `401` from Azure Blob).

## 2. Clang `-Werror,-Wunused-function` & Codegen Safety
- GCC accepts unused `static inline` helpers in `.c` files; Clang fails under `-Werror`.
- Annotate **every** generated `static inline` helper in `zclang/codegen_c11.py` and `native_zc/zc_native.c` with `ZC_RT_UNUSED` / `ZC_UNUSED`.

## 3. macOS ARM64 / XNU Portability Rules
- **Async loopback UDP (`netisr`):** drain non-blocking UDP tests in bounded retry loops using `select()` or `sched_yield()`.
- **Thread-safe `udp_close`:** keep the non-blocking `FD_CLOEXEC` self-pipe + `poll()` wake pattern in `csrc/zclang_std_shim.c`.
- **Mach-O DWARF `#line` checks:** verify `#line` debug info on macOS via `dwarfdump --debug-line` on compiled `.o` object files.

## 4. Windows MSVC & MinGW Portability Rules
- **MSVC Release tests:** keep `/UNDEBUG` on MSVC Release test targets in `CMakeLists.txt`.
- **Missing `<stdatomic.h>` / `<pthread.h>`:** dry-compile fallback branches locally on Linux before pushing:
  ```bash
  cc -std=c11 -O2 -Wall -Wextra -Werror -UNDEBUG \
     -DZC_SHIM_HAVE_URING_HEADER=0 -DZC_SHIM_HAVE_DATAPLANE_HEADER=0 \
     -DZC_DMA_FORCE_NO_ATOMICS=1 -I csrc -c csrc/zclang_std_shim.c -o /tmp/shim_fallback.o
  ```
- **MinGW sanitizers & DWARF:** pass `sanitize="none"` (string `"none"`) on `sys.platform == "win32"` and inspect DWARF with `objdump -Wl` on `.exe`.

## 5. Lean 4.36.0 & `bin/zc` CI Rules
- Run `"$HOME/.elan/bin/elan" toolchain install leanprover/lean4:v4.36.0` explicitly in CI and export both `$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin` and `$HOME/.elan/bin`.
- Keep `bin/zc` mode `100755` (`git update-index --chmod=+x bin/zc`) and invoke via `[sys.executable, "-B", ...]`.
