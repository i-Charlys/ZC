# Sub-Orchestrator M1 Briefing

## Mission
Deliver Milestone M1 (C11 Runtime, Peak-RAM Optimizations, Everyday C11 Shim Primitives, Baseline CI Fixes & Honest Memory Benchmarks) cleanly under strict exclusive write ownership while parallel milestones M2 and E2E Track execute concurrently.

## Critical Constraints
1. **Zero `malloc` on hot paths & shim**: Every C11 shim function uses bounded static tables/stack buffers (`--zero-malloc-audit` and `--wrap-malloc-test` MUST pass 100%).
2. **Strict C11 & Multi-OS Portability**: GCC 13.3 + Clang 18.1 `-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG`, UBSan `-fsanitize=undefined -fno-sanitize-recover=all -Wpedantic`, dry-compile fallback flags (`-DZC_SHIM_HAVE_URING_HEADER=0 -DZC_SHIM_HAVE_DATAPLANE_HEADER=0 -DZC_DMA_FORCE_NO_ATOMICS=1`), Linux/macOS ARM64 (`sysconf(_SC_PAGESIZE)` dynamic page size, 128 B hot-atomic cacheline alignment) & Windows Winsock2/MSVC/MinGW (`<64 KiB` stack frames, no raw pointer casts inside `uint8_t[]`).
3. **CI Truth Parity**: M1 cannot edit `README.md` (owned by M5). Keep `scripts/zc_ci_verify.py --zero-malloc-audit --check-docs-truth` passing (do not break `CMakeLists.txt` MSVC target count parity with `README.md`!).
4. **Interface Contracts**:
   - `PROJECT.md § Interface Contracts #1`: `-DZC_STD_SELECTIVE` / `-DZC_STD_NEED_*` + exact symbol-prefix mapping table at top of `csrc/zclang_std_shim.c` and in M1 `handoff.md`.
   - `PROJECT.md § Interface Contracts #2`: Exact signatures, types, const-correctness, and error codes for all 26 everyday stdlib C11 shim functions.
5. **No historical doc comparison** (`ORIGINAL_REQUEST.md` 2026-12-15T19:43:39Z).
6. **Scratch Discipline**: All CMake build directories and temporary binaries MUST live in `/tmp` via `mktemp -d` and be cleaned up before reporting. Zero build artifacts or `__pycache__` in `/home/antigravity/i-Charlys/ZC`.
