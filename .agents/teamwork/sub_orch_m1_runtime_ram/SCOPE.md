# Milestone M1 Decomposition — `SCOPE.md`

## Assessment
Milestone M1 touches 10–12 files across two cohesive layers:
1. **C11 Runtime, Shim, Peak-RAM Internals & Baseline Fixes** (9–10 files in `csrc/` + `tests/test_compiler_core.py`), including major modularization and new OS/net/fs primitives in `csrc/zclang_std_shim.c` (4,245 lines) and runtime header changes across 5 headers.
2. **Honest Memory Benchmark Suite** (`benchmarks/zc_vs_c_vs_rust.py`, 103 KB), which depends directly on M1a's runtime optimizations (`zc_std_print_i64`, `ZcSwissMap` merged region, `zc_boot_arena_carve_aligned`) to run and report truthful post-optimization numbers.

Therefore, M1 is decomposed into **2 sequential sub-milestones** run as distinct full Iteration Loops (3 Explorers -> 1 Worker -> Parallel Wave of 2 Reviewers + 2 Challengers + 1 Forensic Auditor -> Gate):

---

## Sub-Milestone M1a — Baseline CI Fixes, Peak-RAM C11 Runtime & Modularized Everyday C11 Shim
- **Features**: `F15`, `F27`, `F28 (csrc half)`, `F29`, `F23` + C11 unit tests.
- **Exclusive Write Ownership (M1a subset)**:
  - `csrc/zc_ai_infer.h`
  - `csrc/zc_supercore.h` (discovered by Explorer 1: genuine `acq_rel` `helper_ready` handshake + initial prime for F15b)
  - `csrc/test_supercore.c`
  - `tests/test_compiler_core.py`
  - `csrc/zclang_std_shim.c`
  - `csrc/zclang_std_shim_inline.h`
  - `csrc/zc_vmem.h`
  - `csrc/zc_amac.h` (discovered by Explorer 3: 9 direct `m->ctrl.base`/`m->slots.base` accesses updated in lockstep with `ZcSwissMap`)
  - `csrc/zc_inplace_mutation.h`
  - `csrc/zc_packed_compact.h`
  - `csrc/zc_boot_arena.h`
  - Existing `csrc/test_*.c` test files (`test_ai_infer.c`, `test_zclang_rt.c`, `test_vmem.c`, `test_inplace_mutation.c`, `test_packed_compact.c`, `test_boot_arena.c`) — DO NOT create new `csrc/*.h` files or new CMake targets in `CMakeLists.txt` so `scripts/zc_ci_verify.py --check-docs-truth` (`59` headers, `27` MSVC targets) stays 100% green!
- **Required Independent Verification Checks (M1a Gate)**:
  1. GCC 13.3 AND Clang 18.1 CMake builds (`-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG`) + 100% `ctest -E test_zclang_e2e` pass.
  2. UBSan (`-fsanitize=undefined -fno-sanitize-recover=all -Wpedantic`) on all modified C11 tests.
  3. Dry-compile fallback check (`-DZC_SHIM_HAVE_URING_HEADER=0 -DZC_SHIM_HAVE_DATAPLANE_HEADER=0 -DZC_DMA_FORCE_NO_ATOMICS=1`) AND selective gating check (`-DZC_STD_SELECTIVE -DZC_STD_NEED_IO` verifying `.bss` drops from ~8.29 MiB to ~0 B, plus per-subsystem compilation sanity).
  4. `python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --check-docs-truth --wrap-malloc-test --cc gcc` passes 100%.
  5. `python3 -B tests/test_compiler_core.py` passes cleanly without `lean`.

---

## Sub-Milestone M1b — Honest Memory Benchmark Suite & Empirical Data (`F30`)
- **Features**: `F30` (depends on M1a Gate PASS).
- **Exclusive Write Ownership (M1b subset)**:
  - `benchmarks/zc_vs_c_vs_rust.py`
- **Scope**:
  - Look up `zc-brutal-benchmark` skill and preserve all brutal/unbiased benchmarking invariants (idiomatic C `-O3 -march=native`, idiomatic Rust `-C opt-level=3 -C target-cpu=native`, adversarial workloads retained, no DCE/inlining bias, bit-identical checksums).
  - Add clean C `wait4`/procfs measurement helper reporting `(Median ms, Peak ru_maxrss KiB, VmHWM KiB, USS KiB, Memory-Time MiB·s)` + geometric mean ratios across ZC, C, and Rust.
  - Fix `C1`'s 2 MiB over-prefault to live working set (`512 KiB` / `256 KiB` with `zc_boot_arena_carve_aligned` compact alignment).
  - Add dynamic `SwissMap` vs C vs Rust `HashMap` benchmark workload.
  - Capture verified empirical benchmark measurements (including controlled before/after evidence for `zc_std_print_i64` `fwrite` vs `printf`, `ZcSwissMap` merged region, `C1`, and selective shim `.bss`) for M1's final `handoff.md` and M5's `docs/memory_and_benchmarks.md`.
- **Required Independent Verification Checks (M1b Gate + Final M1 Gate)**:
  1. Upgraded `benchmarks/zc_vs_c_vs_rust.py` runs end-to-end cleanly (or targeted suites + full memory table verification) producing verified bit-identical checksums and non-zero, honest `(Median ms, ru_maxrss KiB, VmHWM KiB, USS KiB, MiB·s)` + geometric mean ratios across ZC, C, Rust.
  2. All M1a checks remain 100% green (no regressions, clean `git status` outside M1 owned files, zero scratch artifacts left in repo).
