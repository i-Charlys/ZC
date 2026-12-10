---
name: zc-brutal-benchmark
description: >-
  Run, extend, and audit ZC's adversarial head-to-head benchmark suite against
  idiomatic C and Rust (`benchmarks/zc_vs_c_vs_rust_brutal.py`). Use when
  evaluating performance claims, diagnosing ZC vs C/Rust regressions, or adding
  new compiler/runtime benchmarks.
---

# ZC Brutal Head-to-Head Benchmark Runbook

## 1. Execution & Baselines
- Run the full suite from the repo root:
  ```bash
  python3 benchmarks/zc_vs_c_vs_rust_brutal.py
  ```
- Required compiler flags for fair baselines:
  - **C:** `gcc -O3 -march=native` (or Clang equivalent)
  - **Rust:** `rustc --edition=2021 -C opt-level=3 -C target-cpu=native` (always pass `--edition=2021`; omitting it falls back to Edition 2015)
  - **ZC:** `zclang` standard release flags without hand-tuned benchmark-only hacks.

## 2. Anti-Bias & Fairness Checklist
Before trusting or publishing any benchmark result:
1. **Include adversarial categories:** always report unfavorable workloads alongside strengths (compile time, binary size, no-`requires` loops, scalar/FP64 kernels, stdlib sorting/byte-scanning, worst-case speculative rollback, raw FFI vs SHM, dynamic allocation).
2. **Prevent Dead-Code Elimination (DCE):** never benchmark trivial `malloc+free` pairs that GCC optimizes to `0.00 ms`; keep a live batch (e.g., 4096 pointers) and feed outputs into a volatile/printed checksum.
3. **Symmetric inlining:** never apply `noinline` to C/Rust while allowing ZC to inline (or vice versa).
4. **Bit-identical checksums:** assert identical checksums across ZC, C, and Rust on every deterministic kernel.
5. **True effective bit-budgets:** for quantized/compressed kernels (e.g., `E8-240`, `RM(1,3)`, `u4`), compute and report true `bpw` including all per-block scales, codebooks, and metadata bits.
6. **ZC harness syntax notes:** ZC forbids C varargs (`printf(...)` → use a typed `zc_bench_report` helper) and uses canonical `const T[]` / `mut T[]` (strict syntax `E4002`).

## 3. Classification & Follow-Up
- Categorize every test honestly as `ZC WIN`, `TIE`, `C/RUST WIN`, or `TRADEOFF`.
- Any unexpected `C/RUST WIN` or safety failure (e.g., missed static OOB, scalar fallback, indirect per-element callback, thread-spawn overhead below SLC size) becomes a prioritized fix verified by re-running the full suite + `ctest` + `python/test_zclang_e2e.py --mode all`.
