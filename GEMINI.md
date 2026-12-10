# ZC Workspace Guardrails

## Repository & Git Hygiene
- Never push to a remote unless explicitly asked by the user.
- Never commit build directories, `.zc-cache/`, `out/`, `.exe`/`.obj`/`.a` binaries, or `__pycache__`.
- Any machine-generated file verified by SHA-256 against Lean 4 output (`csrc/zcvid_zerocopy_validator_gen.h`, `csrc/zcvid_farkas_cert_gen.h`, `csrc/zcvid_magic_div_gen.h`) must keep `text eol=lf` in `.gitattributes`.
- Keep `bin/zc`, `bin/zclang`, and `scripts/install.sh` executable in Git index (`100755`).

## ZC Language & Single-Compiler Invariants
- Keep `zclang/` as the single canonical compiler direction (supporting `--cc zig --target ...` and `--backend compcert`); do not grow divergent parallel frontends.
- Enforce ZC's single canonical syntax (`:=`, `const T[]`/`mut T[]`, `T ! E`, `?T`, `*T`, `switch`, `stop`/`next`, `.`): all new or edited `.zc` files must pass `--strict-syntax` (`E4002`) and `zc fmt --check`. Never introduce legacy syntax (`let`, `Slice<T>`, `MutSlice<T>`, `Result<T, E>`, `ptr<T>`, `match`, `break`, `continue`, `::`).
- Preserve the zero-borrow-checker safety model (no Rust-style `'a` lifetime annotations): rely on Law of Exclusivity (`E2012`), non-escaping slices (`E3007`), 64-bit MMU virtual address stability (`ZcVmemRegion`), static Farkas disjoint-write proofs (`E5101`/`E5102`), and lock-free `ZcSeqLock`/`ZcTripleBuf`.

## Hardware-First Data Plane & ARM64 SoC (DMA / UMA)
- Strictly separate **Control Plane** (cold setup syscalls: `open`, `mmap`, `memfd`, `socket`, `AF_XDP`) from **Data Plane** (hot path: strictly 0 syscalls, 0 `malloc`, 0 `sk_buff` via `ZcUmemChannel`, `ZcMappedFile`, `ZcVmemRegion`, `ZcHwClock`).
- Prioritize optimizations by **Amdahl's Law from slowest tier inward**: NVMe/Network (`10–100 µs`: `O_DIRECT` + high-QD `io_uring`, `disk soa`, bit-packed `u4`) → PCIe/VRAM/UMA (`1–3 µs`: sealed `memfd`/`dma-buf`, SGL, coherency sync, 32-bank SRAM) → DRAM (`60–100 ns`: 64-bit MMU reservation, pointerless `FlatTape`/`SwissMap`/`CsrGraph`) → L1/L2 (`1–4 ns`: coprime stride, magic-div, `ZC_RESTRICT`).
- Always design for **ARM64 SoCs & UMA/DMA**: query page size dynamically (`sysconf(_SC_PAGESIZE)` — 16 KiB on Apple Silicon/Asahi, 4 KiB on x86-64), never hardcode 4096 for MMU/DMA alignment, align shared hot atomics to 128 B (`ZC_PAR_CACHELINE`), use `acq_rel` on cross-thread completion signals, guard helper-thread spawns against SLC size (24–32 MiB on Apple Silicon), enforce explicit DMA coherency sync, and guard in-flight DMA buffers with `IN_FLIGHT` ownership checks (`-EBUSY` on close).

## Lean 4.36.0 Pure Core (No Mathlib)
- Compiler paths: Linux `$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`, Windows `& "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe"`.
- Pure Lean 4.36.0 Core does not provide `by_contra` or `Int.lt_or_ge`; use `by_cases` + `omega`. Normalize associative products with `Int.mul_assoc` before calling `omega`.
- Prefix unused hypotheses with `_` so compilation exits `0` with **0 warnings**, **0 `sorry`/`sorryAx`**, and `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.

## C11 & Packed-Buffer Safety
- Never cast raw pointers inside heterogeneous `uint8_t[]` buffers (`(MyStruct*)buf`); use `memcpy` into local variables and `_Alignas` (strict-aliasing safe under `-O3` and UBSan).
- Ban raw `T*` pointers inside dynamic/relocatable packed structures; store typed relative offsets or opaque handle structs.
- Every new C11 test must pass `-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG` (add `-mavx2` only on x86-64 targets) and UBSan (`-fsanitize=undefined -fno-sanitize-recover=all -Wpedantic`) with `0` warnings and `0` regressions in `ctest`, while remaining portable to Clang, MSVC, and MinGW.

## Python Exact Verification, Honesty & CI
- Standard `python` / `python3` has stdlib only (no `numpy`). Write exact checkers with `fractions.Fraction` / arbitrary-precision `int` (zero float decisions).
- Strictly separate **Lean 4 proved theorems & SHA-256 generated headers** from **tested compiler/runtime code**. Never claim the ZC frontend is CompCert-verified; always report dual baselines honestly.
- **Brutal, Unbiased Benchmarking & True Bit-Budget Honesty**: Always compare ZC against idiomatic optimized C (`gcc -O3 -march=native`) and Rust (`rustc --edition=2021 -C opt-level=3 -C target-cpu=native`), explicitly including adversarial/unfavorable workloads (compile time, binary size, no-`requires`, FP64/scalar kernels, stdlib sort/scan, worst-case rollback, raw FFI, dynamic allocation). Prevent DCE/asymmetric-inlining bias, verify bit-identical checksums, and report true effective bit-budgets (including scale/metadata overhead).
- **Bypass General Barriers via Exact Structural Hypotheses (Never Dishonestly)**: When a general-case impossibility theorem blocks an ambitious optimization, inspect exact structural special cases (e.g. 2-adic/$\mathbb{F}_p$ domains, bounded depth, non-commutative monoids, stage-order reversal) before abandoning the idea — while stating the exact domain limits honestly.
- **Verify Unfamiliar Technical Terms Before Assuming Typos**: If the user cites an unfamiliar model, library, or paper name (even if it resembles a typo), verify it via web search before correcting or reinterpreting it.
- When pushing (after explicit user request), verify live GitHub Actions multi-OS CI runs (Linux GCC/Clang, macOS ARM64, Windows MSVC/MinGW, Lean 4.36.0) rather than assuming local Linux tests guarantee portability.
