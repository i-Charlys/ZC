# `compiler_zc/` — ZC v1.0 Native Self-Hosted Incremental Compiler

`compiler_zc/zc1.zc` is the **v1.0 Native Self-Hosted Compiler** of the ZC language, written in **100% pure canonical zero-`mut` ZC** with **zero `malloc`**, **zero `memset` on `uninit` I/O arenas**, **AARA/Farkas-certified static stack bounds**, and a **3-Stage Bit-Identical SHA-256 Bootstrap Fixed Point** (`Stage-0 -> zc1 -> zc2.c -> zc2 -> zc3.c` with `SHA256(zc2.c) == SHA256(zc3.c)` in **~3.9 ms**).

> **Authoritative Compiler Boundary (Honest Separation)**
> `zclang/` remains the **authoritative Stage-0 canonical compiler** (full QTT region analysis, Farkas BCE/disjoint-write proofs, Hybrid `LDL^T` + Farkas/CG contract proofs, AARA stack-bound verification, Lean 4 certificate emission, comptime, monomorphization, GPU shaders, `zc lift`, and `zc bridge`).
> `compiler_zc/zc1.zc` implements the **exact same canonical ZC v1.0 syntax** (zero syntax divergence) as a native, zero-allocation, function-level incremental compiler accessible directly through `./bin/zc --selfhost` and `./bin/zc selfhost verify|build|version`.

---

## Architecture

1. **100% Canonical Zero-`mut` ZC (`--strict-syntax` & `zc fmt --check` clean)**:
   - Uses canonical ZC v1 ergonomics throughout: `'G'`/`'\n'`/`'\xHH'` char literals, `b"..."` byte strings, `const` + single-level `&T` references, `u8[]` / `const u8[]` slices, `flags : u8`, `enum : u8`, `0..=N` inclusive ranges, and `uninit` arena buffers.
   - Zero heap allocation (`malloc`/`calloc`/`realloc` verified absent in emitted C11); total arena footprint fits in ~650 KiB of flat stack memory (`src_buf: u8[65536]`, `LexBuf`, `SymTab`, `AstArena`, `OutBuf`, `IncCache`).
   - **AARA/Farkas-Certified Static Stack Bounds**: all recursive parser, type-inference, and emitter dispatchers use direct fuel-decreasing recursion (`#[aara(n = fuel)]`), and every loop has a static upper cap, so Stage-0 AARA certifies the entire self-hosted compiler against unbounded recursion and stack overflow.

2. **Four-Pass Native Incremental Pipeline**:
   - **Pass 1 — Single-Pass Lexer (`lex_source`)**: exact line/col tracking, `//` and `/* */` comments, decimal/hex/bin/oct integers with `_` separators and width suffixes, char literals, byte strings `b"..."`, strings `"..."`, all canonical keywords & operators.
   - **Pass 2 — Top-Level Indexer & Dependency Signatures (`scan_top_level`, `compute_global_sig_hash`, `compute_dep_hashes`)**: parses top-level `const`, `struct`, `enum : uN`, `flags : uN`, and `fn` signatures into a flat `SymTab` without parsing function bodies; builds an O(1) 1024-slot L1 signature hash table.
   - **Pass 3 — Early-Cutoff DBSP-Style Content-Addressed Memoization (`IncCache`)**:
     - Computes 64-bit FNV-1a hashes for `(name_hash, sig_hash, body_hash, dep_hash)` plus module-wide `global_sig_hash`.
     - When a function body is edited without changing any top-level signature (`global_sig_hash` unchanged), every untouched function hits the O(1) open-addressed cache without AST parsing or C11 codegen — copying its cached C11 chunk directly into `OutBuf`.
     - When a `struct`/`enum`/`flags`/`const`/`fn` signature changes, `compute_dep_hashes` automatically invalidates only the functions that depend on the modified symbol while independent functions remain cached.
     - Supports both **in-memory** (`--incremental <edited.zc>`) and **persistent on-disk** (`--cache <cache_file>` via `std/mmap` LE binary codec) incremental compilation.
   - **Pass 4 — Per-Function Flat Arena AST & Strict ISO C11 Emitter**: resets `AstArena` per function (`AstNode[2048]`, intrusive `next_sib` links, L1-cache hot) and emits `-std=c11 -O3 -Wall -Wextra -Werror` C11.

---

## Building & CLI Usage

Via the canonical `./bin/zc` driver (auto-builds & caches `.zc-cache/zc1/`):

```bash
# Verify 3-stage bit-identical SHA-256 bootstrap fixed point (Stage-0 -> zc1 -> zc2 -> zc3)
./bin/zc selfhost verify

# Build standalone native zc1 binary
./bin/zc selfhost build -o /tmp/zc1

# Compile & run any ZC v1.0 program via the native self-hosted compiler
./bin/zc --selfhost --strict-syntax --run examples/12_neural_kkrieger_pure.zc
```

Or invoke `zc1` directly:

```bash
# Cold compile / check-only / strict-syntax
/tmp/zc1 input.zc output.c --strict-syntax
/tmp/zc1 --check input.zc --strict-syntax
/tmp/zc1 --version

# Persistent on-disk incremental cache across separate invocations
/tmp/zc1 base.zc out1.c --cache project.zc1cache
/tmp/zc1 edited.zc out2.c --cache project.zc1cache

# In-memory incremental compile + microsecond benchmark
/tmp/zc1 base.zc out.c --incremental edited.zc --bench-iters 100
```

Stdout reports exact compiler telemetry:

```text
tokens=4169 fns_total=34 fns_recompiled=1 fns_cached=33 out_bytes=21480 compile_us=234 compile_ns=234300
```

---

## Measured Head-to-Head Compile-Time Benchmark (661-Line ZC Module)

Measured by `python3 -B tests/test_stage1_selfhost.py` on the **exact same 661-line, 4,169-token, 34-function canonical ZC module** (verified to produce identical runtime stdout under both Stage-0 and Stage-1):

| Compiler Frontend + C11 Emit | Time (ms) | Time (µs) | Recompiled / Cached | Speedup vs Stage-0 |
| :--- | ---: | ---: | :---: | ---: |
| **Stage-0 Python `zclang`** (warm in-process, avg of 5) | `106.579 ms` | `106,579 µs` | `34 / 0` | `1.0x` |
| **Stage-1 Native `zc1` (cold)** (`-O3`, avg of 100) | `0.3307 ms` | `330 µs` | `34 / 0` | **`322.2x`** |
| **Stage-1 Native `zc1` (1-fn body edit)** (`-O3`, avg of 100) | `0.2343 ms` | `234 µs` | `1 / 33` | **`454.9x`** |

---

## Verification

Run the full self-hosted E2E, sanitizer, parity, and benchmark suite:

```bash
./bin/zc fmt --check compiler_zc/zc1.zc
python3 -B tests/test_stage1_selfhost.py
```

The test suite verifies:
1. `zc fmt --check` (0 formatting drift) & `--strict-syntax` (0 `E4002` findings).
2. Stage-0 compilation of `compiler_zc/zc1.zc` under `-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG` AND `--sanitize=ubsan`, plus static verification of zero `malloc` and zero `memset` on `uninit` buffers.
3. End-to-end compilation (by both `-O3` and UBSan `zc1` binaries) and execution of 5 real `.zc` programs:
   - Fibonacci (recursive + iterative) + inclusive `0..=N`
   - Sieve of Eratosthenes (`[0; ..]`, `[..0]`, `while`)
   - `struct` + `&T` auto-deref / UFCS / forwarding + `enum : u8` + `switch`
   - `flags : u8` bitmasks + `'G'` char literals + `b"GPU"` byte strings & sub-slices
   - 661-line 34-function compute module (cold + 1-fn edit in-memory & on-disk `--cache` + struct-signature dependency invalidation + Stage-0 output parity)
4. Honest head-to-head cold & incremental compile-time benchmark against warm in-process Stage-0 `zclang`.
