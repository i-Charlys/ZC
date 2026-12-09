# ZC

ZC is a heapless, zero-GC, zero-borrow-checker-annotation systems language compiling to strict ISO C11 (GCC, Clang, `zig cc`, CompCert `ccomp`), backed by pure Lean 4.36.0 Core proofs for memory conservation, Farkas bounds elimination, proof-carrying parallel loops (`par for` / `par reduce`), cryptographic/anti-TOCTOU bridge framing, cache/SRAM layout, and zero-syscall I/O.

## At a Glance (15 Lines of ZC)

```zc
import "std/vmem"

contract ByteSink[T] {
    fn write_bytes(s: &T, data: const u8[]) -> u32 ! i32
}

fn ingest_frame(payload: const u8[]) -> u64 ! i32 {
    vec := vvec_open(1_048_576u64, 65_536u64)?
    for i in 0..payload.len {
        _ := vvec_push_u64(vec, u64(payload[i]))?
    }
    count := vvec_len_u64(vec)
    vvec_close(vec)
    Ok(count)
}
```

- **Zero heap:** `0` calls to `malloc` / `calloc` / `realloc` / `free` across all `57` header-only C11 runtime headers, C runtime shims, and `native_zc` — enforced both by static CI audit and by a Linux runtime `-Wl,--wrap=malloc,calloc,realloc,free -> abort()` linker trap. Memory comes from stack arenas, automatic storage coloring (`LIFO` / `Bipolar` / `Ring` / `PackedCompact`), single-boot `BootArena`, or OS virtual-memory reservations (`VmemVec` / `ZcVmGraph`).
- **Proof-carrying parallelism:** `par for` verifies data-race freedom statically via exact Farkas/Diophantine integer checks (`E5101`), and `par reduce` enforces bit-exact associative integer monoids (`E5102`) over a zero-malloc persistent multi-core worker pool.
- **Zero-`mut` modern systems syntax:** `:=` declarations, `&T` single-level non-null mutable references, `T[]` / `const T[]` non-owning slices, `T ! i32` fallible results with `?`, zero-vtable `contract` interfaces, `soa struct` / `packed struct` / `extern struct`, portable SIMD (`u8x16_*`, `u8x32_*`), `comptime`, zero-overhead `cimport`, and `zc bridge` v3 (`C <-> Rust <-> ZC` plus auto-planned, contract-carrying Java FFM / .NET / Go / Python Arrow PyCapsule bindings).

## 30-Second Quickstart

### 1. Install

Requires **Python 3.8+** (stdlib only) and any C11 compiler (`gcc`, `clang`, `cc`, or `zig`).

```bash
# Linux / macOS (installs standalone prefix to ~/.local/share/zc and links ~/.local/bin/zc)
./scripts/install.sh
./scripts/install.sh --vscode      # optional: link VS Code syntax + LSP extension
```

```powershell
# Windows (PowerShell — installs standalone prefix to %LOCALAPPDATA%\zc\bin\zc.cmd)
.\scripts\install.ps1
.\scripts\install.ps1 -VsCode -AddToPath
```

Or run directly from a checkout without installing using `./bin/zc`.

### 2. Verify Toolchain & Create Your First Project

```bash
zc --version
zc doctor                          # checks C11 backends, OS capabilities, stdlib, runtime shim
zc doctor --json                   # machine-readable report for CI

zc init hello && cd hello          # creates zc.toml (strict_syntax = true), src/main.zc, tests/
zc build                           # incremental SHA-256 cached C11 build -> out/hello
zc run                             # build + execute
zc test                            # discover & run src/ test_*() + tests/*.zc with AARA checks
```

### 3. Formatting, LSP, Polyglot Bridge, Cross-Compilation, CompCert & DWARF Debugging

```bash
# Canonical formatting & Language Server Protocol
zc fmt src/main.zc                 # format in-place (--check for CI, --stdout to preview)
zc lsp                             # stdio JSON-RPC 2.0 server for editors/vscode-zc

# Bidirectional verified C <-> Rust <-> ZC ABI bridge + auto-planner & polyglot emitters
zc bridge api.zc --mode inproc --emit-rust api_ffi.rs --emit-header api_ffi.h --emit-cert cert.json
zc bridge api.zc --auto-plan --emit-java ApiZcBridge.java --emit-csharp Api.cs --emit-go api.go --emit-python api_py.rs

# Cross-compilation (`--cc auto` automatically picks `zig cc` if installed, else `clang`)
zc build --cc zig --target aarch64-linux-musl
zc build --cc zig --target x86_64-windows-gnu
zc build --target aarch64-macos    # auto-selects zig cc or clang

# CompCert C backend (for safety-critical C-to-machine compilation)
zc build --backend compcert

# Source-mapped debugging (emits C11 `#line` directives pointing to `.zc` + `-g` DWARF)
zc build -g
```

## Verification Matrix (Honest Trust Boundaries)

| Layer | What Is Verified | Status & Scope |
| :--- | :--- | :--- |
| **SHA-256 Generated C11 Headers** | 3 SHA-256 verified Lean-generated C11 headers (`csrc/zcvid_zerocopy_validator_gen.h`, `csrc/zcvid_farkas_cert_gen.h`, `csrc/zcvid_magic_div_gen.h`) emitted directly from Lean 4.36.0 definitions and checked byte-for-byte in CI. | **Machine-verified** byte-exact parity against Lean 4.36.0 output. |
| **Lean 4.36.0 Core Proof Models** | 55 standalone pure Lean 4.36.0 Core modules covering memory conservation (`BootArena`, `VmemVec`, `Bipolar`, `PackedCompact`), Farkas BCE & ELINA/RaML/MiniMalloc/e-graph IR certificates (`ZcCoreIRCert.lean`), proof-carrying `par for` / `par reduce` determinism (`ZcvidParForCert.lean`), recursion & performance lowering (`ZcvidRecursionAndPerfCert.lean`: TCE/TRMC/`#[memo]`, AARA `hi - lo` diff-variants, chunked `par_reduce_range`, ChaCha20 4-block stride, Ghost-Core inline prefetch), certified algebraic recursion lifting (`ZcvidApaRecursionCert.lean`: unipotent 2-adic O(1), 2-adic/`F_p` Chebyshev, standard/tropical `M^n`, DAG-stratified Carleman, `PGL_2` Riccati, rank-1 `(L, R, S)` monoid), Dynamic RC-Trees & 4-tier catalytic TreeEval (`ZcvidTreeCatCert.lean`: `ZcFlatTape` Heavy-Child-Last, Ben-Or-Cleve `2^s` & Cook-Mertz `(D+1)^s`), 8B `ZcTropClamp` CSG monoid / 512-voxel multi-frame brick chamber certs / Ramalingam-Reps DBSP / Parametric Lenses (`ZcvidChangeLensCert.lean`), 0-LUT Bent-Clifford MUB / `E8-240` & `RM(1,3)` × MoR / Hamming `C_3`/`C_4` + `CanLift` (`ZcvidCliffordLatticeCert.lean`), Bridge v3 auto-planner & Arrow/lazy-memfd safety (`ZcvidBridgeV3Cert.lean`), sub-1-bit AI & PolarQuant/PGM-Index bounds (`ZcvidAiUltraMemV2Cert.lean`), hardware fabric / RFC 9669 eBPF / `ExBLAS` / Plantard NTT / Byzantine spectral invariants (`ZcvidHwFabricV2Cert.lean`), DBSP Kulisch exact-float integration & eAVID redundancy (`ZcvidDbspKulischEavidCert.lean`), zero-copy GGUF v3 & sparse `lm_head` LLM bounds (`ZcvidGgufLlmCert.lean`), Jev System-1 calibrated decisions & Mixture-of-Recursions (`ZcvidJevMorCert.lean`), dynamic 1-Lipschitz sparse brick clipmap SDF & adaptive refinement (`ZcvidSparseSdfCert.lean`), `zcmath` exact Krawczyk-Newton / 2x2 Collatz-Wielandt / weighted-automaton / `U_8` 3-SF transfer (`ZcvidZcmathTransferCert.lean`), Virtual Mono-Core software super-core concurrency & prefix-lifting (`ZcvidSupercoreCert.lean`), Granlund–Montgomery SIMD magic division, algebraic SoA/SRAM layout, anti-TOCTOU bridge & crypto invariants, DBSP/CLDMS/quorum algebras, and zero-syscall `io_uring` / `NVMe` / `DMA-BUF` / `AF_XDP` models. | **Formally proved** over the Lean 4 mathematical models with `lean -DwarningAsError=true` (zero `sorry` / `sorryAx`, axioms strictly within `{propext, Classical.choice, Quot.sound}`). |
| **C11 Runtime & Kernels** | 57 header-only C11 runtime headers + 2 C runtime shims (including chunked vectorizable `zc_par_reduce_range_i64`/`_u64` over false-sharing-free cacheline-padded `ZcParPool` in `zcvid_par_for.h`, constant-time 4-block ARM NEON / 8-block AVX2 / 4-block SSE2 ChaCha20 in `zcvid_crypto.h`, direct RFC 9669 eBPF emitter/verifier, NUMA CNA/ShfL locks, `io_uring SEND_ZC`, ARM64 batched SGL sync, `ExBLAS`/`ReproBLAS`, DBSP 54-bin Kulisch exact-float Abelian integrator & anti-run-away recursion guard, RFC 8452 `POLYVAL`, signed Plantard NTT, Byzantine spectral verifier & eAVID verify-before-decode planner, `BITCOS`/T-MAC/LittleBit-2 sub-1-bit codecs, `PolarQuant` KV-cache, `PGM-Index`, `FlatTape`, zero-copy GGUF v3 + Compact BPE + live 19 KB Bridge grammar-bitmask LLM engine `zcvid_gguf.h`, Jev Q16 System-1 calibrated decisions + zero-malloc Mixture-of-Recursions `zcvid_jev_mor.h`, dynamic 1-Lipschitz sparse `8x8x8` brick clipmap SDF + adaptive quadtree/octree `zcvid_sparse_sdf.h`, `zcmath` exact Krawczyk-Newton / Collatz-Wielandt / `U_8` 3-SF verifier `zcvid_spectral_cert.h`, Virtual Mono-Core software super-core `zcvid_supercore.h` with 24 MiB SLC-guarded Ghost-Core inline/auto prefetch, speculative rollback, semiring/FSM prefix lifting, and 3-stage SPSC pipeline + branch-tree lookahead, Context-Monoid Dynamic RC-Trees + `ZcFlatTape` Heavy-Child-Last + guarded `2^s` Ben-Or-Cleve / `(D+1)^s` Cook-Mertz catalytic TreeEval `zcvid_tree_monoid.h`, 8-byte `ZcTropClamp` non-commutative CSG segment tree + 512-voxel multi-frame brick chamber certs + Ramalingam-Reps tropical DBSP + Parametric Lenses/Treeverse `zcvid_trop_lens.h`, and 0-LUT Bent-Clifford MUB + honest true-`bpw` `E8-240`/`RM(1,3)` WHT-GEMV × MoR + Hamming `C_3`/`C_4` `zcvid_clifford_vq.h`) compiled with `-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG`, UBSan/ASan (`-fsanitize=undefined,address -fno-sanitize-recover=all`), static zero-malloc audit across all 57 headers, and runtime Linux `-Wl,--wrap=malloc,calloc,realloc,free` abort traps (20/20 core C11 binaries). | **CI-tested** via 47 CTest targets on Linux/macOS (45 C11 test binaries + `test_zc_native` + `test_zclang_e2e`) and 43 portable C11 targets on Windows MSVC. |
| **ZC Compiler Frontend, Bridge, Build System, Formatter & LSP** | Lexer, parser, `comptime`/`cimport`, typechecker (including compile-time fixed-array OOB error `E2050` and `#[memo]` validation `E2051`), QTT/region analysis, storage coloring, RaML/non-monotone AARA checker (with variable-stride `requires(step > 0)` / `p * p < n` and linear `hi - lo` difference-variant proofs), MiniMalloc 2D overlay packer + 4-tier `2^s` Ben-Or-Cleve / `(D+1)^s` Cook-Mertz space-time solver (`E5601`–`E5604`), acyclic e-graph optimizer, ELINA Farkas contract & `par for`/`par reduce` verifier, Bitwuzla/Manthan2 synthesis, exact `zcmath` transfers (`nonlinear_cert.py`: multi-box Krawczyk chains, directed 2x2 closed-walk contraction, `U_8 ⋈_2 H_11` Sperner/3-SF gluing), C11 codegen (zero-annotation APA algebraic recursion lifting in `apa_recursion.py` for unipotent 2-adic O(1), 2-adic/`F_p` Chebyshev, standard/tropical `M^n`, Carleman, `PGL_2` Riccati & rank-1 `(L, R, S)` monoids; O(1)-stack TCE & associative `+`/`*` TRMC lowering; zero-malloc static BSS `#[memo(N)]`/`#[memo_ring(K)]`; `E2012`-disjoint `ZC_RESTRICT` slice hoisting & portable `ZC_ASSUME`), multi-backend tournament (`zclang/backend_tournament.py`), `zc bridge` v3 (`--auto-plan`, `ByteAtomic` SHM verified with real `rustc --crate-type=lib --edition=2021` in CI, plus contract-carrying Java FFM / .NET / Go / Python Arrow PyCapsule emitters), `zc` CLI/buildsys, `zc fmt`, `zc lsp`, true 3-stage `zc1` self-hosting fixed point (`sha256(zc2.c) == sha256(zc3.c)`) with Salsa durability/backdating in `compiler_zc/zc1.zc`, and `native_zc` bootstrap. | **Rigorously tested** (all auto-discovered `tests/test_*.py` + `python/test_*.py` + CTest suites), **not formally verified** end-to-end like CompCert. Use `--backend compcert` when formally verified C-to-assembly compilation is required. |

## Repository Layout

| Path | Description |
| :--- | :--- |
| `zclang/` | Canonical ZC compiler frontend & C11 backend (lexer, parser, `comptime`/`cimport`, monomorphizer, typechecker with static OOB `E2050`, QTT/regions, storage coloring, AARA/RaML verifier with diff-variants, ELINA contract verifier, MiniMalloc 2D + 4-tier catalytic `mem_budget`, acyclic `egraph_opt`, `apa_recursion` algebraic lifting, `neurosym`, exact `nonlinear_cert`, C11 emitter with APA/TCE/TRMC/`#[memo]`/`ZC_RESTRICT`/`ZC_ASSUME`, `backend_tournament`, `bridge` + `bridge_planner`, `buildsys`, `doctor`, `formatter`, `lsp_server`, `strict_syntax`). |
| `stdlib/std/` | 31 zero-malloc standard library modules (`ai_infer`, `arena`, `bridge`, `codec`, `cpu`, `dataplane`, `dbsp`, `delta_state`, `env`, `fmt`, `fs`, `gpu`, `interconnect`, `io`, `io_uring`, `json`, `mmap`, `net`, `nvme`, `quorum`, `ring_algebra`, `sim`, `sort`, `stream`, `string`, `succinct`, `time`, `ultra_mem`, `uma`, `vmem`, `zcrudp`), including 7 pure-ZC core modules (`succinct`, `delta_state`, `string` with 128B/64-bit SWAR byte scan, `fmt`, `json` fused FlatTape, `fs`, `sort` iterative PDQSort). |
| `csrc/` | 57 header-only C11 runtime headers (`zclang_rt.h`, `zcvid_vmem.h`, `zcvid_par_for.h`, `zcvid_dma_uma.h`, `zcvid_dataplane.h`, `zcvid_nvme_ring.h`, `zcvid_io_uring.h`, `zcvid_ebpf_gen.h`, `zcvid_packed_compact.h`, `zcvid_vm_graph.h`, `zcvid_bridge_shm.h`, `zcvid_crypto.h`, `zcvid_subbit_codec.h`, `zcvid_ultra_mem.h`, `zcvid_gguf.h`, `zcvid_jev_mor.h`, `zcvid_sparse_sdf.h`, `zcvid_spectral_cert.h`, `zcvid_supercore.h`, `zcvid_tree_monoid.h`, `zcvid_trop_lens.h`, `zcvid_clifford_vq.h`, etc.), C shims, 3 SHA-256 verified Lean-generated C11 headers, and 45 C11 test suites. |
| `lean4/` | 55 standalone pure Lean 4.36.0 Core proof modules backing the ZC runtime, memory model, Farkas BCE/IR certificates, `par for`/`par reduce`, recursion/SIMD perf lowering (`ZcvidRecursionAndPerfCert.lean`), APA algebraic recursion lifting (`ZcvidApaRecursionCert.lean`), Dynamic RC-Trees & 4-tier catalytic TreeEval (`ZcvidTreeCatCert.lean`), Tropical-Clamp CSG & Parametric Lenses (`ZcvidChangeLensCert.lean`), Bent-Clifford MUB & `E8-240`/`RM(1,3)` lattice VQ (`ZcvidCliffordLatticeCert.lean`), Bridge v3, sub-1-bit AI/ultra-mem, hardware fabric/eBPF/crypto invariants, DBSP Kulisch/eAVID, GGUF v3 LLM bounds, Jev/MoR calibrated recursion, dynamic 1-Lipschitz sparse SDF clipmaps, `zcmath` Krawczyk/Collatz-Wielandt/`U_8` 3-SF transfer, Virtual Mono-Core software super-core invariants, and zero-syscall I/O. |
| `bin/` & `scripts/` | Local CLI wrappers (`bin/zc`, `bin/zclang`), unified CI verifier (`scripts/zc_ci_verify.py`), portable `zipapp` packager (`scripts/package_zc.py`), and 30-second installers (`scripts/install.sh`, `scripts/install.ps1`). |
| `projects/zcrudp_node/` | Reference zero-malloc ZC network project (`zc.toml`, `src/`, `tests/`). |
| `editors/vscode-zc/` | VS Code extension (TextMate grammar + `zc lsp` client + formatting). |
| `native_zc/` | Standalone C11 bootstrap compiler implementation (`zc_native.c` + tests). |
| `examples/` & `docs/` | Progressive canonical `.zc` examples (`01`–`12`, including `12_neural_kkrieger_pure.zc` pure-ZC ternary Neural-`.kkrieger` under `#[ram_budget(65536)]`) and language specification (`docs/ZC_SYNTAX.md`). |
| `tests/`, `python/` & `benchmarks/` | Auto-discovered compiler/bridge/runtime verification suites (`tests/test_*.py`), exact Farkas oracle (`python/verify_farkas_cert.py`), LSP/installer/E2E suites (`python/test_*.py`), and the adversarial ZC vs C vs Rust suite (`benchmarks/zc_vs_c_vs_rust_brutal.py`). |

## Running the Full Verification Suites

```bash
# C11 runtime & compiler CTest suite (ZC_SIMD = AUTO | PORTABLE | AVX2 | NEON | SCALAR)
cmake -S . -B build -DZC_SIMD=AUTO
cmake --build build -j
ctest --test-dir build --output-on-failure

# Unified auto-discovering CI gatekeeper (zero-malloc audit, runtime --wrap=malloc trap,
# strict Lean 4.36.0 -DwarningAsError=true, real rustc bridge check, docs truth, tests/)
python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --wrap-malloc-test --check-rustc-bridge --check-docs-truth
python3 -B scripts/zc_ci_verify.py --lean-strict
python3 -B scripts/zc_ci_verify.py --run-tests-dir

# ZC toolchain, installer, doctor, LSP, formatter & end-to-end suites
python3 -B python/test_zc_install_and_doctor.py
python3 -B python/test_zc_lsp_and_fmt.py
python3 -B python/test_par_for.py
python3 -B python/test_zclang_e2e.py
python3 -B bin/zc fmt --check stdlib examples projects compiler_zc/zc1.zc
```
