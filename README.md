# ZC

ZC is a heapless, zero-GC, zero-borrow-checker-annotation systems language compiling to strict ISO C11 (GCC, Clang, `zig cc`, CompCert `ccomp`), accompanied by pure Lean 4.36.0 Core mathematical models for memory conservation, Farkas bounds elimination, parallel-loop disjointness (`par for` / `par reduce`), bridge framing, algebraic recursion lifting, and zero-syscall I/O. (Licensed under [MIT](LICENSE).)

> **Note:** This project (`i-Charlys/ZC`, heapless C11 + Lean 4 models) is unrelated to [Zen C](https://zenc-lang.org/) (`zenc-lang/zenc`), which also uses `.zc` and `zc`. If both are installed, invoke this compiler unambiguously via `bin/zclang` (alias for `bin/zc`).

## At a Glance (20 Lines of ZC)

```zc
import "std/vmem"

contract ByteSink[T] {
    fn write_bytes(s: &T, data: const u8[]) -> u32 ! i32
}

fn ingest_frame(payload: const u8[]) -> u64 ! i32 {
    vec := vvec_open(1_048_576u64, 65_536u64)?
    for i in 0..payload.len {
        switch vvec_push_u64(vec, u64(payload[i])) {
            Ok(_) => {}
            Err(e) => {
                vvec_close(vec)
                return Err(e)
            }
        }
    }
    count := vvec_len_u64(vec)
    vvec_close(vec)
    Ok(count)
}
```

- **Zero heap:** `0` calls to `malloc` / `calloc` / `realloc` / `free` across all `107` header-only C11 runtime headers, C runtime shims, and `native_zc` — enforced both by static CI audit and by a Linux runtime `-Wl,--wrap=malloc,calloc,realloc,free -> abort()` linker trap. Memory comes from stack arenas, automatic storage coloring (`LIFO` / `Bipolar` / `Ring` / `PackedCompact`), single-boot `BootArena`, or OS virtual-memory reservations (`VmemVec` / `ZcVmGraph`).
- **Proof-carrying parallelism:** `par for` verifies data-race freedom statically via exact Farkas/Diophantine integer checks (`E5101`), and `par reduce` enforces bit-exact associative integer monoids (`E5102`; see the [semantics matrix](docs/syntax.md#par-reduce-semantics-matrix)) over a zero-malloc persistent multi-core worker pool.
- **Clean, C-friendly systems syntax:** `:=` declarations, `&T` single-level non-null references, `T[]` / `const T[]` non-owning slices, `T ! i32` fallible results with `?`, `|>`, `guard`, `with { ... }`, `defer` / `errdefer`, `ghost`, `type` aliases, `import ... as`, zero-vtable `contract` interfaces, `soa struct` / `packed struct` / `extern struct`, portable SIMD (`u8x16_*`, `u8x32_*`), `comptime`, zero-overhead `cimport`, and `zc bridge` v3 (`C <-> Rust <-> ZC` plus auto-planned, contract-carrying Java FFM / .NET / Go / Python Arrow PyCapsule bindings).
- **Documentation:** [docs/README.md](docs/README.md) (index & gotchas) · [docs/syntax.md](docs/syntax.md) (language reference) · [docs/memory_and_benchmarks.md](docs/memory_and_benchmarks.md) (peak-RSS & benchmarks) · [docs/bridge.md](docs/bridge.md) (`zc bridge` v2/v3) · [docs/ultra_memory.md](docs/ultra_memory.md) (`< 64 KiB` engine) · [docs/cldms.md](docs/cldms.md) (CLDSM model) · [compiler_zc/README.md](compiler_zc/README.md) (experimental Stage-1 self-host).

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

# Deterministic zero-LLM, zero-raw{} C11-to-ZC lifter (with differential --verify vs gcc -O3)
zc lift legacy.c -o lifted.zc --verify --report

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
| **SHA-256 Generated C11 Headers** | 3 SHA-256 verified Lean-generated C11 headers (`csrc/zc_zerocopy_validator_gen.h`, `csrc/zc_farkas_cert_gen.h`, `csrc/zc_magic_div_gen.h`) emitted from Lean 4.36.0 and checked byte-for-byte in `--lean-strict`. *(Note: `zc_zerocopy_validator_gen.h` is included in production codegen and `zc_magic_div_gen.h` is wired into `csrc/zclang_rt.h`; `zc_farkas_cert_gen.h` is a standalone verified reference header.)* | **Byte-exact SHA-256 parity** against Lean 4.36.0 output (the C pretty-printers themselves are not mechanically proved equivalent to C11 semantics). |
| **Lean 4.36.0 Core Mathematical Models** | 64 standalone pure Lean 4.36.0 Core modules (1,700+ audited `#print axioms` checks, every file ≥ 1 axiom check) modeling memory conservation, Farkas BCE & IR laws (`ZcCoreIRCert.lean`), compiler optimization passes v2 & atomic slot protocol (`ZcCompilerPassesV2Cert.lean`), zero-`raw{}` C11-to-ZC lifting soundness (`ZcCLiftCert.lean`), E-graph Bramble/Chip-Firing & cyclic Bellman $\mu$-calculus LFP extraction (`ZcEgraphBrambleMuCert.lean`), decoupled asymmetric AARA/contract bounds & weighted ranking (`ZcDecoupledBoundsCert.lean`), Iris `Qp` fractional permissions & FWHT/Delsarte–Gegenbauer bounds (`ZcIrisFracWalshCert.lean`), exact rational `LDL^T` SOS & Hybrid `LDL^T`+Farkas/CG nonlinear contract certificates (`ZcSosLdlCert.lean`, `ZcHybridLdlFarkasCert.lean`), `par for`/`par reduce`, APA algebraic lifting (`ZcApaRecursionCert.lean`: unipotent 2-adic, 2-adic/`F_p` Chebyshev, DAG-stratified Carleman, `PGL_2` Riccati, `(L, R, S)` monoid), Dynamic RC-Trees & BabyBear Cook–Mertz (`ZcTreeCatCert.lean`), `ZcTropClamp` CSG & Parametric Lenses (`ZcChangeLensCert.lean`), Bent-Clifford MUB / `E8-240` / Hamming covering-radius-1 & Krawczyk chains (`ZcCliffordLatticeCert.lean`), Leech lattice `Lambda_24` & Golay `G_24` (`ZcLeechLatticeCert.lean`), optimal mathematical constant certificates (`ZcOptConstCert.lean`: Shannon capacity `C_7^{\boxtimes k}`, exact Perron–Frobenius / Collatz–Wielandt spectral bounds, step-graphon `K_4`/`K_5` densities), Bridge v3, sub-1-bit AI, DBSP/Kulisch, GGUF, Jev/MoR, SDF clipmaps, `zcmath` transfers, Virtual Mono-Core, and zero-syscall I/O. | **Formally proved over abstract Lean 4 mathematical models** (`lean -DwarningAsError=true`, zero `sorry`/`sorryAx`, axioms strictly in `{propext, Classical.choice, Quot.sound}`). **Does NOT constitute mechanized equivalence to handwritten C11 code in `csrc/`.** |
| **C11 Runtime & Experimental R&D Headers** | 107 header-only C11 runtime headers (`104` runtime/R&D headers including `zc_mmu_arena.h`, `zc_leech_vq.h` Leech `Lambda_24` 24D VQ & Golay `G_24` codec, `zc_walsh_delsarte.h` zero-malloc FWHT, Delsarte–Gegenbauer & Iris `Qp` fractional permissions, and `zc_nnue_q20.h` zero-float ternary 1.58-bit Delta-NNUE Q20 + `3` SHA-256 `*_gen.h` headers) + 2 C shims (`zclang_std_shim.c`, `zclang_ffi_helpers.c`) compiled with `-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG`, UBSan/ASan (`-fsanitize=undefined,address -fno-sanitize-recover=all`), static zero-malloc audit across all 107 headers + 3 core C files, and runtime Linux `-Wl,--wrap=malloc,calloc,realloc,free` abort traps. | **CI-tested** via 73 CTest targets on Linux/macOS (71 C11 test binaries + `test_zc_native` + `test_zclang_e2e`) and 27 portable C11 targets on Windows MSVC (26 test binaries + `zc-native`). |
| **ZC Compiler Frontend, Bridge, Build System, Formatter & LSP** | Canonical Python compiler (`zclang/`): lexer, parser, `comptime`/`cimport`, typechecker (`E2050` static OOB, `E2012` exclusivity, `E5101`/`E5102` Farkas `par for`), QTT/regions (`E3007`), storage coloring, decoupled asymmetric AARA checker (`aara_verifier.py`), MiniMalloc 2D + `mem_budget` (`E5601`), decoupled asymmetric Farkas & exact rational `LDL^T` SOS contract verifiers (`contract_verifier.py`, `sos_cert.py`), E-graph Bramble/$\mu$-calc optimizer (`egraph_opt.py`), C11 codegen (APA algebraic lifting, TCE/TRMC, `#[memo]`/`#[memo_ring]`, `ZC_RESTRICT`/`ZC_ASSUME`, cached std shim `.o` + dead-strip), `zc lift` (deterministic zero-LLM, zero-`raw{}` C11-to-ZC lifter in `c_lift_parser.py` / `c_lift.py`), `zc bridge` v3 (`rustc --edition=2021` CI-checked), `zc fmt`, `zc lsp`. Standalone research modules: `compiler_zc/zc1.zc` (Stage-1 subset self-hosting fixed point `sha256(zc2.c) == sha256(zc3.c)`, no full safety passes) and `native_zc/` (legacy C11 core prototype). | **Rigorously tested** (`tests/test_*.py` + `python/test_*.py` + CTest), **not formally verified** end-to-end like CompCert. Use `--backend compcert` when formally verified C-to-assembly compilation is required. |

## Repository Layout

| Path | Description |
| :--- | :--- |
| `zclang/` | Canonical ZC compiler frontend & C11 backend (lexer, parser, `comptime`/`cimport`, monomorphizer, typechecker, QTT/regions, storage coloring, decoupled asymmetric AARA, decoupled contracts & `sos_cert.py`, `mem_budget`, `apa_recursion`, C11 emitter, cached shim `.o` driver, `c_lift_parser`/`c_lift` (`zc lift`), `bridge`, `buildsys`, `doctor`, `formatter`, `lsp_server`, plus standalone experimental tools `nonlinear_cert.py`, `backend_tournament.py`, `egraph_opt.py` with Bramble/$\mu$-calc LFP extraction). |
| `stdlib/std/` | 37 zero-malloc standard library modules (10 pure-ZC core modules: `succinct`, `delta_state`, `string`, `fmt`, `json`, `fs`, `sort`, `dsu`, `opt_soa`, `stream`; plus 27 thin C11 runtime wrappers: `io`, `time`, `env`, `proc`, `net` (UDP loopback), `mmap`, `vmem`, `arena`, `uma`, `dataplane`, `io_uring`, `nvme`, `bridge`, `dbsp`, `quorum`, `ai_infer`, `ultra_mem`, etc.). |
| `csrc/` | 104 header-only C11 runtime & R&D headers (`zclang_rt.h`, `zc_mmu_arena.h`, `zc_*.h` including `zc_leech_vq.h`, `zc_walsh_delsarte.h`, and `zc_nnue_q20.h`), 2 C shims, 3 SHA-256 verified Lean-generated C11 headers (`107` headers total), and 71 C11 test suites. |
| `lean4/` | 64 standalone pure Lean 4.36.0 Core mathematical model modules (100% `#print axioms` audited). |
| `bin/` & `scripts/` | Local CLI wrappers (`bin/zc`, `bin/zclang`), unified CI verifier (`scripts/zc_ci_verify.py`), `zipapp` packager (`scripts/package_zc.py`), and installers (`scripts/install.sh`, `scripts/install.ps1`). |
| `projects/zcrudp_node/` | Reference zero-malloc ZC network project (`zc.toml`, `src/`, `tests/`). |
| `projects/math_cert_hunter/` | Zero-malloc, zero-float mathematical certificate hunter (`C_7` Shannon capacity, exact integer Perron–Frobenius / Collatz–Wielandt, and step-graphon `K_4`/`K_5` densities; certified in `lean4/ZcOptConstCert.lean`). |
| `projects/zc_stream_unify/` | Zero-malloc ZC streaming Lean-4 JSONL deduplicator & 128-bucket partitioner (`zc.toml`, `src/`). |
| `editors/vscode-zc/` | VS Code extension (TextMate grammar + `zc lsp` client + formatting). |
| `compiler_zc/` & `native_zc/` | Experimental Stage-1 subset self-hosting compiler (`compiler_zc/zc1.zc`, 3-stage fixed point, no full static analysis) and legacy C11 core prototype (`native_zc/zc_native.c`). |
| `examples/` & `docs/` | Progressive canonical `.zc` examples (`01`–`12`, including `12_neural_synth_64kb.zc` 32-weight MLP offline PPM/WAV demo under `#[ram_budget(65536)]`) and language reference (`docs/syntax.md`). |
| `tests/`, `python/` & `benchmarks/` | Compiler/bridge/runtime verification suites (`tests/test_*.py`), exact Farkas/AARA/E2E suites (`python/test_*.py`), and the adversarial ZC vs C vs Rust suite (`benchmarks/zc_vs_c_vs_rust.py`). |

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
