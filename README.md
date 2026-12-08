# ZC

ZC is a heapless, zero-GC, zero-borrow-checker-annotation systems language compiling to strict ISO C11 (GCC, Clang, `zig cc`, CompCert `ccomp`), backed by pure Lean 4.36.0 Core proofs for memory conservation, Farkas bounds elimination, proof-carrying parallel loops (`par for` / `par reduce`), cache/SRAM layout, and zero-syscall I/O.

## At a Glance (15 Lines of ZC)

```zc
import "std/vmem"

contract ByteSink[T] {
    fn write_bytes(mut s: T, const data: u8[]) -> u32 ! i32
}

fn ingest_frame(const payload: u8[]) -> u64 ! i32 {
    vec := vvec_open(1_048_576u64, 65_536u64)?
    for i in 0..payload.len {
        _ := vvec_push_u64(vec, u64(payload[i]))?
    }
    count := vvec_len_u64(vec)
    vvec_close(vec)
    Ok(count)
}
```

- **Zero heap:** `0` calls to `malloc` / `calloc` / `realloc` / `free` in emitted C11 and the core runtime; memory comes from stack arenas, automatic storage coloring (`LIFO` / `Bipolar` / `Ring` / `PackedCompact`), single-boot `BootArena`, or OS virtual-memory reservations (`VmemVec`).
- **Proof-carrying parallelism:** `par for` verifies data-race freedom statically via exact Farkas/Diophantine integer checks (`E5101`), and `par reduce` enforces bit-exact associative integer monoids (`E5102`) over a zero-malloc persistent multi-core worker pool.
- **Modern systems syntax:** `:=` declarations, `u8[]` non-owning slices, `T ! i32` fallible results with `?`, zero-vtable `contract` interfaces, `soa struct` / `packed struct` / `extern struct`, portable SIMD (`u8x16_*`, `u8x32_*`), `comptime`, and zero-overhead `cimport`.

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

### 3. Formatting, LSP, Cross-Compilation, CompCert & DWARF Debugging

```bash
# Canonical formatting & Language Server Protocol
zc fmt src/main.zc                 # format in-place (--check for CI, --stdout to preview)
zc lsp                             # stdio JSON-RPC 2.0 server for editors/vscode-zc

# Cross-compilation (`--cc auto` automatically picks `zig cc` if installed, else `clang`)
zc build --cc zig --target aarch64-linux-musl
zc build --cc zig --target x86_64-windows-gnu
zc build --target aarch64-macos    # auto-selects zig cc or clang

# CompCert C backend (for safety-critical C-to-machine compilation)
zc build --backend compcert

# Source-mapped debugging (emits C11 `#line` directives pointing to `.zc` + `-g` DWARF)
zc build -g
```

## Verification Matrix

| Layer | What Is Verified | Status & Scope |
| :--- | :--- | :--- |
| **Lean 4.36.0 Core Proofs** | 24 standalone pure Lean 4.36.0 Core modules covering memory conservation (`BootArena`, `VmemVec`, `Bipolar`, `PackedCompact`), Farkas BCE certificates, proof-carrying `par for` / `par reduce` determinism (`ZcvidParForCert.lean`), Granlund–Montgomery SIMD magic division, algebraic SoA/SRAM layout, and zero-syscall `io_uring` / `NVMe` / `DMA-BUF` / `AF_XDP` invariants. | **Formally proved** in pure Lean 4.36.0 Core (zero `sorry` / `sorryAx`, standard axioms `{propext, Classical.choice, Quot.sound}`). |
| **SHA-256 Generated C11 Headers** | `csrc/zcvid_zerocopy_validator_gen.h`, `csrc/zcvid_farkas_cert_gen.h`, `csrc/zcvid_magic_div_gen.h` emitted directly from Lean 4.36.0 definitions and checked byte-for-byte. | **Machine-verified** parity against Lean 4 output. |
| **C11 Runtime & Kernels** | 28 header-only C11 runtime engines + 2 C runtime shims compiled with `-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG` and UBSan/ASan (`-fsanitize=undefined,address -fno-sanitize-recover=all`). | **Tested** via 25 CTest suites in `csrc/` & `native_zc/`. |
| **ZC Compiler Frontend, Build System, Formatter & LSP** | Lexer, parser, `comptime`/`cimport`, typechecker, QTT/region analysis, storage coloring, AARA checker, Farkas BCE & `par for`/`par reduce` verifier, C11 codegen, `zc` CLI/buildsys, `zc fmt`, `zc lsp`, and `native_zc` bootstrap. | **Rigorously tested** (end-to-end Python + CTest suites), **not formally verified** end-to-end like CompCert. Use `--backend compcert` when formally verified C-to-assembly compilation is required. |

## Repository Layout

| Path | Description |
| :--- | :--- |
| `zclang/` | Canonical ZC compiler frontend & C11 backend (lexer, parser, `comptime`/`cimport`, monomorphizer, typechecker, QTT/regions, storage coloring, AARA verifier, C11 emitter, `buildsys`, `doctor`, `formatter`, `lsp_server`, `strict_syntax`). |
| `stdlib/std/` | 13 zero-malloc standard library modules (`arena`, `dataplane`, `env`, `io`, `io_uring`, `mmap`, `net`, `nvme`, `stream`, `time`, `uma`, `vmem`, `zcrudp`). |
| `csrc/` | Header-only C11 runtime engines (`zclang_rt.h`, `zcvid_vmem.h`, `zcvid_par_for.h`, `zcvid_dma_uma.h`, `zcvid_dataplane.h`, `zcvid_nvme_ring.h`, `zcvid_io_uring.h`, etc.), C shims, Lean-generated verified headers, and CTest suites. |
| `lean4/` | 24 standalone pure Lean 4.36.0 Core proof modules backing the ZC runtime, memory model, Farkas BCE, and `par for`/`par reduce`. |
| `bin/` & `scripts/` | Local CLI wrappers (`bin/zc`, `bin/zclang`), portable `zipapp` packager (`scripts/package_zc.py`), and 30-second installers (`scripts/install.sh`, `scripts/install.ps1`). |
| `projects/zcrudp_node/` | Reference zero-malloc ZC network project (`zc.toml`, `src/`, `tests/`). |
| `editors/vscode-zc/` | VS Code extension (TextMate grammar + `zc lsp` client + formatting). |
| `native_zc/` | Standalone C11 bootstrap compiler implementation (`zc_native.c` + tests). |
| `examples/` & `docs/` | Progressive canonical `.zc` examples (`01`–`11`) and language specification (`docs/ZC_SYNTAX.md`). |
| `python/` | Exact Farkas oracle (`verify_farkas_cert.py`), compiler/LSP/installer/runtime E2E test suites, and benchmarks. |

## Running the Full Verification Suites

```bash
# C11 runtime & compiler CTest suite (ZC_SIMD = AUTO | PORTABLE | AVX2 | NEON | SCALAR)
cmake -S . -B build -DZC_SIMD=AUTO
cmake --build build -j
ctest --test-dir build --output-on-failure

# ZC toolchain, installer, doctor, LSP, formatter, par_for & end-to-end suites
python3 -B python/test_zc_install_and_doctor.py
python3 -B python/test_zc_lsp_and_fmt.py
python3 -B python/test_par_for.py
python3 -B python/test_zclang_e2e.py
python3 -B bin/zc fmt --check stdlib examples projects
```
