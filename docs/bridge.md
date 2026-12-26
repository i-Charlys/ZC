# `zc bridge` — Bidirectional Polyglot Verified ABI Bus (`C <-> Rust <-> ZC` + Polyglot)

`zc bridge` statically verifies FFI boundaries across **ZC (`.zc`)**, **ISO C11 (`.h`)**, and **Rust (`.rs`)**, emits zero-manual-`unsafe` safe wrappers and strict ISO C11 headers with compile-time `_Static_assert` layout proofs, and generates hardened cross-process shared-memory channels backed by `csrc/zc_bridge_shm.h`.

> **Versioning note:** *Bridge v2* refers to the hardened `shm-untrusted` protocol (Dual-RNS PolyMAC + anti-TOCTOU proofs). *Bridge v3* adds `--auto-plan` and polyglot emitters (`--emit-java`, `--emit-csharp`, `--emit-go`, `--emit-python`).

---

## 1. Security & Transport Modes (`--mode`)

| Mode | Isolation & Guarantees | Measured Latency (ARM64 Linux, 64B, `-O3`) | Use Case |
| :--- | :--- | :--- | :--- |
| **`inproc`** (default) | Direct C-ABI calls with compile-time layout assertions (`_Static_assert` + Rust `const _: [(); N]`), ZC Law of Exclusivity (`E2012`), C11 `restrict` audit (`E5502`), zero-panic-across-FFI Rust shims, and Clang+Rustc ThinLTO inlining. | **1.0 ns/op** (inlined under ThinLTO) | High-frequency kernels, codecs, SIMD math, embedded engines |
| **`shm-trusted`** | Split-page MMU `RO`/`RW` SPSC ring (`csrc/zc_bridge_shm.h`) via anonymous `memfd_create`/`MAP_SHARED` (dynamic `sysconf(_SC_PAGESIZE)` — 16 KiB Apple Silicon / 4 KiB x86-64). Supports batched send/recv (`zc_bridge_send_batch` / `zc_bridge_recv_trusted_batch`). | **13.2 ns/op** (1-frame) / **6.1 ns/op** (batch-32, **135x** vs OS `pipe()`) | Cooperative multi-process services / worker pools |
| **`shm-untrusted`** | **Anti-TOCTOU v2 hardened channel**: fused single-pass volatile read-once into private non-shared buffer, strict monotonic anti-replay (`ZC_BRIDGE_ERR_REPLAY = -11`), keyed Dual-RNS PolyMAC (`ZC_BRIDGE_FLAG_POLYMAC_TAG = 4`, BabyBear × KoalaBear, 8B Horner-blocked, `ZC_BRIDGE_ERR_AUTH = -12`) or FNV-1a-64 with branchless `zc_bridge_ct_eq_u64`, volatile `zc_bridge_secure_zero` scrub, plus sealed `memfd` zero-copy for large immutable payloads. | **150.4 ns/op** (Keyed PolyMAC, **5.5x** vs OS `pipe()` `827.2 ns/op`) / **268.1 ns/op** (FNV-1a) | Untrusted plugins, sandboxed decoders, hostile peers |
| **Full-Duplex RPC** (`ZcBridgeDuplex`) | Paired opposite split-page channels (`c2r` + `r2c`) with directional key domain separation against reflection attacks and request/response `seq` correlation. | **298.0 ns/op** full roundtrip (untrusted + PolyMAC, **2.78x** vs one-way OS `pipe()`) | Bidirectional isolated worker RPC |

---

## 2. Exact 32-Byte Wire Frame Header (`ZcBridgeMsgHdr`)

Shared bit-for-bit between ISO C11 (`csrc/zc_bridge_shm.h`) and generated Rust (`--emit-rust --mode shm-*`):

```c
typedef struct ZcBridgeMsgHdr {
    uint32_t magic;          /* offset  0: 0x5A434252u ("ZCBR") */
    uint16_t schema_version; /* offset  4: 1u */
    uint16_t flags;          /* offset  6: 0=none, 1=sealed_fd, 2=fnv1a_tag, 4=polymac_tag */
    uint32_t msg_type;       /* offset  8: deterministic FNV-1a 32-bit struct ID */
    uint32_t payload_len;    /* offset 12: exact payload byte length */
    uint64_t seq;            /* offset 16: monotonic sequence number (anti-replay) */
    uint64_t payload_tag;    /* offset 24: Keyed Dual-RNS PolyMAC or FNV-1a-64(24B LE prefix || payload) */
} ZcBridgeMsgHdr; /* _Static_assert(sizeof(ZcBridgeMsgHdr) == 32u), align 8, 0 padding */
```

### Bridge v2 Hardening, Formal Proofs & Codegen Guarantees

- **Keyed Dual-RNS PolyMAC (Zero `__int128`, Zero Floats)**: Uses BabyBear (`P1 = 2013265921`) and KoalaBear (`P2 = 2130706433`) moduli packed as `(h1 << 31) | h2`, bit-for-bit identical across ISO C11 (`csrc/zc_bridge_shm.h` with 8-byte Horner blocking), generated Rust (`zc_bridge_compute_polymac`), and Python (`zclang.bridge.compute_polymac_tag`). Verified constant-time tag comparison (`zc_bridge_ct_eq_u64`) and strict monotonic anti-replay (`ZC_BRIDGE_ERR_REPLAY = -11`, `ZC_BRIDGE_ERR_AUTH = -12`).
- **Lean 4.36.0 Formal Proofs (`lean4/ZcBridgeAntiToctou.lean`)**: **21/21** public audited theorems (**27** theorems total including 6 private helper lemmas) verified with 0 imports, 0 warnings, and 0 `sorry` (`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`), covering read-once anti-TOCTOU isolation, fused single-pass tag equivalence (`fused_read_once_tag_equiv_two_pass`), keyed PolyMAC tamper detection (`polymac_keyed_byte_tamper_changes_tag`), strict monotonic anti-replay (`anti_replay_strict_monotonic_rejects_old`), constant-time equality (`ct_eq_u64_iff_eq`), batched ring bounds (`batch_ring_indices_no_oob`), and full-duplex channel isolation (`duplex_channels_disjoint_isolation`).
- **Zero-Panic-Across-FFI Rust Shims (`--emit-rust-shim`)**: Generated `#[no_mangle] pub extern "C" fn` wrappers never unwind via `assert!`/`panic!`. Null pointers return `None` for `Option<T>`, `Err(-1)` (or `uN::MAX` for unsigned errors) for `Result<T, E>`, or trap deterministically via `std::process::abort()` on non-fallible signatures.
- **Real C-ABI Linking & Padding-Safe Serialization**: `--emit-c-shim` defines `#define ZC_BRIDGE_IMPLEMENTATION` before `#include` to export real non-inline `zc_bridge_ffi_send`, `zc_bridge_ffi_recv_trusted_copy`, `zc_bridge_ffi_recv_untrusted`, and `zc_bridge_ffi_set_auth_key` symbols matching generated Rust `extern "C"` imports. Both Rust (`encode_wire`) and C11 shims serialize `#[repr(C)]` structs with deterministic zeroed padding bytes (zero `transmute_copy` / padding-read UB), ensuring identical PolyMAC/FNV-1a tags regardless of stack padding history.

---

## 3. Verified FFI Boundary Diagnostics (`E5501`–`E5503`)

Every `zc bridge` invocation runs `verify_bridge_boundary()` BEFORE emitting code and can write an **FFI Boundary Verification Certificate** (`--emit-cert cert.json`) or structured `--diag=ai` JSON diagnostics:

| Code | Kind | Trigger | Status / Resolution |
| :--- | :--- | :--- | :--- |
| **`E5501`** | `ffi_non_abi_type` | Non-C-ABI types crossing the boundary: Rust `String`/`Vec<T>`/`Box<T>`, non-`#[repr(C)]` Rust structs, non-`#[repr(uN)]` Rust enums, double references `&&T`, `T **`, or non-`extern` ZC structs with hidden padding or field reordering. | Annotate with `#[repr(C)]` (Rust) or `pub extern struct` / `pub packed struct` (ZC); pass slices `&[T]` / `const T[]`. |
| **`E5502`** | `ffi_aliasing_risk` | C `.h` functions taking multiple mutable pointer params (or mutable + const pointers of the same element type) **without** C11 `restrict`, which would violate Rust `&mut [T]` no-alias rules. | Add `restrict` to disjoint C pointer parameters (or explicitly opt out with `--allow-unchecked-c`). |
| **`E5503`** | `ffi_unbounded_raw_ptr` | C `.h` functions taking raw data pointers (`const uint8_t *p`, `int64_t *arr`, `void *`) without a paired length parameter (`size_t len` / `uint32_t len`). | Pair pointer + length (`const T * restrict ptr, size_t len`) or pass `--allow-unchecked-c`. |

Certificate per-function statuses:
- `PROVED_ZC_FARKAS` — ZC function verified by Law of Exclusivity (`E2012`), QTT linearity, and Farkas contracts.
- `CHECKED_C_RESTRICT` — C11 function verified for `restrict` non-aliasing and paired slice bounds.
- `CHECKED_RUST_SAFE` — Rust function verified for `#[repr(C)]`/`#[repr(uN)]` layout and safe slice/ref ABI.
- `REJECTED` — Blocked by `E5501`, `E5502`, or `E5503`.

Run `zc explain E5501` (or `E5502`, `E5503`, optionally with `--diag=ai`) for built-in examples and fixes.

---

## 4. Bidirectional Usage Examples

### A. ZC -> Safe Rust + ISO C11 Header (`inproc`)

```zc
// packet.zc
pub enum Status: u8 { Ok = 0, ErrBadLen = 1, ErrTag = 2 }
pub flags Perms: u8 { Read = 1, Write = 2, Exec = 4 }
pub extern struct Header { seq: u64, len: u32, status: u32 }
pub linear struct Lease { fd: i64 }

pub fn checksum(data: const u8[], scratch: u8[], hdr: &Header) -> u64 ! i32 {
    ...
}
```

```bash
zc bridge packet.zc \
  --mode inproc \
  --emit-rust out/packet_ffi.rs \
  --emit-header out/packet_ffi.h \
  --emit-cert out/packet_cert.json
```

Mappings emitted in `packet_ffi.rs`:
- `const u8[]` -> `&[u8]`, `u8[]` -> `&mut [u8]`, `&Header` -> `&mut Header`
- `?T` -> `Option<T>`, `T ! E` -> `Result<T, E>`
- `flags : u8` -> typed `Perms` struct with `has`, `any`, `bits`, `from_bits`
- `enum : u8` -> `#[repr(u8)] pub enum Status`
- `linear struct Lease` -> non-`Copy` `#[must_use]` Rust handle

### B. C11 Header -> Safe Rust (with `restrict` & slice-pair lifting)

```c
/* dsp.h */
#include <stddef.h>
#include <stdint.h>

int32_t dsp_mix(float * restrict out, size_t out_len,
                const float * restrict inp, size_t inp_len,
                int64_t * restrict out_energy);
```

```bash
zc bridge dsp.h --emit-rust out/dsp_safe.rs --emit-cert out/dsp_cert.json
```

Generates a 100% safe Rust signature:
```rust
pub fn dsp_mix(out: &mut [f32], inp: &[f32]) -> Result<i64, i32>
```
If `restrict` is omitted on `out` or `inp`, `zc bridge` rejects with **`E5502`** (`ffi_aliasing_risk`).

### C. Rust -> ISO C11 (Zero `cbindgen`, Zero Manual `extern "C"`)

```rust
// codec.rs
#[repr(C)]
pub struct FrameInfo { pub width: u32, pub height: u32 }

pub fn decode_frame(src: &[u8], dst: &mut [u8], info: &FrameInfo) -> Result<u64, i32> { ... }
pub fn find_marker(src: &[u8]) -> Option<usize> { ... }
```

```bash
zc bridge codec.rs \
  --emit-header out/codec_c.h \
  --emit-rust-shim out/codec_shim.rs \
  --emit-cert out/codec_cert.json
```

- `codec_c.h` compiles cleanly under strict `gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic` with `_Static_assert(sizeof(FrameInfo) == 8u, ...)`.
- `codec_shim.rs` exports `#[no_mangle] pub extern "C" fn decode_frame(...)` and `find_marker(...)` with zero-panic null-safe slice/ref guards (returning `None` / `Err(-1)` instead of unwinding across `extern "C"`) and matching `#[repr(C)]` `ZcBridgeResult_*` / `ZcBridgeOption_*` structs.

### D. Cross-Process Hardened SHM (`shm-trusted` & `shm-untrusted`)

```bash
zc bridge packet.zc \
  --mode shm-untrusted \
  --emit-header out/packet_shm.h \
  --emit-c-shim out/packet_shm.c \
  --emit-rust out/packet_shm.rs
```

Generates matching C11 (`zc_bridge_send_header` / `zc_bridge_recv_header` / `zc_bridge_header_set_auth_key` + exported `zc_bridge_ffi_*` symbols via `ZC_BRIDGE_IMPLEMENTATION`) and Rust (`HeaderShmProducer` / `HeaderShmConsumer` with `set_auth_key`, `encode_wire`, and `zc_bridge_validate_private_frame_auth`) typed channels with exact 32-byte `ZcBridgeMsgHdr` parity, padding-safe serialization, strict anti-replay, and keyed PolyMAC / FNV-1a validation.

### E. Cross-Language ThinLTO 0-ns Inlining Pipeline (`--print-lto-cmd`)

```bash
zc bridge packet.zc --print-lto-cmd
```

Prints the exact Clang (`-flto=thin`) + Rustc (`-C linker-plugin-lto -C embed-bitcode=yes`) + LLD link pipeline so hot functions inline across C, Rust, and ZC with zero FFI call overhead.

### F. Bridge v3: Auto-Planner & Polyglot Emitters (`--auto-plan`)

```bash
zc bridge api.zc --auto-plan \
  --emit-java ApiZcBridge.java \
  --emit-csharp Api.cs \
  --emit-go api.go \
  --emit-python api_py.rs
```

Generates contract-carrying bindings for **Java FFM**, **.NET / C#**, **Go**, and **Python (Arrow PyCapsule)**.
