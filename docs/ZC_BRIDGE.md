# `zc bridge` — Bidirectional Polyglot Verified ABI Bus (`C <-> Rust <-> ZC`)

`zc bridge` statically verifies FFI boundaries across **ZC (`.zc`)**, **ISO C11 (`.h`)**, and **Rust (`.rs`)**, emits zero-manual-`unsafe` safe wrappers and strict ISO C11 headers with compile-time `_Static_assert` layout proofs, and generates hardened cross-process shared-memory channels backed by `csrc/zcvid_bridge_shm.h`.

---

## 1. Security & Transport Modes (`--mode`)

| Mode | Isolation & Guarantees | Typical Latency | Use Case |
| :--- | :--- | :--- | :--- |
| **`inproc`** (default) | Direct C-ABI calls with compile-time layout assertions (`_Static_assert` + Rust `const _: [(); N]`), ZC Law of Exclusivity (`E2012`), C11 `restrict` audit (`E5502`), and Clang+Rustc ThinLTO cross-language inlining. | **~0–2 ns** (inlined under ThinLTO) | High-frequency kernels, codecs, SIMD math, embedded engines |
| **`shm-trusted`** | Split-page MMU `RO`/`RW` SPSC ring (`csrc/zcvid_bridge_shm.h`) via anonymous `memfd_create`/`MAP_SHARED` (dynamic `sysconf(_SC_PAGESIZE)` — 16 KiB Apple Silicon / 4 KiB x86-64). Producer maps consumer control `PROT_READ`; consumer maps producer data+control `PROT_READ`. | **~40–90 ns** | Cooperative multi-process services / worker pools |
| **`shm-untrusted`** | **Anti-TOCTOU hardened channel**: read-once/copy-once from shared memory into caller's private non-shared buffer, local register clamping of untrusted `prod_head`/`payload_len`, followed by magic + schema + length + 64-bit FNV-1a integrity verification **solely on the private copy** (plus sealed `memfd` zero-copy for large immutable payloads). | **~100–250 ns** | Untrusted plugins, sandboxed decoders, hostile peers |

---

## 2. Exact 32-Byte Wire Frame Header (`ZcBridgeMsgHdr`)

Shared bit-for-bit between ISO C11 (`csrc/zcvid_bridge_shm.h`) and generated Rust (`--emit-rust --mode shm-*`):

```c
typedef struct ZcBridgeMsgHdr {
    uint32_t magic;          /* offset  0: 0x5A434252u ("ZCBR") */
    uint16_t schema_version; /* offset  4: 1u */
    uint16_t flags;          /* offset  6: 0=none, 1=sealed_fd, 2=fnv1a_tag */
    uint32_t msg_type;       /* offset  8: deterministic FNV-1a 32-bit struct ID */
    uint32_t payload_len;    /* offset 12: exact payload byte length */
    uint64_t seq;            /* offset 16: monotonic sequence number */
    uint64_t payload_tag;    /* offset 24: FNV-1a-64(24B LE header prefix || payload) */
} ZcBridgeMsgHdr; /* _Static_assert(sizeof(ZcBridgeMsgHdr) == 32u), align 8, 0 padding */
```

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
- `codec_shim.rs` exports `#[no_mangle] pub extern "C" fn decode_frame(...)` and `find_marker(...)` with null-safe slice reconstruction and matching `#[repr(C)]` `ZcBridgeResult_*` / `ZcBridgeOption_*` structs.

### D. Cross-Process Hardened SHM (`shm-trusted` & `shm-untrusted`)

```bash
zc bridge packet.zc \
  --mode shm-untrusted \
  --emit-header out/packet_shm.h \
  --emit-c-shim out/packet_shm.c \
  --emit-rust out/packet_shm.rs
```

Generates matching C11 (`zc_bridge_send_header` / `zc_bridge_recv_header`) and Rust (`HeaderShmProducer` / `HeaderShmConsumer`) typed channels with exact 32-byte `ZcBridgeMsgHdr` parity and read-once FNV-1a validation!

### E. Cross-Language ThinLTO 0-ns Inlining Pipeline (`--print-lto-cmd`)

```bash
zc bridge packet.zc --print-lto-cmd
```

Prints the exact Clang (`-flto=thin`) + Rustc (`-C linker-plugin-lto -C embed-bitcode=yes`) + LLD link pipeline so hot functions inline across C, Rust, and ZC with zero FFI call overhead.
