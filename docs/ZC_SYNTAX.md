# ZC (`.zc`) — Official Language Specification (v1.0 Charter)

**ZC** is a heapless, zero-GC, zero-lifetime-annotation systems programming language that compiles to strict ISO C11 with formal AARA memory bounds (backed by Lean 4 proofs), automatic storage coloring (`LIFO` / `Bipolar` / `Ring` / `PackedCompact`), lock-free structured concurrency, and portable 128-bit/256-bit SIMD.

ZC is designed for C programmers who want C's mechanical clarity and bare-metal speed without C's historical syntax footguns.

---

## 1. Identity & Toolchain
- **Language Name:** `ZC`
- **File Extension:** `.zc`
- **CLI Compiler:** `zc` (legacy alias `zclang` preserved for compatibility)
- **Zero Heap Guarantee:** `0` calls to `malloc` / `calloc` / `realloc` / `free` in the runtime and emitted C11.

## 2. Declarations, Constants, Definite Assignment & `uninit`
- **Variable declaration (mutable, type inferred or explicit):**
  ```zc
  x := 0
  seq: u32 := 1
  ```
- **Definite assignment (uninitialized until assigned on all paths):**
  ```zc
  val: i32
  if cond {
      val = 10
  } else {
      val = 20
  }
  use(val) // statically proven initialized; reading before init is E2015
  ```
- **Explicit uninitialized opt-out (`uninit` — zero `memset` for DMA/I/O buffers):**
  ```zc
  buf: u8[4096] := uninit // requires explicit type; emits bare `uint8_t buf[4096];`
  ```
- **Reassignment:** `x = 1`
- **Compile-time / immutable constant:**
  ```zc
  const MAX_SLOTS := 64
  const MAGIC: u32 := 0x5A43_4D34
  ```
- **Block scoping:** Strict C-style `{ ... }` block scope (no JS `var` hoisting).
- **Optional semicolons (`;`):** Newlines terminate statements naturally; `;` is optional (permitted for multi-statement lines or C habit).
- **Optional digit separators (`_`):** `1000000` and `1_000_000`, `0xFF_00`, `0b1010_0101`, `0o755` (legacy leading-zero octal like `010` is forbidden to prevent silent decimal/octal bugs).
- **Compound assignments (single LHS evaluation):** `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=`.

## 3. Functions, Uniform Access & UFCS (Zero `::`, Zero `impl`, Zero `self`)
- **Single function keyword:** `fn`
  ```zc
  fn push_slot(mut r: RingArq, seq: u32) {
      r.slots[r.head] = seq
      r.head = r.head +% 1
  }
  ```
- **Dot `.` everywhere (zero `::`):** `Frame.new(...)`, `r.head`, `ring.push_slot(42)`.
- **UFCS (Uniform Function Call Syntax):** Any function `fn f(x: T, ...)` or `fn f(mut x: T, ...)` in scope may be called either as `f(x, ...)` or as `x.f(...)`.
- **Module-level visibility:** Declarations and struct fields are private to their `.zc` file by default; prefix with `pub` to export across modules.

## 4. Control Flow Without Footguns
- **Safe `if` / `while` assignments (no Yoda conditions needed):**
  - `if (n := read_len(wire)) > 0 { ... }` — declares `n` scoped to the `if` branch.
  - `if (n = read_len(wire); n > 0) { ... }` — reassigns an existing `n` before testing `n > 0`.
  - `while (c := next_byte()) != 0 { ... }` — loop-scoped declaration.
  - Bare `if x = 0 { ... }` is a **compile error**.
- **Single-line `if` without `{}` (immune to Apple `goto fail`):**
  ```zc
  cold if wire.len < 6 => return Err(-22)
  if x > best => best = x
  ```
  Single-line `=>` binds strictly to one statement on the same line; multi-line bodies require `{ ... }`.
- **CPU branch placement hints (L1 I-cache):**
  - `cold if cond { ... }` / `cold if cond => ...` → `__builtin_expect((cond), 0)` (moves error/rare code out of the hot path).
  - `hot if cond { ... }` / `hot if cond => ...` → `__builtin_expect((cond), 1)`.
- **Exhaustive `switch` without `break` (zero accidental fallthrough):**
  ```zc
  switch kind {
      0 => handle_data()
      1 => handle_ack()
      _ => return Err(-74)
  }
  ```
- **Unambiguous loop control & inclusive ranges (`..` and `..=`):**
  - `for i in 0..n { ... }` (half-open `[0, n)`) and `for i in 0..=255 { ... }` (closed `[0, 255]`, overflow-safe even at `u8`/`u64` max!).
  - `stop` (exits the loop; replaces `break`) and `next` (skips to next iteration; replaces `continue`).
  - Labeled loops for structured multi-level exits without spaghetti `goto`: `outer: for ... { stop outer }`.
- **Explicit block return (`=> val`) & labeled block early return (`=> :lbl val`):**
  ```zc
  found := search: {
      for i in 0..n {
          if arr[i] == target {
              => :search i
          }
      }
      => -1
  }
  ```
  - Implicit tail expressions (`{ a := 1; a + 2 }`) remain supported alongside explicit `=> expr` and unit `=> :lbl`.

## 5. Operators, Precedence & Numeric Safety
- **Word boolean operators:** `and`, `or`, `not`.
- **Bitwise operators (`&`, `|`, `^`, `~`, `<<`, `>>`):** Parentheses are **required** when mixing bitwise operators with comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`) or arithmetic (`+`, `-`) — eliminating C's infamous `flags & MASK == ACTIVE` bug.
- **Mathematical chained comparisons:** `0 <= x < n` evaluates `x` once and tests `(0 <= x) and (x < n)`.
- **Safe signed/unsigned comparisons + explicit wraparound:**
  - Comparing signed and unsigned integers (`-1 < 1u32`) computes the exact mathematical result (`true`) with zero silent sign-to-unsigned wraparound bugs.
  - Intentional modular arithmetic (e.g. RFC 1982 sliding windows): `+%`, `-%`, `*%` + functional bit-cast `i32(a -% b) < 0`.

## 6. First-Class Branchless Programming
- **Branchless ternary / select:** `cond ? a : b` and `select(cond, a, b)` compile to branchless `cmov` / `csel` (and `u8x16_select` / `f32x4_select` in SIMD).
- **Branchless bool-to-int conversions:** `u1(a > b)`, `u8(a > b)`, `i32(x == y)`.
- **Branchless saturating arithmetic & math:** `+|`, `-|`, `min(a, b)`, `max(a, b)`, `clamp(x, lo, hi)`, `abs(x)`.

## 7. Angle-Bracket-Free Type System
| Concept | ZC Syntax | C Mental Model |
|---|---|---|
| Arbitrary-width integers | `u1`..`u64`, `i1`..`i64` | Smallest native int + exact bit mask / sign-ext; static BCE (`u6` into `u32[64]` = 0 checks!) |
| Fixed embedded array | `u8[16]`, `const u8[16]` | `uint8_t a[16]` |
| Non-owning view (slice) | `u8[]`, `const u8[]` | `{ uint8_t *ptr; size_t len; }` (2 registers, 0 copy) |
| Dynamic bounded array (0 malloc) | `u8[..]`, `u8[..1024]` | Auto-colored `LIFO` / `Bipolar` / `Ring` / `PackedCompact` |
| Lock-free thread pipe | `pipe i64[256]` | Lock-free SPSC ring buffer (19× faster than `pthread_mutex`) |
| Optional value (anti-`NULL`) | `?u32` (`none`, `??`) | `{ bool ok; uint32_t val; }` — absence without error |
| Fallible result | `u32 ! i32` (`Ok`, `Err`, `?`) | `{ bool ok; uint32_t val; int32_t err; }` — value or error code |
| External typed handle | `opaque UdpSocket` | Forward-declared typed C/OS/GPU handle |
| Raw pointer (FFI / `raw {}`) | `*u8`, `const *u8`, `*void` | Raw C pointer (`uint8_t *`), dereferenceable inside `raw { ... }` |
| Generics (monomorphized) | `fn copy[const N: usize](...)` | Zero-cost static specialization (zero `::<T>` turbofish) |

## 8. Structs, Typed `enum`, Bitflags (`flags`) & Fixed Array Initializers
- **Three explicit `struct` layouts (zero wasted padding):**
  1. **`struct S { ... }` (default — L1 cache optimal):** Compiler automatically reorders fields by descending alignment to minimize padding.
  2. **`packed struct H { ... }` (network / bitfields):** Zero padding, exact bit-packed layout supporting `u1`..`u64` fields via portable shift/mask + `memcpy` (zero alignment UB).
  3. **`extern struct C { ... }` (C-ABI FFI):** Exact C declaration order and ABI layout for direct `.h` interop.
- **Typed `enum` with explicit underlying integer representation & optional newline commas:**
  ```zc
  pub enum Status: u8 {
      Ok = 0
      Busy = 1
      Err = 255
  }
  ```
  Compiles to exact `uint8_t` ABI (`sizeof(Status) == 1`) with compile-time discriminant range checks.
- **Bitflags (`flags`, contextual top-level declaration):**
  ```zc
  pub flags Perms: u8 {
      Read                    // auto 1 << 0
      Write                   // auto 1 << 1
      Exec                    // auto 1 << 2
      None = 0                // explicit value (does NOT advance auto-bit)
      RW   = Read | Write     // composite mask expression
      All  = 0x07             // user-defined hex/int pattern
  }
  ```
  Defaults to `u32` if `: uN` is omitted; supports `|`, `&`, `^`, `~`, `.has(f)`, `.any(m)`, `.bits()`, `Perms.from_bits(x)`, and `u8(p)`. (`flags` remains usable as a normal variable/field identifier.)
- **Ergonomic fixed-size array initializers (`T[N]`):**
  ```zc
  zeros: u8[64]  := [..0]                   // or [0; ..] — length inferred from type
  hdr:   u8[16]  := [0x5A, 0x43, ..0]       // prefix + default fill
  lut:   u8[256] := [0..4 = 0xFF, 4..=7 = 0xAA, 10 = 1, ..0]  // range & indexed fills
  ```

## 9. `comptime`, `cimport` & Zero-Overhead C/Zig Interop
- **`comptime if`:** Type-checked conditional compilation (`comptime if target.os == "windows" { ... }`) and compile-time constants replacing C `#ifdef`/`#define`.
- **`cimport "header.h"`:** Automatically reads C/Zig-exported `.h` prototypes, structs, enums, and `#define` constants with 0 ns FFI overhead (and full `-flto` cross-language inlining).
- **First-party network stdlib:** `std/net` (raw OS UDP sockets) + `std/zcrudp` (wired directly to `zcrudp` zero-malloc C headers, ready for a 1-to-1 pure `.zc` implementation later).

## 10. AI-First Diagnostics & Tooling CLI
- **Diagnostic output formats (`--diag=human|ai|json|sarif`):**
  - `--diag=human` (default): Concise multi-span source diagnostics with cross-file `:::` related spans and verified quick-fix previews.
  - `--diag=ai`: Token-dense, zero-ANSI JSON (`{exit_code, diagnostics: [{code, severity, kind, root, loc, src, message, related, facts, fixes}]}`) with zero-roundtrip receiver/callee context and speculatively verified edits (`verified: true`).
  - `--diag=sarif`: SARIF 2.1.0 output for CI/IDE code-scanning integration.
- **Built-in error reference (`zc explain`):**
  - `zc explain E2012` / `zc explain E2015` / `zc explain E5101` — prints cause, minimal bad/good examples, and fix guidance (`--diag=ai` emits JSON).
  - `zc explain --list` — lists all documented diagnostic codes.
- **Automated verified fixes (`zc fix`):**
  - `zc fix file.zc --dry-run` — previews speculatively verified edits without writing.
  - `zc fix file.zc` — applies verified fixes in-place.
