# ZC Language Reference & Syntax Specification (v1.0)

**ZC** (`.zc`, CLI `zc`) is a systems programming language that compiles to strict ISO C11 with **zero heap allocations** (`0` calls to `malloc` / `calloc` / `realloc` / `free` in the runtime and emitted C11) and **no garbage collector**.

It is written for **C programmers** who want C's predictable memory layout, native C ABI, and bare-metal speed without C's silent UB and precedence traps.

> **How to read this document:**
> - Concepts are introduced strictly **in order** — no feature is used in an example before it has been defined.
> - Every syntax choice includes a **`Why:`** rationale explaining the concrete engineering reason behind it.
> - Whenever a syntax token or naming choice is a **convention / personal preference rather than a technical necessity**, it is explicitly marked in parentheses `(convention / stylistic — ...)`.

---

## Table of Contents

**Part I — Core Language**
1. [Primitive Types & Literals](#1-primitive-types--literals)
2. [Variables, Constants & Definite Assignment](#2-variables-constants--definite-assignment)
3. [Operators, Precedence & Numeric Safety](#3-operators-precedence--numeric-safety)
4. [Composite Types: Arrays, Slices, Structs, Enums, Flags, Option & Result](#4-composite-types-arrays-slices-structs-enums-flags-option--result)
5. [Functions, References (`&T`), UFCS & Visibility](#5-functions-references-t-ufcs--visibility)
6. [Control Flow](#6-control-flow)
7. [Compile-Time Execution & C Interop](#7-compile-time-execution--c-interop)

**Part II — Advanced Safety, Parallelism & Hardware-First Extensions**
8. [Static Contracts (`requires`, `ensures`, `invariant`)](#8-static-contracts-requires-ensures-invariant)
9. [Linear Typestate, Zero-Copy `#[wire]` & `#[deterministic]`](#9-linear-typestate-zero-copy-wire--deterministic)
10. [Parallelism (`par for` / `par reduce`) & Loop Fusion](#10-parallelism-par-for--par-reduce--loop-fusion)
11. [Relational Tables, Incremental Views & Phases (ZC 2.0)](#11-relational-tables-incremental-views--phases-zc-20)
12. [Toolchain & Diagnostics CLI](#12-toolchain--diagnostics-cli)

---

# Part I — Core Language

## 1. Primitive Types & Literals

### 1.1 Built-in Scalar Types

| ZC Type | C11 Equivalent | Notes |
|---|---|---|
| `i8`, `i16`, `i32`, `i64` | `int8_t` .. `int64_t` | Exact-width signed integers |
| `u8`, `u16`, `u32`, `u64` | `uint8_t` .. `uint64_t` | Exact-width unsigned integers |
| `i1`..`i64`, `u1`..`u64` | Smallest native int + exact bit mask / sign-ext | Arbitrary bit-width integers (e.g. `u6` has range `0..63`) |
| `usize`, `isize` | `size_t`, `ptrdiff_t` | Pointer-sized unsigned/signed integers |
| `f32`, `f64` | `float`, `double` | IEEE-754 floating point (non-trapping, exact rounding) |
| `bool` | `bool` | Distinct type (`true` / `false` only — integers like `1` are NOT implicitly truthy) |
| `void` / `unit` | `void` | Empty return type |
| `cstr` | `const char *` | NUL-terminated C string pointer (for C FFI / logs) |

- **Why exact-width names (`i32`, `u8`, `f64`) instead of C's `int` / `long`:** C's `long` is 32 bits on Windows x64 and 64 bits on Linux x64, causing silent cross-OS ABI bugs. Exact widths are unambiguous everywhere. *(The short spellings `i32`/`u8`/`f64` instead of `int32_t` are a stylistic convention for brevity.)*
- **Why arbitrary bit-width integers (`u1`..`u64`, `i1`..`i64`):** Network headers and hardware registers use odd bit fields (e.g. `u6`, `u12`). Crucially, the compiler knows the exact range of `u6` (`0..63`), so indexing a 64-element array with a `u6` eliminates the bounds check completely at compile time.

### 1.2 Integer & Float Literals

```zc
1000000         // decimal
1_000_000       // optional `_` digit separators
0xFF_00         // hexadecimal
0b1010_0101     // binary
0o755           // octal (explicit `0o` prefix)
42u32           // explicit type suffix
3.14f32         // 32-bit float literal (`3.14` defaults to `f64`)
```

- **Why explicit `0o` octal and forbidden `010` (`E1003`):** In C, writing a leading zero (`010`) silently means octal `8` instead of decimal `10`, a notorious bug in aligned tables and dates. ZC rejects leading-zero octal at parse time.
- **Why `_` separators:** Purely for human readability on large numbers and bitmasks *(stylistic convention, harmlessly ignored by the lexer)*.

### 1.3 Byte / Character Literals (`u8`)

- **Valid:** Single-quoted 1-byte ASCII or escape literals: `'G'`, `'\n'`, `'\r'`, `'\t'`, `'\0'`, `'\\'`, `'\''`, `'\x41'`.
- **Rejected (`E1001`):** Empty `''`, multi-char `'ab'`, and unescaped non-ASCII (`> 0x7F`).
- **Type is `u8` (not `const u8`):**
  - **Why `u8`:** In C, `'G'` has type `int` (4 bytes) and `char` has platform-dependent signedness (`signed` on x86 Linux, `unsigned` on ARM64 Linux). Making byte literals unconditionally `u8` removes platform-dependent signedness bugs.
  - **Why not `const u8`:** Like `42` (`i64`), a scalar literal is a by-value *rvalue* copied into a register (you cannot write `'G' = 0` anyway). Immutability is a property of the variable binding (`const` vs mutable), not the scalar value itself.

### 1.4 String Literals (`cstr`) vs Byte String Literals (`const u8[]`)

ZC has **two** distinct string literals for two distinct C-level jobs:

1. **C strings (`"hello"`, type `cstr`):**
   - NUL-terminated `const char *` with **no `.len` field**.
   - **Why:** Direct 0-overhead compatibility with C APIs (`printf`, POSIX paths, `extern "C"`).
2. **Byte strings (`b"GPU"`, type `const u8[]`):**
   - Immutable zero-copy `{ ptr, len }` view pointing to static read-only memory (`.rodata`), with **no implicit NUL** (binary-safe: can embed `\x00`, supports `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\xNN`, e.g. `b"_zcstream._udp.local\x00"`).
   - Supports statically known `.len`, indexing (`b"GPU"[0] == 'G'`), and sub-slicing (`b"hello"[1..4]`).
   - **Why `const u8[]` (unlike `'G': u8`):** Because `b"GPU"` is a pointer-and-length view into read-only `.rodata` — `const` prevents writing through it (`b"GPU"[0] = 'X'` is a compile error `E2001`).
   - *(The `b"..."` prefix itself is a convention borrowed from Python/Rust to distinguish length-prefixed raw byte slices from NUL-terminated C strings.)*

---

## 2. Variables, Constants & Definite Assignment

### 2.1 Variable Declarations & Constants

```zc
x := 0                  // mutable variable, type inferred (i64)
seq: u32 := 1           // mutable variable, explicit type
x = 1                   // reassignment

const MAX_SLOTS := 64            // compile-time immutable constant
const MAGIC: u32 := 0x5A43_4D34  // typed compile-time constant
```

- **Why `:=` for declarations and `=` for assignment:** Separating declaration (`:=`) from assignment (`=`) prevents accidental typos from silently creating a new variable or hiding an outer one, and enables clean type inference without C's ambiguous `T x` declaration grammar (where `a * b;` can be either a pointer declaration or a multiplication depending on typedefs). *(Using `:=` specifically — rather than `var` or `auto` — is a stylistic convention borrowed from Go/Odin.)*
- **Why mutable-by-default variables + explicit `const`:** Matches C programmers' mental model directly: local variables are mutable unless marked `const`, avoiding repetitive mutability annotations on every loop counter and accumulator. *(Note: this is a deliberate ergonomic trade-off vs immutable-by-default languages; safety is instead enforced on aliasing, bounds, and definite assignment.)*
- **Block scoping:** Strict C-style `{ ... }` lexical block scope.
- **Optional semicolons (`;`):** Newlines terminate statements naturally; `;` is optional (useful for multiple statements on one line). *(Stylistic choice — unambiguous because line breaks are tracked by the parser.)*

### 2.2 Definite Assignment & Explicit `uninit`

```zc
// Uninitialized declaration: MUST be assigned on every path before reading
val: i32
if cond {
    val = 10
} else {
    val = 20
}
// OK: compiler proves `val` is initialized on all paths.
// Reading before initialization is a hard compile error (E2015).

// Explicit uninitialized opt-out for DMA / I/O buffers (zero memset overhead):
buf: u8[4096] := uninit   // requires explicit type; emits bare `uint8_t buf[4096];`
```

- **Why definite assignment (`E2015`):** Reading uninitialized stack memory is one of C's most common sources of nondeterministic UB. Requiring initialization on every control-flow path eliminates it at zero runtime cost.
- **Why `uninit`:** For large DMA/I/O buffers that will immediately be overwritten by `read()` or hardware, forcing a `memset(..., 0, 4096)` wastes cycles. `uninit` makes skipping zero-init explicit and auditable. *(The keyword name `uninit` is a convention.)*

---

## 3. Operators, Precedence & Numeric Safety

### 3.1 Arithmetic & Explicit Overflow Modes

```zc
a + b    a - b    a * b    a / b    a % b     // standard arithmetic
a +% b   a -% b   a *% b                      // explicit modular wraparound (2's complement)
a +| b   a -| b                               // branchless saturating add / sub (clamps at min/max)
```

- **Compound assignments:** `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=`. The left-hand side expression is guaranteed to be evaluated **once** (no macro/side-effect double evaluation).
- **Why separate `+%`/`-%`/`*%` and `+|`/`-|`:** In C, signed integer overflow is UB while unsigned overflow silently wraps. Making modular wraparound (`+%`, e.g. RFC 1982 sliding sequence numbers) and saturation (`+|`, e.g. audio/pixel clamping) distinct operators communicates intent to both the reader and the compiler/verifier. *(The specific two-character spellings `+%` and `+|` are conventions borrowed from Zig.)*

### 3.2 Comparisons & Numeric Safety

```zc
0 <= x < n          // chained comparison: evaluates `x` once, tests `(0 <= x) and (x < n)`
-1 < 1u32           // evaluates to `true` (exact mathematical comparison, no unsigned promotion trap)
```

- **Why safe signed/unsigned comparison:** In C, `-1 < 1u` converts `-1` to `4294967295u` and silently evaluates to **`false`**. ZC compares mixed signed/unsigned integers mathematically so `-1 < 1u32` is always `true`.
- **Why chained comparisons (`0 <= x < n`):** Matches mathematical notation and evaluates the middle expression strictly once. *(Ergonomic convenience — not technically required over writing `(0 <= x) and (x < n)`.)*

### 3.3 Boolean & Bitwise Operators

```zc
// Boolean logic (word operators):
if ready and not closed or force { ... }

// Bitwise operators:
&   |   ^   ~   <<   >>

// Parentheses REQUIRED when mixing bitwise with comparisons (E1005):
if (flags & MASK) == ACTIVE { ... }   // OK
// if flags & MASK == ACTIVE { ... }  // COMPILE ERROR E1005!
```

- **Why `E1005` on unparenthesized bitwise + comparison:** In C, `==` binds tighter than `&`, so `flags & MASK == ACTIVE` silently parses as `flags & (MASK == ACTIVE)` — one of the oldest bugs in C history. Making any unparenthesized mix of `& | ^ << >>` with `== != < <= > >=` a hard parse error (`E1005`) eliminates the bug permanently.
  *(Note: mixing bitwise operators with `+` or `-` is currently NOT rejected by the parser; only comparisons trigger `E1005`.)*
- **Why `and` / `or` / `not` instead of `&&` / `||` / `!`:** Visually separates boolean logic from bitwise `&` / `|` and from the `!` result type operator (`T ! E`). *(Readability convention — not strictly required by the parser, since `!` is unary in expressions and binary in types.)*

### 3.4 Functional Numeric Casts & Branchless Operations

```zc
b := u8(val & 0xFF)          // functional cast (no C `(u8)x` ambiguity)
f := f64(count)
flag := u8(a > b)            // branchless bool -> int (0 or 1)

best := a > b ? a : b        // pure scalar branches -> branchless (cmov/csel); side-effecting branches -> short-circuit if/else
sel  := select(cond, a, b)   // always evaluates BOTH arguments -> guaranteed branchless select
cl   := clamp(x, lo, hi)     // branchless min / max / clamp / abs
```

- **Why functional casts `u8(x)` instead of C's `(u8)x`:** C-style `(T)x` casts are notoriously ambiguous in grammar (`(a)(b)` is either a cast or a function call depending on whether `a` is a typedef) and have tricky precedence (`(int)a + b` vs `(int)(a + b)`). Functional casts `T(x)` are unambiguous and always clearly parenthesized.
- **Why `cond ? a : b` AND `select(cond, a, b)`:** When both branches of `?:` are cheap pure scalar expressions (no calls, no `/` or `%`), the compiler lowers it branchlessly (`cmov` / `csel` / SIMD blend); if a branch has side effects or division (`cond ? f() : g()`), `?:` preserves short-circuit `if/else` semantics so the untaken branch does not run. `select(cond, a, b)` makes eager branchless evaluation explicit. *(Having `select` alongside `?:` is an explicit low-level convenience for hot loops, not strictly necessary when `?:` branches are pure.)*

---

## 4. Composite Types: Arrays, Slices, Structs, Enums, Flags, Option & Result

### 4.1 Quick Reference (C Mental Model)

| Concept | ZC Syntax | C11 Mental Model |
|---|---|---|
| Fixed-size array | `u8[16]`, `const u8[16]` | `uint8_t a[16]` (value, stack/embedded) |
| Slice (non-owning view) | `u8[]`, `const u8[]` | `{ uint8_t *ptr; size_t len; }` (2 registers, 0 copy) |
| Dynamic bounded array (0 malloc) | `u8[..]`, `u8[..1024]` | Arena-backed growable array (auto-colored, 0 heap) |
| Struct (auto-packed / SoA / packed / C-ABI) | `struct`, `soa struct`, `packed struct`, `extern struct` | `struct S` (layout explicitly chosen) |
| Typed enum | `enum Status: u8 { ... }` | `uint8_t` with compile-time range checks |
| Bitflags | `flags Perms: u8 { ... }` | Typed bitmask integer (`uint8_t`) |
| Optional value (no `NULL`) | `?u32` (`none`, `??`) | `{ bool is_some; uint32_t val; }` |
| Fallible result | `u32 ! i32` (`Ok`, `Err`, `?`) | `{ bool is_ok; union { uint32_t ok; int32_t err; }; }` |
| External opaque handle | `opaque UdpSocket` | Forward-declared typed OS/C handle |
| Raw pointer (`raw {}` / FFI) | `*u8`, `const *u8`, `*void` | Raw C pointer (`uint8_t *`), dereferenced only in `raw {}` |
| Lock-free SPSC pipe | `pipe i64[256]` | Lock-free single-producer/single-consumer ring buffer |

- **Why postfix `[]` / `[N]` / `[..]` and no `<...>` angle brackets:** In C/C++, types spiral inside-out (`int (*a[10])(void)`) and `<T>` creates lexer/parser conflicts with `<`, `>`, and `>>`. ZC keeps every type strictly linear and free of `<...>` ambiguity.

### 4.2 Fixed Arrays (`T[N]`), Slices (`T[]`) & Dynamic Bounded Arrays (`T[..]`)

```zc
// Fixed-size arrays:
zeros: u8[64]  := [..0]                                     // zero-filled, length inferred from type
hdr:   u8[16]  := [0x5A, 0x43, ..0]                         // prefix + default fill
lut:   u8[256] := [0..4 = 0xFF, 4..=7 = 0xAA, 10 = 1, ..0]  // range & indexed initializers
grid           := [0.0; 1024]                               // repeat value N times

// Slices (zero-copy sub-views with bounds checking, elided statically when proven in-bounds):
sub := hdr[0..4]           // slice of type `u8[]`, len == 4 (half-open [0, 4))
ro: const u8[] := hdr[0..4] // read-only view (writes fail with E2001)

// Dynamic bounded arrays (0 malloc — backed by stack/region arenas):
nums: i64[..] := [1, 2, 3]
xs            := i64[..][1, 2, 3]
```

- **Why slices (`T[]` vs `const T[]`) can be mutable despite being a "view":** "Non-owning view" means the slice does **not** allocate or free the underlying buffer (just like C++20 `std::span<T>` or a C `(ptr, len)` pair) — it does not mean read-only. `T[]` is a read-write window into an existing buffer; `const T[]` is a read-only window. Bundling `.ptr` and `.len` in two registers lets the compiler's Farkas solver statically prove loop accesses in-bounds and eliminate bounds checks (`0 ns`).
- **Why `T[..]` ("auto-colored" bounded dynamic arrays) instead of `malloc`/`realloc`:** Gives dynamic `push`/`pop` arrays while preserving the zero-heap guarantee. "Auto-colored" means the compiler statically inspects how each `T[..]` grows/shrinks and picks the optimal zero-malloc backing arena automatically:
  - **LIFO** (stack-ordered region lifetimes),
  - **Bipolar** (two arrays growing from opposite ends of a fixed buffer),
  - **Ring** (FIFO push/pop queue),
  - **PackedCompact** (relocatable compact slab when lifetimes interleave).
  *(The `[..]` bracket syntax is a convention to visually unify fixed `T[N]`, slice `T[]`, and growable `T[..]`.)*

### 4.3 Structs (4 Explicit Memory Layouts)

```zc
// 1. Default struct: compiler reorders fields by alignment to eliminate wasted padding
struct PacketMeta {
    flag: u8
    ts: u64
    kind: u8
}

// 2. Structure-of-Arrays (SoA): stores each field as a separate 128B-aligned contiguous array
//    when used as `Particle[N]`, unlocking automatic SIMD vectorization
soa struct Particle {
    x: f64
    y: f64
    vx: f64
    vy: f64
}

// 3. Bit-packed struct (network headers / hardware registers): zero padding, supports u1..u64,
//    always accessed via strict-aliasing-safe shift/mask + memcpy (zero alignment UB)
packed struct WireHdr {
    version: u4
    flags: u4
    seq: u32
}

// 4. C-ABI struct: exact C declaration order and ABI layout for direct .h FFI
extern struct CTimeSpec {
    tv_sec: i64
    tv_nsec: i64
}
```

- **Why 4 explicit struct layouts:** In C, a single `struct` mixes three incompatible goals (ABI compatibility, cache density, wire layout), forcing brittle `#pragma pack` and manual SoA rewrites. Separating `struct` (auto-compact), `soa struct` (SIMD columnar), `packed struct` (wire-safe), and `extern struct` (exact C ABI) makes layout an explicit, compiler-checked contract.

### 4.4 Typed `enum` & Bitflags (`flags`)

```zc
// Typed enum: exact underlying integer ABI (`sizeof(Status) == 1`)
pub enum Status: u8 {
    Ok = 0
    Busy = 1
    Err = 255
}

// Bitflags: auto-assigned power-of-2 bits with type-safe bit operations
pub flags Perms: u8 {
    Read                    // 1 << 0
    Write                   // 1 << 1
    Exec                    // 1 << 2
    None = 0                // explicit value (does NOT advance auto-bit)
    RW   = Read | Write     // composite mask
    All  = 0x07
}
// Supports: |, &, ^, ~, p.has(Perms.Read), p.any(Perms.RW), p.bits(), Perms.from_bits(x), u8(p)
```

- **Why typed `enum: u8`:** In C, an `enum`'s underlying size and signedness are implementation-defined. Explicit `: u8` guarantees exact ABI size (`1` byte) and checks every discriminant against the range at compile time.
- **Why first-class `flags`:** Replaces error-prone C `#define FLAG_A (1u << 0)` macros with a typed bitmask that prevents mixing unrelated flag sets. (`flags` is contextual — you can still name variables `flags`.)

### 4.5 Option (`?T`) and Result (`T ! E`)

```zc
// Option (?T): explicit absence without NULL pointer UB
fn find_zero(buf: const u8[]) -> ?i64 {
    for i in 0..buf.len {
        if buf[i] == 0 => return Some(i)
    }
    return none
}
idx := find_zero(data) ?? 0          // `??` provides a default value if `none`

// Result (T ! E): explicit error handling with zero exceptions
fn parse_port(val: i64) -> u16 ! i32 {
    if val < 1 or val > 65535 => return Err(-22)
    return Ok(u16(val))
}

fn connect(raw_port: i64) -> u16 ! i32 {
    port := parse_port(raw_port)?    // `?` propagates `Err(e)` immediately, else unwraps `Ok`
    return Ok(port)
}
```

- **Why `?T` and `T ! E`:** C uses magic sentinel values (`-1`, `NULL`, global `errno`) that callers routinely forget to check. Tagged value structs `{ ok, val }` live in registers with zero heap overhead and force callers to handle absence/errors explicitly.
- **Why `?T`, `??`, `T ! E`, and postfix `?`:** Compact, angle-bracket-free syntax for the two most common wrapper types in systems code. *(The specific symbols `?`, `??`, and `!` are conventions borrowed from Zig/Rust/Swift rather than a parser requirement.)*

### 4.6 Opaque Handles (`opaque`), Raw Pointers (`*T`) & Lock-Free Pipes (`pipe T[N]`)

```zc
// 1. Opaque external handle (no struct body — represents an OS/C/GPU handle):
pub opaque UdpSocket
// Unlike `struct`, `opaque` declares a distinct handle type whose internal fields are
// hidden (typically created/destroyed by `extern "C"` functions, preventing handle mix-ups).

// 2. Raw pointers (*T, const *T, *void):
//    Can be passed to/from C FFI anywhere; dereferencing (`raw_read`/`raw_write`/`ptr_add`)
//    is allowed ONLY inside an explicit `raw { ... }` block.

// 3. Lock-free SPSC thread pipe (zero malloc, bounded ring buffer):
//    `ch: pipe i64[256]` — single-producer / single-consumer channel between parallel tasks.
```

---

## 5. Functions, References (`&T`), UFCS & Visibility

### 5.1 Functions & Single-Level References (`&T`)

- Parameters are passed **by value** by default.
- To modify a caller's value in place, take a **non-null single-level reference `r: &T`** (C mental model: `T * restrict`).
- Nested `&&T` is forbidden; inside the function body, `r` auto-dereferences (`r.head`, not `r->head`).

```zc
struct Ring {
    slots: u32[64]
    head: u32
}

fn push_slot(r: &Ring, seq: u32) {
    r.slots[r.head] = seq
    r.head = (r.head + 1) & 63
}

fn put_u16_be(dst: u8[], val: u16) {
    dst[0] = u8(val >> 8)
    dst[1] = u8(val & 0xFF)
}
```

- **Why non-null single-level `&T` with aliasing checks (`E2012`):** Eliminates null-pointer checks and pointer-aliasing hazards (`swap(&a, &a)` is a compile error `E2012`), which lets the compiler emit C11 `restrict` safely for better codegen without requiring lifetime annotations.

### 5.2 Three Equivalent Call Styles (Including UFCS)

ZC has **no separate method block syntax**. Instead, **any** free function `fn f(x: T, ...)` or `fn f(x: &T, ...)` in scope can be called in method style by placing its first parameter before a dot (`.`) — known as **UFCS (Uniform Function Call Syntax)**:

```zc
ring := Ring { slots: [0; 64], head: 0 }

push_slot(&ring, 42)   // 1. Explicit & (C style)
push_slot(ring, 42)    // 2. Pass the mutable variable directly
ring.push_slot(42)     // 3. UFCS: first argument moves before the dot
```

- Passing a `const` variable or temporary expression to `&T` is always rejected (`E2001`).
- **Why UFCS:** Keeps one uniform concept (plain functions) instead of duplicating functions vs methods, allows adding helper operations to any struct without reopening its definition, and makes chained pipelines readable (`buf.trim().parse()`). *(Allowing both `push_slot(&ring, 42)` and bare `push_slot(ring, 42)` is an ergonomic convenience — the `&` at call sites is optional for visibility, not required by the compiler.)*
- **Why `.` everywhere (never `->` or `::`):** One universal member/namespace separator (`Status.Ok`, `r.head`, `ring.push_slot(42)`). In C, `->` exists only because of manual pointer dereferencing; with auto-deref `&T`, `.` is unambiguous everywhere. *(Using `.` for namespaces too is a stylistic choice for uniformity.)*

### 5.3 Monomorphized Generics & Module Visibility

```zc
// Compile-time specialized generics (zero runtime cost, zero vtables):
pub fn fill_bytes[const N: usize](dst: &u8[N], val: u8) {
    for i in 0..N {
        dst[i] = val
    }
}
```

- **Why `[T, const N: usize]` instead of `<T>`:** Brackets `[...]` eliminate the C++ `<` / `>` / `>>` comparison parsing ambiguity completely.
- **Visibility:** Top-level declarations and struct fields are **private to their `.zc` file** by default; prefix with `pub` to export them.
  - **Why private-by-default:** Prevents accidental API leakage and makes cross-module dependencies explicit (the opposite of C's everything-global-unless-`static` default). *(The keyword `pub` is a short convention.)*

---

## 6. Control Flow

### 6.1 `if` / `else` and Single-Line `=>`

```zc
// Multi-line bodies ALWAYS require { ... }:
if x > best {
    best = x
} else {
    count += 1
}

// Single-statement form on the SAME line using `=>`:
if x > best => best = x
if len < 6 => return Err(-22)
```

- **Why braces on multi-line + `=>` on single-line:** In C, braceless `if (c) stmt;` causes famous indentation bugs (*Apple `goto fail`*). Requiring `{ ... }` for multi-line bodies eliminates dangling-else and misaligned statements, while `=>` keeps one-line guard clauses concise on a single line. *(The exact symbol `=>` is a stylistic convention; it never conflicts with `>=`, which is a distinct lexer token.)*

### 6.2 Safe Assignments Inside `if` / `while` Conditions

```zc
// Bare assignment `if x = 0 { ... }` is a COMPILE ERROR.

// 1. Declare a new variable scoped to the `if` / `while` body:
if (n := read_len(buf)) > 0 {
    process(buf[0..n])
}
while (c := next_byte()) != 0 {
    handle(c)
}

// 2. Reassign an existing variable, then test after `;`:
if (n = read_len(buf); n > 0) {
    process(buf[0..n])
}
```

- **Why:** Prevents C's classic typo `if (x = 0)` (intended `==`) while still supporting scoped declarations in conditions cleanly without leaking `n` into the outer scope.

### 6.3 CPU Branch Placement Hints (`cold` / `hot`)

```zc
cold if len < 6 => return Err(-22)   // emits __builtin_expect((cond), 0)
hot if ready { send_fast() }         // emits __builtin_expect((cond), 1)
```

- **Why:** Moves rare error paths out of the L1 instruction cache without ugly C macro wrappers (`#define unlikely(x) __builtin_expect(!!(x), 0)`). *(Keyword names `cold`/`hot` are conventions chosen for readability.)*

### 6.4 Exhaustive `switch` (Zero Accidental Fallthrough)

```zc
// Statement switch (single-line or multi-line `{ ... }` blocks; use `_ => {}` to ignore remaining cases):
switch kind {
    0 => {
        log_data()
        handle_data()
    }
    1 => handle_ack()
    'a'..='z' => handle_ascii()
    _ => {}
}

// Expression switch (returns a value):
label := switch status {
    Status.Ok   => "ok"
    Status.Busy => "busy"
    Status.Err  => "err"
}
```

- **Why exhaustive and no implicit fallthrough:** C's `switch` falls through silently when a `break` is forgotten and silently ignores newly added `enum` variants. Requiring every arm to be self-contained and every case covered (or explicitly ignored via `_ => {}`) eliminates both bugs.

### 6.5 Loops (`for`, `while`), Ranges (`..` / `..=`) & Structured Exits (`stop` / `next`)

```zc
for i in 0..n { ... }          // half-open [0, n)
for i in 0..=255 { ... }       // inclusive [0, 255] — overflow-safe even at u8/u64 max!

outer: for i in 0..rows {
    for j in 0..cols {
        if grid[i * cols + j] == 0 => stop outer   // exit outer loop cleanly (no `goto`)
        if skip[j] => next                         // skip to next iteration
    }
}
```

- **Why `..=` is overflow-safe:** In C, `for (uint8_t i = 0; i <= 255; i++)` is an infinite loop because `u8` wraps back to `0`. ZC's `0..=255` lowers safely without wraparound.
- **Why `stop` / `next` instead of `break` / `continue`:** *(Partly stylistic convention — removes `break` ambiguity with `switch` and makes loop exits read plainly, though a preference rather than a strict technical requirement.)*

### 6.6 Block Return (`=> val` and Labeled `=> :lbl val`)

```zc
found := search: {
    for i in 0..n {
        if arr[i] == target {
            => :search i                      // exit labeled block early with value `i`
        }
    }
    => -1                                     // default block result
}
// Implicit tail expressions (`{ a := 1; a + 2 }`) also work.
```

- **Why:** Allows returning a value cleanly out of a nested loop without mutating an outer sentinel variable or using `goto`.
- **Why `stop outer` has no `:` while `=> :search i` has `:`:** `stop` / `next` only ever accept a label name, so `outer` is unambiguous. By contrast, `=>` is followed by an expression (`=> x` returns variable `x`), so `:search` explicitly disambiguates a block label from a variable named `search`. *(The exact `=> :lbl val` spelling is a convention.)*

---

## 7. Compile-Time Execution & C Interop

```zc
// Compile-time constants & conditional compilation (replaces C #ifdef / #define):
comptime if target.os == "windows" {
    // Windows-specific code (still syntax-checked!)
}

// Direct C header import (0 ns FFI overhead, full -flto inlining):
cimport "zcrudp_fec_ge.h"

// Explicit extern C declarations:
extern "C" {
    fn puts(s: cstr) -> i32
}

// Raw pointer dereference is confined to explicit `raw { ... }` blocks:
fn peek(p: const *u8) -> u8 {
    return raw { raw_read(p) }
}
```

- **Why `comptime if` instead of `#ifdef`:** C preprocessor macros bypass the type checker and hide syntax errors in inactive branches. `comptime if` is parsed and evaluated by the compiler itself.
- **Why `raw { ... }` for raw pointers:** Isolates unchecked C pointer arithmetic into auditable blocks so the rest of the program stays memory-safe and bounds-checked.

---

# Part II — Advanced Safety, Parallelism & Hardware-First Extensions

> Everything in Part II is **optional** — you can write complete, C-speed ZC programs using only Part I. Part II provides compile-time proof and hardware-acceleration tools when you need them.

## 8. Static Contracts (`requires`, `ensures`, `invariant`)

```zc
fn ring_advance(head: i64, cap: i64) -> i64
    requires(cap > 0)
    requires(0 <= head and head < cap)
    ensures(0 <= result and result < cap)
{
    nxt := head + 1
    if nxt == cap { 0 } else { nxt }
}

fn sum_to(n: i64) -> i64
    requires(n >= 0)
    ensures(result == n)
{
    i := 0
    while i < n
        invariant(0 <= i and i <= n)
        decreases(n - i)
    {
        i += 1
    }
    i
}
```

- **Why:** Lets the compiler prove preconditions, postconditions, loop termination, and array bounds statically using exact rational linear/SOS algebra (zero SMT/Z3, zero floating-point solver error):
  1. **`PROVED_FARKAS`:** emits a machine-checkable integer proof certificate (`--emit-proof-cert`) and **elides the runtime check (`0 ns`)**.
  2. **`VIOLATED` (`E5201`–`E5204`):** reports an exact integer counterexample (`x*`) at compile time.
  3. **`RUNTIME_CHECKED` (`W5205`, or `E5205` under `--strict`):** nonlinear/complex obligations degrade honestly to checked runtime assertions (`--contracts=check|debug|assume|strict`).
- **Context-sensitive clauses:** `requires`, `ensures`, `invariant`, `decreases` are **not** reserved keywords — you can still name variables `result` or `invariant`.

---

## 9. Linear Typestate, Zero-Copy `#[wire]` & `#[deterministic]`

### 9.1 `linear struct` (Must-Use-Exactly-Once Protocol States)

```zc
pub linear struct ConnInit   { id: i32 }
pub linear struct ConnAuthed { id: i32, epoch: i32 }

fn handshake(c: ConnInit) -> ConnAuthed {
    id := c.id
    drop(c)                          // explicitly consume old state (0 runtime cost)
    ConnAuthed { id: id, epoch: 1 }
}
```

- **Why:** Prevents protocol bugs (using a connection after closing it, forgetting to close a file/lock, or replaying a one-shot handshake token) at **0 bytes runtime overhead**: double-use fails with `E3001`, forgetting to consume on any branch fails with `E3002`, and sharing fails with `E3003`.

### 9.2 Zero-Copy `#[wire(...)]` on `packed struct`

```zc
#[wire(magic = 0x5A433031, version = 1, endian = "le")]
packed struct PacketHdr {
    magic: u32
    version: u16
    flags: u16
}
// Auto-generates strict-aliasing-safe memcpy methods:
//   PacketHdr.validate_wire(buf: const u8[]) -> PacketHdr ! i32
//   PacketHdr.encode_wire(val: PacketHdr, buf: u8[]) -> u64 ! i32
//   PacketHdr.wire_size() -> u64
```

- **Why:** Eliminates boilerplate packet parsers and undefined C pointer casts (`(PacketHdr *)buf`) by generating alignment-safe `memcpy` encode/validate functions automatically. Adding `schema = "dag"` wires `validate_wire` to the Lean 4.36.0-generated $O(N)$ DAG validator.

### 9.3 `#[deterministic]` Effect Guard

- Annotating a function with `#[deterministic]` rejects (`E5301`) `raw {}` and ambient OS clock/network/filesystem/RNG calls (directly or transitively) — built for Deterministic Simulation Testing (`std/sim`).

---

## 10. Parallelism (`par for` / `par reduce`) & Loop Fusion

### 10.1 Proof-Carrying CPU & GPU Parallel Loops

```zc
par for i in 0..n { ... }                             // multi-CPU pool (disjoint writes proven statically: E5101)
par(cpu, threads = 4) for i in 0..n { ... }           // explicit thread cap
par(numa) for i in 0..n { ... }                       // NUMA-aware affinity
par(steal) for i in 0..n { ... }                      // Chase-Lev work-stealing
par(gpu) for i in 0..n { ... }                        // GPU device 0 (`--emit-gpu=wgsl|msl|opencl|all`)
par(gpus, tile = 256, halo = 1) for i in 1..n - 1 {   // multi-GPU stencil with halo
    out[i] = 0.25f32 * a[i - 1] + 0.5f32 * a[i] + 0.25f32 * a[i + 1]
}
s := par(all) reduce(+) i in 0..n { a[i] * b[i] }     // deterministic bit-exact parallel reduction (E5102)
```

- **Why:** Data races in C/OpenMP fail silently at runtime. ZC statically proves write-disjointness via Farkas/Diophantine integer checks (`E5101`), verifies associative reductions (`E5102`), and rejects non-GPU-safe constructs (`E5105`–`E5106`) at compile time.

### 10.2 Automatic Inter-Loop Fusion

- Adjacent `for` / `par for` loops over identical `[lo, hi)` ranges are automatically fused when legally proven, contracting dead intermediate buffers (`tmp[i]`) into CPU registers (zero DRAM round-trips).
- Opt out per loop with `#[no_fuse]`, globally with `--no-fusion`, or inspect metrics with `--dump-fusion`.

---

## 11. Relational Tables, Incremental Views & Phases (ZC 2.0)

> All ZC 2.0 keywords (`table`, `state`, `cap`, `incremental`, `view`, `from`, `where`, `group_by`, `join`, `on`, `fixpoint`, `reach`, `via`, `phase`, `reads`, `writes`, `transitions`) are **strictly contextual** — they remain valid variable/field names everywhere else.

### 11.1 State-Partitioned SoA Tables (`table` / `state`)

```zc
pub table Entities [cap 1024] {
    state Alive {
        pos_x: f32 @spatial(morton)
        pos_y: f32
        vel_x: f32
        vel_y: f32
        team: i64
        hp: i32 invariant(hp > 0)
    }
    state Dead {
        pos_x: f32
        pos_y: f32
        timer: f32
    }
}
```

- **Why:** In games and simulations, storing `is_alive` flags inside an AoS struct causes branch mispredictions and cache waste. Partitioning states into dense SoA arrays gives zero-branch iteration (`for e in Entities.Alive { ... }`), $O(1)$ swap-remove state transitions (`Entities.move_state(h, Alive -> Dead, ...)`), and statically checked column invariants (`E5403`).

### 11.2 Incremental Views (`incremental view`)

```zc
pub incremental view TeamScore :=
    from Entities.Alive
    where hp > 0
    group_by team
    sum(hp)

pub incremental view Hits :=
    join a in Units.Alive, b in Towers.Alive
    on a.cell == b.cell
    where a.hp > 0

pub incremental view Powered :=
    fixpoint reach from Sources via Cables
```

- **Why:** Instead of recomputing queries from scratch every frame, ZC differentiates them algebraically (DBSP $\mathbb{Z}$-set deltas) so updates run in $O(|\Delta|)$ while remaining bit-identical to full recomputation (`ViewName.sync()`, `.get(key)`, `.count()`, `--dump-dbsp`).

### 11.3 Effect-Declared Phases (`phase` / `run_phases`) & Time Operations

```zc
pub phase Physics
    reads(Entities.Alive.vel_x, Entities.Alive.vel_y)
    writes(Entities.Alive.pos_x, Entities.Alive.pos_y)
    transitions(Entities: Alive -> Dead)
    on cpu
{
    for e in Entities.Alive {
        e.pos_x += e.vel_x
        e.pos_y += e.vel_y
    }
}
```

- **Why:** Undeclared reads (`E5401`) or writes (`E5402`) are compile errors, allowing `run_phases(Physics, Ai, Render)` to build a conflict-free parallel execution wave schedule automatically (`--dump-phases`).
- **Zero-`malloc` value-time operations on any `table`:** `snap := Entities.snapshot()`, `Entities.restore(snap)`, `patch := Entities.diff(snap)`, `Entities.apply_patch(patch)`, and `alt := Entities.fork()`.

---

## 12. Toolchain & Diagnostics CLI

| Command | Purpose |
|---|---|
| `zc init <name>` / `zc build` / `zc run` / `zc test` | Project scaffold, incremental SHA-256 C11 build, execution, test runner |
| `zc fmt file.zc` (`--check`, `--stdout`) | Canonical formatter |
| `zc verify file.zc` (`--strict`, `--emit-proof-cert`) | Sub-50ms static contract & Farkas verification (skips C11 codegen) |
| `zc explain E2012` / `zc explain --list` | Built-in error guide with minimal bad/good examples |
| `zc fix file.zc` (`--dry-run`) | Apply compiler-verified quick fixes |
| `zc bridge api.zc --emit-rust ... --emit-header ...` | Verified bidirectional C / Rust / ZC / Java / C# / Go / Python ABI bridge |
| `zc lift legacy.c -o out.zc --verify` | Deterministic zero-LLM C11-to-ZC lifter with differential verification |
| `zc lsp` | Language Server Protocol server (VS Code / Neovim) |
| `--diag=human\|ai\|json\|sarif` | Diagnostic output format (`ai` = compact token-dense JSON with verified edits) |
