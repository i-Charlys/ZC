# ZC Language Reference

**ZC** (`.zc`, CLI `zc`) is a heapless, data-oriented systems language compiling to strict ISO C11 with **zero heap allocations** (`0` calls to `malloc`/`calloc`/`realloc`/`free`) and **no garbage collector**.

> **Design philosophy (anti-OOP):** ZC has **no classes, no inheritance, no vtables, no exceptions, and no Rust-style `'a` lifetime annotations**. Data lives in flat values, stack/virtual-memory arenas, and state-partitioned SoA `table`s. Behavior lives in free functions (with UFCS), zero-cost `contract`s, incremental `view`s, and effect-declared `phase`s.

See [docs/README.md](README.md) for the full documentation index and common gotchas.

---

## Quick Translation: Coming from C or Rust?

| Concept | C / Rust | Canonical ZC |
| :--- | :--- | :--- |
| Mutable local | `int x = 0;` / `let mut x = 0;` | `x := 0` |
| Constant | `const int N = 64;` | `const N := 64` |
| Non-null mutable ref | `T * restrict r` / `&mut T` | `&T` *(auto-derefs via `.`; no `*r`)* |
| Read-only / mutable slice | `(const T*, size_t)` / `&[T]`, `&mut [T]` | `const T[]` / `T[]` |
| Raw C pointer | `T *` / `*mut T` | `*T` *(deref only inside `raw { ... }`)* |
| Optional / Fallible | `Option<T>` / `Result<T, E>` | `?T` / `T ! E` *(unpack with `switch`, `?`, `??`)* |
| Branching / Loops | `match` / `break` / `continue` | `switch` / `stop` / `next` |
| Namespaces / Members | `::` / `.` | `.` *(everywhere: `Status.Ok`, `x.f()`)* |

---

## Table of Contents

**Part I — Core Language**
1. [Types & Literals](#1-types--literals)
2. [Variables, Constants & Definite Assignment](#2-variables-constants--definite-assignment)
3. [Operators, Numeric Safety & Precedence](#3-operators-numeric-safety--precedence)
4. [Composite Types](#4-composite-types)
5. [Functions, References (`&T`), UFCS, `contract` & Modules](#5-functions-references-t-ufcs-contract--modules)
6. [Control Flow (`if`, `guard`, `switch`, Loops, `defer`/`errdefer`)](#6-control-flow)
7. [Compile-Time Execution & C Interop](#7-compile-time-execution--c-interop)

**Part II — Safety, Parallelism & Data-Oriented Model**
8. [Static Contracts & `ghost` Code](#8-static-contracts--ghost-code)
9. [Linear Typestate, `#[wire]` & `#[deterministic]`](#9-linear-typestate-wire--deterministic)
10. [Parallelism (`par for` / `par reduce`) & Loop Fusion](#10-parallelism-par-for--par-reduce--loop-fusion)
11. [Relational Tables, Incremental Views & Phases](#11-relational-tables-incremental-views--phases)
12. [Toolchain CLI](#12-toolchain-cli)

**Appendix**
- [Appendix A — Diagnostic Code Families](#appendix-a--diagnostic-code-families)

---

# Part I — Core Language

## 1. Types & Literals

### 1.1 Scalar Types

| ZC Type | C11 Equivalent | Notes |
| :--- | :--- | :--- |
| `i8`..`i64`, `u8`..`u64` | `int8_t`..`int64_t`, `uint8_t`..`uint64_t` | Fixed-width integers |
| `i1`..`i64`, `u1`..`u64` | Smallest native int + exact mask/sign-ext | Arbitrary bit-width (`u6` = `0..63` eliminates bounds checks on `T[64]`) |
| `usize`, `isize` | `size_t`, `ptrdiff_t` | Pointer-sized integers |
| `f32`, `f64` | `float`, `double` | Non-trapping IEEE-754 floats |
| `bool` | `bool` | Distinct type (`true`/`false` only; integers are not truthy) |
| `void` / `unit` | `void` | Empty return type |
| `cstr` | `const char *` | NUL-terminated C string pointer (for FFI) |

### 1.2 Portable SIMD Vector Types

| Width | Available Types |
| :--- | :--- |
| 128-bit | `u8x16`, `i32x4`, `u32x4`, `f32x4` |
| 256-bit | `u8x32`, `i32x8`, `u32x8`, `f32x8` |

Operated on directly with `+`, `-`, `*`, `&`, `|`, `^` and automatic scalar broadcast (`2.0f32 * x + 1.0f32`), or via `u8x16_*` / `f32x4_*` / `f32x8_*` intrinsics (compiles cleanly across x86-64 AVX2/SSE and ARM64 NEON, with portable scalar fallback via `--simd scalar`).
For general `N`-lane permutation and bank-conflict-free / cache / crypto / DSP index mixing (using plain UFCS `(...)` — no extra bracket syntax): `v.swizzle(3, 1, 2, 0)` (compile-time checked lane indices `0..N`) and `idx.swizzle_xor(B, M, S)` (bijective XOR permutation `idx ^ (((idx >> M) & ((1 << B) - 1)) << S)`).

### 1.3 Numeric, Byte & String Literals

```zc
1_000_000       // decimal (`_` separators optional)
0xFF_00         // hex
0b1010_0101     // binary
0o755           // octal (leading-zero `010` is a compile error: E1003)
42u32           // typed integer suffix (`u1`..`u64`, `i1`..`i64`)
3.14f32         // 32-bit float (`3.14` defaults to `f64`)
```

| Literal Form | ZC Type | Representation & Notes |
| :--- | :--- | :--- |
| `'G'`, `'\n'`, `'\x41'` | `u8` | Byte value (no platform `char` signedness). Empty `''`, `'ab'`, and raw non-ASCII (`> 0x7F`) are errors (`E1001`). |
| `"GPU"`, `"a\x00b"` | `const u8[]` | Read-only zero-copy `{ ptr, len }` view in `.rodata`. Binary-safe (no implicit NUL); supports `.len`, `[i]`, `[1..4]`, `tag: u8[3] := "GPU"`. |
| `r"C:\foo\n"` | `const u8[]` | Raw / multi-line string literal: backslashes are literal (zero escaping, zero runtime cost). |
| `c"hello"` | `cstr` | NUL-terminated `const char *` without `.len`, for `extern "C"` calls. |

---

## 2. Variables, Constants & Definite Assignment

```zc
x := 0                            // mutable local, inferred type (`i64`)
seq: u32 := 1                     // explicit type
x = 1                             // reassignment

const MAX_SLOTS := 64             // compile-time constant
const MAGIC: u32 := 0x5A43_4D34   // typed constant

(a, b) := pair                    // tuple destructuring
```

- Strict C-style `{ ... }` block scope. Newlines end statements (`;` is optional).
- **Definite assignment (`E2015`):** reading a declared local if any control-flow path skipped assignment is a compile error.
- **Unused local (`W2002`):** never reading a local warns; prefix with `_` (`_tmp`) to silence.
- **Explicit opt-out:** `buf: u8[4096] := uninit` emits bare `uint8_t buf[4096];` with no `memset`.

---

## 3. Operators, Numeric Safety & Precedence

### 3.1 Precedence Table (lowest → highest)

| Level | Operators | Notes |
| :--- | :--- | :--- |
| 1 | `\|>` | Pipe: `x \|> f` → `f(x)`, `x \|> f(a, b)` → `f(x, a, b)` |
| 2 | `? :` | Ternary (pure scalar → `cmov`/`csel`; calls/`/`/`%` → short-circuit `if`/`else`) |
| 3 | `..`, `..=` | Half-open `[a, b)` / inclusive `[a, b]` range |
| 4 | `??` | Option fallback (`opt ?? default`) |
| 5 | `or` (`\|\|`) | Short-circuit logical OR |
| 6 | `and` (`&&`) | Short-circuit logical AND |
| 7 | `\|` | Bitwise OR |
| 8 | `^` | Bitwise XOR |
| 9 | `&` | Bitwise AND |
| 10 | `==`, `!=`, `<`, `<=`, `>`, `>=` | **Chained** (`0 <= x < n` evaluates `x` once) and **exact signed/unsigned** (`-1 < 1u32` is `true`) |
| 11 | `<<`, `>>` | Bit shifts |
| 12 | `+`, `-`, `+%`, `-%`, `+\|`, `-\|` | Standard, wrapping (`%`), saturating (`\|`) |
| 13 | `*`, `/`, `%`, `*%` | Standard and wrapping multiply |
| 14 | `!` (`not`), `-`, `~`, `&` | Unary prefix (`&x` takes non-null ref) |
| 15 | `.`, `[]`, `()`, `?`, `with { ... }` | Postfix access, call, error propagation, structural update |

> **Important:** Mixing bitwise operators with comparisons without parentheses (e.g. `flags & MASK == ACTIVE`) is rejected (`E1005`). Write `(flags & MASK) == ACTIVE`.

**Traps:** signed `+ - *` overflow, and `/` or `%` by zero (signed or unsigned), abort the program. Unsigned `+ - *` wrap. This holds when the compiler rewrites a recursion or a loop into a closed form or an accumulator; write `+% -% *%` when you want the result modulo 2^64.

### 3.2 Common Expressions & Builtins

```zc
// Compound assignments (LHS evaluated once):
x += 1;  x -= 2;  x *= 3;  x /= 2;  x %= 7;  x &= mask;  x |= bit;  x ^= bit;  x <<= 1;  x >>= 1

// Casts & explicit narrowing conversions (free call or UFCS `x.sat_u8()`):
low  := u8(val & 0xFF)          // functional cast `T(x)`
sat  := sat_u8(val)             // saturating: clamps to [0, 255] (`sat_u8/i8/u16/i16/u32/i32`)
wrp  := wrap_u8(val)            // modular wraparound (`wrap_u8/u16/u32`)
chk  := try_u8(val)             // fallible `?u8`: `Some(v)` if in range, else `none` (`try_*`)
flag := u8(x > y)               // bool -> int (0 or 1)
sel  := select(cond, x, y)      // evaluates both args (branchless)
cl   := clamp(x, lo, hi)        // also min, max, abs

// Pipe operator `|>` (multi-line supported without outer parens):
out := 5
    |> add1                     // add1(5)
    |> mul_add(3, 2)            // mul_add(add1(5), 3, 2)
```

---

## 4. Composite Types

| Concept | ZC Syntax | C11 Representation |
| :--- | :--- | :--- |
| Fixed array | `u8[16]`, `const u8[16]` | `uint8_t a[16]` |
| Slice (non-owning view) | `u8[]`, `const u8[]` | `{ uint8_t *ptr; size_t len; }` (2 registers) |
| Dynamic bounded array (0 malloc) | `u8[..]`, `u8[..1024]` | Arena-backed array (`LIFO`/`Bipolar`/`Ring`/`Packed`) |
| Structs | `struct`, `soa struct`, `packed struct`, `extern struct` | Explicit layout (see 4.2) |
| Enum / Bitflags | `enum E: u8`, `flags F: u8` | Exact-width integer (`uint8_t`) |
| Option | `?T` (`Some(v)`, `none`, `??`) | `{ bool is_some; T val; }` |
| Result | `T ! E` (`Ok(v)`, `Err(e)`, `?`) | `{ bool is_ok; union { T ok; E err; }; }` |
| Opaque handle | `opaque UdpSocket` | Distinct hidden OS/C handle |
| Raw pointer | `*u8`, `const *u8`, `*void` | `uint8_t *` (dereferenced only in `raw { ... }`) |
| SPSC pipe | `pipe i64[256]` | Lock-free ring channel |

### 4.1 Arrays (`T[N]`), Slices (`T[]`) & Dynamic Arrays (`T[..]`)

```zc
// Fixed-size array initialization:
grid           := [0.0; 1024]                               // repeat value N times (infers f64[1024])
zeros: u8[64]  := [..0]                                     // fill entire typed array with 0
hdr:   u8[16]  := [0x5A, 0x43, ..0]                         // prefix + fill remaining slots with 0
lut:   u8[256] := [0..4 = 0xFF, 4..=7 = 0xAA, 10 = 1, ..0]  // ranges/indices + default fill

// Slices (non-owning window — bounds-checked, elided when statically proven):
rw: u8[]       := hdr[0..4]     // read-write view `[0, 4)`, `rw.len == 4`
ro: const u8[] := hdr[0..=3]    // inclusive read-only view (writes -> E2001)

// Dynamic bounded arrays (0 malloc — compiler auto-selects LIFO, Bipolar, Ring, or Packed arena):
nums: i64[..] := [1, 2, 3]
xs            := i64[..][1, 2, 3]
```

### 4.2 Structs & Structural Update (`with { ... }`)

```zc
struct PacketMeta { flag: u8, ts: u64, kind: u8 }          // auto-reordered to minimize padding
soa struct Particle { x: f64, y: f64, vx: f64, vy: f64 }   // columnar 128B-aligned arrays in `Particle[N]` (SIMD)
packed struct WireHdr { version: u4, flags: u4, seq: u32 } // 0 padding, bit-packed via safe memcpy
extern struct CTimeSpec { tv_sec: i64, tv_nsec: i64 }      // exact C declaration order & ABI

// Stack-only structural update `with { ... }` (supports field punning `y` for `y: y`):
p1 := Particle { x: 1.0, y: 2.0, vx: 0.0, vy: 0.0 }
y  := 9.0
p2 := p1 with { x: p1.x + 1.0, y }   // p1 is unchanged; zero malloc
```

### 4.3 Typed `enum` & `flags`

```zc
pub enum Status: u8 { Ok = 0, Busy = 1, Err = 255 }

pub flags Perms: u8 {
    Read                    // 1 << 0
    Write                   // 1 << 1
    Exec                    // 1 << 2
    None = 0                // explicit value (does not advance auto-bit)
    RW   = Read | Write
    All  = 0x07
}
// Supports: |, &, ^, ~, p.has(Perms.Read), p.any(Perms.RW), p.bits(), Perms.from_bits(x), u8(p)
```

### 4.4 Option (`?T`) & Result (`T ! E`)

```zc
fn find_zero(buf: const u8[]) -> ?i64 {
    for i in 0..buf.len {
        if buf[i] == 0 => return Some(i)
    }
    return none
}
idx := find_zero(data) ?? 0          // fallback if `none`

fn parse_port(val: i64) -> u16 ! i32 {
    if val < 1 or val > 65535 => return Err(-22)
    return Ok(u16(val))
}

fn connect(raw_port: i64) -> u16 ! i32 {
    port := parse_port(raw_port)?    // early-returns `Err(e)`, else unwraps `Ok`
    return Ok(port)
}

// `?T` and `T ! E` do NOT expose `.is_some` / `.is_ok` fields in ZC source.
// Unpack them with `switch`, `?`, or `??`:
ok := switch connect(8080) {
    Ok(p)  => p == 8080u16
    Err(_) => false
}
```

### 4.5 Opaque Handles, Raw Pointers & Pipes

- `pub opaque UdpSocket` — distinct external handle type with no visible fields.
- `*T`, `const *T`, `*void` — C FFI pointers; dereferencing (`raw_read`/`raw_write`/`ptr_add`) requires `raw { ... }`.
- `ch: pipe i64[256]` — zero-malloc lock-free SPSC channel between parallel tasks.

---

## 5. Functions, References (`&T`), UFCS, `contract` & Modules

- Parameters pass by value. In-place mutation uses a **non-null single-level reference `&T`** (C: `T * restrict`; no `&&T`).
- `&T` **auto-dereferences via `.`** (`acc.v += 1`). Prefix `*r` is **not** valid on `&T` (use `raw_read`/`raw_write` only on raw `*T` pointers inside `raw { ... }`).
- **Law of Exclusivity (`E2012`):** aliasing the same mutable variable across two `&T` arguments (`swap(&a, &a)`) is a compile error. Passing `const` or a temporary to `&T` is `E2001`.
- **UFCS:** any free function `fn f(x: T, ...)` or `fn f(x: &T, ...)` can be called as `f(&x, ...)`, `f(x, ...)`, or `x.f(...)`.

```zc
struct Ring {
    slots: u32[64]
    head: u32
}

fn push_slot(r: &Ring, seq: u32) {
    r.slots[r.head] = seq
    r.head = (r.head + 1) & 63
}

// All three calls are identical:
ring := Ring { slots: [0u32; 64], head: 0u32 }
push_slot(&ring, 42u32)
push_slot(ring, 42u32)
ring.push_slot(42u32)
```

- **Generics (monomorphized, zero vtables):**
  `pub fn fill_bytes[const N: usize](dst: &u8[N], val: u8) { ... }` (`[...]` avoids `<`/`>` ambiguity).
- **Static `contract`s (zero-vtable interfaces):**
  ```zc
  contract ByteSink[T] {
      fn write_bytes(s: &T, data: const u8[]) -> u32 ! i32
  }
  ```
- **Modules & Visibility:**
  `import "std/vmem"` imports a module. Declarations are file-private by default; prefix with `pub` to export. Accessing a private symbol from another file is `E2009`. Dot `.` is used for all member/namespace access (`Status.Ok`, `r.head`, `ring.push_slot(42)`).

---

## 6. Control Flow

### 6.1 `if` / `else`, `=>`, Condition Bindings, Branch Hints & `guard`

```zc
// Multi-line bodies require `{ ... }`; single-line statement uses `=>`:
if x > best {
    best = x
} else {
    count += 1
}
if x > best => best = x

// Bare `if x = 0` is a compile error. Explicit parenthesized forms:
if (n := read_len(buf)) > 0 { process(buf[0..n]) }      // scoped declaration
while (c := next_byte()) != 0 { handle(c) }
if (n = read_len(buf); n > 0) { process(buf[0..n]) }    // reassign then test

// Branch prediction hints (`__builtin_expect`):
cold if len < 6 => return Err(-22)
hot if ready { send_fast() }

// Early-exit guard (`else` must diverge via `return`/`stop`/`next`/`=> :label`, else E2016):
guard x > 0 else {
    return Err(-22)
}
// Here the typechecker knows `x > 0`.
```

### 6.2 Exhaustive `switch` (No Implicit Fallthrough)

Patterns support wildcards (`_`), literals, ranges (`'a'..='z'`), constructors (`Some(v)`, `none`, `Ok(v)`, `Err(e)`), and tuples. Non-exhaustive `switch` is `E2003`; unreachable arm is `W2001`.

```zc
switch kind {
    0 => {
        log_data()
        handle_data()
    }
    1 => handle_ack()
    'a'..='z' => handle_ascii()
    _ => {}                          // explicitly ignore remaining cases
}

label := switch status {
    Status.Ok   => "ok"
    Status.Busy => "busy"
    Status.Err  => "err"
}
```

### 6.3 Loops (`for`, `while`), `stop` / `next` & Labeled Block Return

```zc
for i in 0..n { ... }          // half-open [0, n)
for i in 0..=255 { ... }       // inclusive [0, 255] (overflow-safe at type max)

outer: for i in 0..rows {
    for j in 0..cols {
        if grid[i * cols + j] == 0 => stop outer   // exit loop (replaces `break`)
        if skip[j] => next                         // next iteration (replaces `continue`)
    }
}

// Return a value from a labeled block (`:search` disambiguates label from variable `search`):
found := search: {
    for i in 0..n {
        if arr[i] == target {
            => :search i
        }
    }
    => -1                      // implicit tail expression `{ a := 1; a + 2 }` also works
}
```

### 6.4 Deterministic Scope Cleanups (`defer` & `errdefer`)

```zc
fn process(fail: bool, log: &Counter) -> i64 ! i32 {
    defer { log.v += 1 }       // runs LIFO on every exit (block end, stop/next, return, `?`)
    errdefer { log.v += 100 }  // runs only when returning `Err(...)` / `none` or via `?`
    if fail => return Err(-1i32)
    return Ok(42)
}
```

- `return` inside a `defer` / `errdefer` body is rejected at compile time (`E2001`).

---

## 7. Compile-Time Execution & C Interop

```zc
comptime if target.os == "windows" { ... }   // type-checked conditional compilation
cimport "zcrudp_fec_ge.h"                    // direct C header import (0 ns FFI, -flto inline)

extern "C" {
    fn puts(s: cstr) -> i32
}

fn peek(p: const *u8) -> u8 {
    return raw { raw_read(p) }               // raw pointer deref confined to `raw { ... }`
}
```

---

### 7.1 `assert` & Seeded Tests

```zc
import "std/rand"

fn page_count(rows: u64) -> u64 { (rows + 24u64) / 25u64 }

fn test_pages_fit(seed: u64) {
    rng := rand_seeded(seed)
    rows := rand_below(&rng, 1000u64)
    assert(page_count(rows) * 25u64 >= rows, "every row has a page")
}
```

- `assert(cond)` / `assert(cond, "message")` is always checked. On failure it prints `file:line:col` and aborts; when `cond` compares two scalars of the same type, both values are printed too. Each side is evaluated once. Defining your own `fn assert` replaces the builtin.
- `zc test` runs `fn test_*(seed: u64)` once per seed (default `0..8`) and reports the first failing one with the command that replays it. `--seed N` runs one seed, `--seeds [START:]COUNT` runs a range. `std/rand` turns a seed into a reproducible sequence (`rand_next`, `rand_below`).
- `zc test --failed` runs only the tests that failed in an earlier run (recorded in `.zc-cache/`), or all of them when none did. `--shard I/N` runs part `I` of `N`, to split a suite across machines.
- Both ideas come from [Blood](https://github.com/anomalyco/blood) (MIT); the implementation here is written from scratch for ZC.

---

# Part II — Safety, Parallelism & Data-Oriented Model

## 8. Static Contracts & `ghost` Code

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

- Exact rational Farkas/SOS solver (zero SMT/Z3, zero floats):
  - **`PROVED_FARKAS`:** check elided (`0 ns`) + machine-checkable certificate (`--emit-proof-cert`).
  - **`VIOLATED` (`E5201`–`E5204`):** compile error with exact integer counterexample.
  - **`RUNTIME_CHECKED` (`W5205`, or `E5205` with `--strict`):** degrades to checked runtime assertion.
- `requires`, `ensures`, `invariant`, `decreases`, `result` are contextual (not reserved keywords).
- The solver knows integer constants, the range of a `for` variable whose bounds do not change in the body, what a callee's `ensures` says about its result, and unsigned `%`, `&`, `>>`, `/` by a constant and `min`. Constant bounds from `ensures` also remove array bounds checks at the caller.
- **`ghost` statements (0 B runtime cost):** `ghost x := ...` and `ghost { ... }` are type-checked normally but completely erased from emitted C11 code.

### 8.1 Refinement Types (`type X = Base where ...`)

```zc
const CAP: u32 := 64u32
type Slot = u32 where self < CAP
type Percent = u64 where self <= 100u64

struct Table { a: u32[64] }

fn read(t: &Table, s: Slot) -> u32 { t.a[s] }     // no bounds check
fn half(p: Percent) -> Percent { p / 2u64 }

fn lookup(t: &Table, hash: u32) -> u32 {
    s: Slot := hash % CAP                          // proved: no check
    read(t, s) + read(t, Slot(hash >> 26u32))      // `Slot(x)` converts explicitly
}
```

A refinement type is a number that always satisfies a condition on `self`. It is shorthand for contracts, so it costs nothing at run time when the condition is proved:

- a parameter `p: Slot` adds `requires`, a return type `Slot` adds `ensures`;
- `Slot(x)` is an identity function with that `requires`;
- a local `s: Slot` is checked when initialised and on every assignment (`s += 1u32` too).

An unproved conversion is a run-time check (`W5205`), and one that is provably wrong is a compile error (`E5201`). `--contracts` applies to it like to any other contract.

- The condition may use only `self`, literals, constants and operators.
- Allowed for parameters, return types and local variables. Struct fields, arrays, `?T`, generics and `extern` functions are rejected: nothing would check the condition there.
- A refined variable cannot be passed by reference (`&x`, `&T` parameter), because the callee could write any value to it. Copy it into a base-type variable first.
- `pub type` exports it. `type` is not a reserved word.

The idea comes from [Blood](https://github.com/anomalyco/blood); the implementation is ZC's own.

---

## 9. Linear Typestate, `#[wire]` & `#[deterministic]`

```zc
// Must be consumed exactly once (double-use = E3001, silent drop = E3002, 0 B runtime cost):
pub linear struct ConnInit   { id: i32 }
pub linear struct ConnAuthed { id: i32, epoch: i32 }
fn handshake(c: ConnInit) -> ConnAuthed {
    id := c.id
    drop(c)
    ConnAuthed { id: id, epoch: 1 }
}

// Auto-generates safe memcpy `validate_wire` / `encode_wire` / `wire_size` (zero UB casts):
#[wire(magic = 0x5A433031, version = 1, endian = "le")]
packed struct PacketHdr { magic: u32, version: u16, flags: u16 }
```

- `#[deterministic]` rejects (`E5301`) `raw { ... }`, OS clock/network/FS/env/stdin calls and C functions ZC does not know, in the function and everything it calls, for deterministic simulation testing (`std/sim`).

### Capabilities (`#[caps(...)]`)

A function can declare the host services it uses. The compiler checks it and everything it calls, and reports `E5302` on the line that reaches outside the list. Functions without the attribute are not limited.

```zc
#[caps()]                 // computes only: no file, network, clock, output or C call
fn parse_header(buf: const u8[]) -> u32 { ... }

#[caps(fs, stdout)]
fn convert(path: const u8[]) -> i32 { ... }
```

Capabilities: `fs`, `net`, `time`, `env` (arguments, CPU topology, pinning), `stdin`, `stdout` (stderr too) and `ffi` (`raw { ... }` and any other C function; libm and `mem*` are free). A limited function cannot take a function value as a parameter, even inside a struct, unless it declares `ffi`.

A project can limit code it did not write, without editing it, under `[caps]` in `zc.toml`:

```toml
[caps]
"." = ["fs", "stdout"]        # the whole project
"vendor/json" = []            # this library computes, nothing else
"vendor/http" = ["net"]
```

Keys are files or directories, and the most specific one wins. Every function defined there is held to the list, with what it calls. A library may still call the functions the program passes to it. `csource`, `cimport` and `link` need `ffi`. `zc build`, `zc test` and `zc run` check it in a project; compiling a single file does not read `zc.toml`.

---

## 10. Parallelism (`par for` / `par reduce`) & Loop Fusion

```zc
par for i in 0..n { ... }                             // multi-CPU pool (disjoint writes proven: E5101)
par(cpu, threads = 4) for i in 0..n { ... }           // capped CPU threads
par(numa) for i in 0..n { ... }                       // NUMA affinity
par(steal) for i in 0..n { ... }                      // Chase-Lev work-stealing
par(gpu) for i in 0..n { ... }                        // GPU (`--emit-gpu=wgsl|msl|opencl|all`, E5105/E5106)
par(gpus, tile = 256, halo = 1) for i in 1..n - 1 {   // multi-GPU stencil
    out[i] = 0.25f32 * a[i - 1] + 0.5f32 * a[i] + 0.25f32 * a[i + 1]
}
s := par(all) reduce(+) i in 0..n { a[i] * b[i] }     // deterministic associative reduction (E5102)
```

**`--vulkan` (experimental).** With this flag a `par(gpu)` loop runs on the CPU threads, on a Vulkan device, or on both at once, and the result is the same as a CPU run. Once a loop has spent 50 ms on the CPU (`ZC_VK_AFTER=ms`), a thread of its own opens the device, builds the shader and gets the buffers; until it is done every call runs on the CPU threads and none waits for it (if it finishes while a quarter or more of a loop is left, that rest goes to the choice below). `ZC_VK_WAIT=1` makes the first call wait instead. By default `csrc/zc_split.h` chooses by timing whole calls of the loop: calls on the CPU until trying Vulkan is affordable, that is until what the tries may lose (two CPU calls at first, twice as much after a series that found nothing) stays under 3 % of the CPU time the loop has done, so a loop called some tens of times never touches Vulkan. A loop with 1000 or more inner-loop turns for each byte it moves starts its first series as soon as a quarter of a call is affordable, about call 10; this moves the date of the tries and stays under the same 3 %, and such a loop also tries both together when Vulkan alone was timed up to four times slower than the CPU (one and a half for other loops): a device just woken is timed slow; then four on which Vulkan redoes a quarter of the rows while the CPU computes them all, another quarter each time, its results compared bit for bit and dropped (a device that differs once is not used again, and a call waits for it twice its CPU time at most; if the last of the four is still running well after the CPU has done every row, Vulkan alone is not tried); then Vulkan alone and both together, each for a few calls in a row until they stop getting faster. The fastest is kept, one or two slow calls do not change it, and the others are tried again now and then. A Vulkan device in use is checked again now and then, on another quarter of the rows, in a call where the CPU computes them all; these checks stay under 1 % of the time. **What the check guarantees:** no Vulkan result is used before every row has once been computed on Vulkan and matched the CPU bit for bit, for the inputs and the length of the checking calls. Later inputs are compared only by the later checks: a device that goes wrong on some inputs can return wrong results until one of them finds it, or for good, and a longer call has rows never checked. `ZC_VK_LONG=ms` (off by default) lets one of the first three calls that takes that long on the CPU use Vulkan at once, after checking only a sixteenth of its rows: a device wrong only on the other rows then gives wrong results without a message. `ZC_VK_SHARE=both` and `0..100` check nothing. A run on Vulkan that takes longer than expected is also computed by the CPU: whichever ends first is used. A loop is accepted only when it cannot trap: slices of `u32`/`i32`; indices `i` or `i ± constant`, or, for a slice that is only read, any `u32` sum and product of literals, captured values and loop variables (`x[j]`, `a[i * n + j]`); a written slice only at `i`; `u32` arithmetic or `+% -% *%`, bit operations, shifts by a constant, comparisons, `if`, new values for the body's own locals, and inner loops `for j in a..b` where `a` and `b` are literals or captured `u32` values. The highest index each read can reach is checked before anything runs. Other loops stay on the CPU and the compiler says why. Long work is cut into several sends (`ZC_VK_BUDGET=turns`, default 2^28 inner turns each) so that the driver does not reset the device. `libvulkan` is loaded at run time; without it, or when an index would be out of bounds or a written slice overlaps another, every row runs on the CPU. `ZC_VK_SHARE=both` makes the CPU take rows from the front and Vulkan from the back until they meet, `ZC_VK_SHARE=0..100` fixes the part given to Vulkan (default `auto`; 100 waits for the device from the first call, to time it alone), `ZC_VK_MIN=rows` sets the smallest run worth sending (default 65536), `ZC_VK_TRACE=1` prints what ran where (`late`: at the end of the program), `ZC_VK_DEVICE=N` picks a device, `ZC_VK_THREADS=N` sets the CPU threads (default: all cores), Runs on the CPU alone go to the same threads as `par for` from 128 rows up, so a loop that does not use Vulkan costs what it costs without `--vulkan`. The CPU beside Vulkan, and shorter loops, use threads of their own: `ZC_VK_TEAM=new|kept` starts them at each loop or keeps them (default: each loop times both, goes by the median of the last runs and keeps trying the other one now and then), and setting it, or `ZC_VK_THREADS`, sends every run to them, `ZC_VK_CHUNK=rows` the piece size for bringing results back while the device still computes (default 262144, 0 off). Test: `python3 tests/test_vulkan_par.py`. What has been measured on real hardware, what has not, and how to keep a trace: [`vulkan_mesures.md`](vulkan_mesures.md) (in French).

- A `par for` or `par(gpu) for` body that cannot trap (the subset listed under `--vulkan` below) runs many rows at a time with vector types, so the core is not left waiting on one row: 128 when the body holds at most two values at once (64 on ARM), 64 when it holds at most four, else 32, and the rows left over 32 at a time. On x86-64 built without `--march`, the grouped loop is compiled for AVX2 and used where the machine has it. A body is grouped when all of this holds, and otherwise runs row by row as before:
  - the captured arrays are slices of `u32` or `i32`; a slice that is written is only used at `i`, and does not overlap another at run time; a slice that is only read may also be indexed by a `u32` sum and product of literals, captured values and loop variables;
  - captured values are `u32` or `i32`;
  - statements are `name := value`, `name = value` for the body's own locals, `slice[i] = value` (or `op=`), `if`/`else`, and `for j in a..b` with literal or captured `u32` bounds: no call, no cast;
  - operators cannot trap: `u32` arithmetic or `+% -% *%` (not signed `+ - *`), no `/` or `%`, bit operations, shifts by a constant, comparisons, ternary;
  - the loop index may be 64-bit (`0..out.len`) when it is only used to index; using it as a value needs a `u32`/`i32` range.

  `--cflag=-DZC_NO_LANES` turns the grouping off. Test: `python3 tests/test_lanes.py`.
- Adjacent `for`/`par for` loops over identical `[lo, hi)` ranges are fused automatically when legal, contracting dead temporaries into registers (`#[no_fuse]`, `--no-fusion`, `--dump-fusion`).

### `par reduce` Semantics Matrix

| Mode / Type | Algebraic Requirement | Evaluation Order | Signed Overflow / Determinism |
| :--- | :--- | :--- | :--- |
| Integer ordered (`+`, `*`, `min`, `max`, `&`, `\|`, `^`) | Associative + identity element | Deterministic left-to-right chunk tree | Trapping `+ - *` (strict C11); wrapping `+% -% *%` preserves exact two's-complement monoid |
| Integer unordered (commutative monoid) | Associative + commutative + identity | Arbitrary worker completion order | Bit-exact only if no intermediate overflow traps or operator is explicitly wrapping/bitwise |
| Floating-point (`f32` / `f64`) | Non-associative IEEE 754 | Fixed canonical pairwise tree (or sequential) | Reproducible across runs with the same tile/tree shape; never assumed associative under `E5102` |

---

## 11. Relational Tables, Incremental Views & Phases

ZC replaces heap-allocated OOP object graphs with four flat, contextual primitives:

| Primitive | Role |
| :--- | :--- |
| `table` | Fixed-capacity SoA storage with zero-`malloc` `.snapshot()`, `.restore(s)`, `.diff(s)`, `.apply_patch(p)`, `.fork()`. |
| `state` | Disjoint partition inside a `table` (zero-branch iteration, O(1) `move_state`, per-column `invariant`). |
| `incremental view` | O(\|Δ\|) DBSP-maintained query (`from`, `where`, `group_by`, `join`, `fixpoint reach ... via`). |
| `phase` | Unit of parallel work with explicit `reads(...)` / `writes(...)` / `transitions(...)` effects (`E5401`–`E5404`). |

```zc
// 1. State-partitioned SoA table:
pub table Entities [cap 1024] {
    state Alive { pos_x: f32 @spatial(morton), pos_y: f32, vel_x: f32, vel_y: f32, team: i64, hp: i32 invariant(hp > 0) }
    state Dead  { pos_x: f32, pos_y: f32, timer: f32 }
}

// 2. Incremental views (`.sync()`, `.get(k)`, `.count()`, inspect with `--dump-dbsp`):
pub incremental view TeamScore := from Entities.Alive where hp > 0 group_by team sum(hp)
pub incremental view Hits      := join a in Units.Alive, b in Towers.Alive on a.cell == b.cell where a.hp > 0
pub incremental view Powered   := fixpoint reach from Sources via Cables

// 3. Effect-declared parallel phase (auto-scheduled into conflict-free waves; inspect with `--dump-phases`):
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

---

## 12. Toolchain CLI

| Command | Purpose |
| :--- | :--- |
| `zc doctor [--json]` | Inspect C11 backends, OS capabilities, stdlib, and runtime shim |
| `zc init` / `build` / `run` / `test` / `clean` | Project scaffold, SHA-256 incremental C11 build, run, tests, cleanup |
| `zc fmt file.zc` (`--check`, `--stdout`) | Canonical comment-preserving formatter |
| `zc verify file.zc` (`--strict`, `--emit-proof-cert`) | Static contract & Farkas/SOS verification |
| `zc audit file.zc` (`--ram-budget <bytes>`, `--emit-cert`) | Combined safety + static RAM budget audit |
| `zc mem-plan <spec.json\|file.zc>` (`--ram-budget`) | Phase memory overlay planner (`E5601`–`E5604`) |
| `zc pack <input.json> --emit-c <out.h>` | Compress static tables into compact C11 headers |
| `zc explain <CODE>` / `zc explain --list` | Built-in error & warning reference |
| `zc inspect-fn file.zc <fn> [--json]` | Exact C11 symbol/prototype (`env`-elided?), callers, callees, AARA & contracts |
| `zc query file.zc <spec> [--json]` | Semantic queries: `symbols`, `callers:<fn>`, `callees:<fn>`, `layout:<Struct>`, `effects`, `axioms`/`trust`, `debt`, `similar:<term>` |
| `zc lean file.zc [--level=lite\|full\|ultra] [--json]` | Ponytail-style anti-bloat audit (also available as `zc --check-only --lean[=lite\|full\|ultra] file.zc`) |
| `zc arxiv file.zc [--json]` | Deterministic zero-float Super-Analysis facts & constrained-grammar schema export |
| `zc fix file.zc` (`--dry-run`) | Apply verified quick fixes |
| `zc holes file.zc` / `zc synth file.zc [--apply]` | Inspect and synthesize typed program holes |
| `zc bridge <input> [--mode ...] [--auto-plan]` | Verified C / Rust / ZC / Java / C# / Go / Python ABI bridge ([bridge.md](bridge.md)) |
| `zc lift legacy.c -o out.zc --verify` | Deterministic zero-LLM C11-to-ZC lifter |
| `zc selfhost [verify\|build\|version]` | Experimental Stage-1 native subset compiler ([../compiler_zc/README.md](../compiler_zc/README.md)) |
| `zc lsp` / `--diag=human\|ai\|json\|sarif` | Language Server Protocol & structured diagnostics |

Common compiler flags: `--emit-c <path>`, `--emit-lib`, `--emit-header <path>`, `--emit-gpu=wgsl|msl|opencl|all`, `--stats`, `--dump-fusion`, `--dump-dbsp`, `--dump-phases`, `--ram-budget <bytes>`, `--tiny`, `--cc auto|gcc|clang|zig|ccomp`, `--backend c11|compcert`, `--target <triple>`, `-g`, `--strict-syntax`.

---

## Appendix A — Diagnostic Code Families

Run `zc explain <CODE>` (or `zc explain --list`) for full details and quick fixes.

| Range | Family | Key Examples |
| :--- | :--- | :--- |
| `E0001`–`E0003` | CLI / IO / Manifest | Invalid flag, missing file, invalid `zc.toml` |
| `E1001`–`E1009` | Lexer & Syntax | `E1003` leading-zero octal, `E1005` bitwise+cmp parens, `E1009` import cycle |
| `E2001`–`E2091` | Types, Exclusivity & Control | `E2003` non-exhaustive `switch`, `E2009` private symbol, `E2011` contract bound, `E2012` aliased `&T`, `E2015` uninitialized read, `E2016` non-diverging `guard` |
| `E3001`–`E3012` | QTT, Linearity & Regions | `E3001` double-use, `E3002` silent drop, `E3007` escaping slice, `E3008` illegal capture in `par` |
| `E4001`–`E4002` | Storage & Strict Syntax | `E4002` deprecated legacy syntax under `--strict-syntax` |
| `E5001`–`E5106` | AARA, Farkas & GPU | `E5001` stack bound, `E5101` `par for` data race, `E5102` reduction determinism, `E5105`/`E5106` GPU admissibility |
| `E5201`–`E5205` | Static Contracts | `E5201`–`E5204` violated `requires`/`ensures`/`invariant`/`decreases`, `E5205` unproved under `--strict` |
| `E5301` | Determinism | Non-deterministic effect inside `#[deterministic]` |
| `E5401`–`E5404` | Relational Tables & Phases | `E5401`/`E5402` undeclared read/write, `E5403` state invariant, `E5404` bad transition/view |
| `E5501`–`E5503` | FFI Bridge | `E5501` non-C-ABI type, `E5502` missing `restrict`, `E5503` unbounded raw pointer |
| `E5601`–`E5604` | Ultra-Memory Engine | `E5601` `#[ram_budget]` exceeded, `E5602`–`E5604` `@virtual` / catalytic constraints |
| `E6001`–`E6003` | C11 Backend | Unsupported codegen, missing C compiler, link failure |
| `W2001`–`W5205` | Warnings | `W2001` unreachable arm, `W2002` unused local, `W2003` boolean blindness, `W4001` PackedCompact fallback, `W4002` legacy hint, `W5205` runtime-checked contract |
