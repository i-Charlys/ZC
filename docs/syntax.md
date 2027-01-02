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

Bytes are searched a vector at a time with `u8x32_eq(a, b)` (a lane is `0xFF` where equal) and `u8x32_movemask(v)` (one bit per lane), likewise for `u8x16`; `u64_trailing_zeros(x)` (64 for 0) gives the first set bit and `u64_mul_hi(a, b)` the high half of the 128-bit product. `std/bytes` packages them: `bytes_find` (one byte), `bytes_search` (a byte string), `bytes_mismatch`, and `bytes_map(path)`, a whole file as a slice that `par for` can read.

Inside `raw { ... }`, `xs: T[] := raw { raw_slice(p, n) }` views `n` elements at `p` (`*u8` or `*T`) as a slice; the caller vouches for their lifetime and alignment.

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

### Global variables

```zc
static lookup: u8[4] := [1u8, 2u8, 3u8, 4u8]   // private, read-only
static mut calls: u64                           // private, zero-initialised
pub extern "C" static mut counter: i32 := 5     // C symbol `counter`
extern "C" static mut jiffies: u64              // defined elsewhere
```

A `static` needs an explicit type and a constant initializer. Reading or writing a
`mut` or foreign global is only allowed inside `raw { ... }` (`E2008`).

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

**Traps:** signed `+ - *` overflow, and `/` or `%` by zero (signed or unsigned), abort the program. Unsigned `+ - *` wrap. This holds when the compiler rewrites a recursion or a loop into a closed form or an accumulator; write `+% -% *%` when you want the result modulo 2^64. A shift by the width of the type or more (or by a negative count) and `abs` of the smallest signed value abort too. `par reduce(+%)` and `par reduce(*%)` wrap; a signed `par reduce(+)` narrower than 64 bits is checked once, on the total.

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
    fn printf(fmt: cstr, ...) -> i32        // C variadic: call it inside `raw`; the format is not checked
}

fn peek(p: const *u8) -> u8 {
    return raw { raw_read(p) }               // raw pointer deref confined to `raw { ... }`
}

fn poll(reg: *u32) {
    raw {
        volatile_write(reg, 1u32)            // one store, never removed or merged
        _ := volatile_read(reg)              // one load, never cached
    }
}
```

---

Inside `raw { ... }`, `raw_slice(ptr, len)` makes a slice over memory the program vouches for (a `*T` gives `T[]`, a `const *T` gives `const T[]`), and `raw_cstr(ptr)` reads a `*u8` to NUL-terminated bytes as a `cstr`.

`std/span` (Linux) holds lists on reserved virtual memory: `span_new(room)`, `span_file(path, extra)`, and `span_computed(len, rule, src)`, where a named `#[caps()] fn rule(out: u8[], at: u64, src: const u8[])` fills a block the first time it is read. Appending never moves a list.

`std/flow` (Linux) reads a file, or the files of a folder in name order, with several requests in flight: `flow_open(path)`, `flow_read(f, buf)` (the next whole lines, 0 at the end), `flow_close(f)`. The bytes come in the order one `read()` pass gives them, so any loop is allowed; 32 requests for a folder, doubled up to 128 while that brings more bytes, and fewer for one file; halved if the bytes then come much slower. A file or a folder mostly not in memory is read around it (`O_DIRECT`), a folder's small files one to a reader; a loop that only adds up then takes them by inode number. A read that fails, or a file changed or shortened while being read, is an error. A `flow_read` loop that only adds up is moved into the reading threads by the compiler, without a change to the program (`zclang/flow_loops.py`): `for … in 0..1000000 { n := flow_read(f, buf)?; if n == 0i64 => stop; total += g(buf[0..n]) }`. The body may loop and call functions; it must only add (`x += e` or `x = x +% e`) into `u64` locals of the function, read nothing else from outside the loop, use `buf` only as `buf[i]` or `buf[a..b]` and nowhere after, not leave the loop, reach no `table`, and be what a `#[caps()] fn` may do. Each reader then runs it on the lines it has just read, so the text is cut between lines at other places, which `flow_read` never promised. Otherwise the loop runs as written and warning `W5002` says which of these it broke. `flow_open_any(path)` is for a result that does not depend on which file comes first: it hands out a folder's files, whole, by inode number, which is often close to the order the disk holds them.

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
- A `while` must be shown to end. In order of preference:
  - no clause, when the counter's updates or a measure read off the condition (`hi - lo`, `x`) settle it statically (a counter that doubles counts too, once it is proved positive). An unsigned counter that is not obviously safe is checked at run time: it must keep moving in one direction (`loop counter progress failed`);
  - no clause either for Euclid's shape: a statement of the loop body sets `b` to a remainder by `b` (`t := a % b ... b = t`), nothing else writes `b`, and no `next` can skip it;
  - a condition that assigns a variable (`while (v := ch.try_recv())`) is accepted to drain a stream, with warning `W5001`; `#[may_not_end]` above the loop says this is intended;
  - `decreases(e)`: proved, or else checked at each iteration (`loop decreases failed`);
  - `decreases(_)`: no measure. Allowed when the loop changes only integer and `bool` variables, makes no call and has no inner `while`; it traps (`loop repeats a state`) exactly when it would never end, with no bound on how long that takes to notice. Memory the loop reads must not be written by another thread.
- A function may call itself on an index it reads from a slice (a tree or a list stored by index) with no depth parameter, when it changes nothing but its own integers and booleans, passes every other argument unchanged, reads `S[p]` before each self-call and has no `#[memo]`. It then ends only if it never comes back to an index it is visiting, so it is at most `S.len` calls deep or stops there (`recursion comes back to an index it is visiting`). A function that also writes into a slice it was given, or into a `&` out argument, is accepted the same way when every self-call passes an index read from a slice, passes its other arguments unchanged or read from a slice, and stores back what a self-call returned (`S[t].left = insert(S, S[t].left, n)`). A `while` whose condition names a variable that every turn reloads from one slice (`t = S[t].next`) is accepted too, and stops after `S.len` turns (`a loop followed more stored indices than the slice holds`). A very deep recursion stops with `recursion too deep for the stack` (hosted Linux), and it is refused under a stack or RAM budget.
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

`#[sandbox]` on `main`, next to its `#[caps]`, makes the kernel enforce the same list (Linux seccomp, x86-64 and AArch64): without `net` no socket can be opened, without `fs` no file, without `ffi` no `execve`, including from `raw {}` and C code the compiler cannot check. It is a deny list, descriptors already open stay usable, and it limits the whole process, so code that needs different rights goes in different processes.

A project can limit code it did not write, without editing it, under `[caps]` in `zc.toml`:

```toml
[caps]
"." = ["fs", "stdout"]        # the whole project
"vendor/json" = []            # this library computes, nothing else
"vendor/http" = ["net"]
```

Keys are files or directories, and the most specific one wins. Every function defined there is held to the list, with what it calls. A library may still call the functions the program passes to it. `csource`, `cimport` and `link` need `ffi`. `zc build`, `zc test` and `zc run` check it in a project; compiling a single file does not read `zc.toml`.

### Going ahead of the exact answer: `ahead`

`std/guess` has two types: `Probable` rests on part of the data and `Exact` on all of it. One is never passed for the other (`E2001`); turning one into the other takes a written gesture, such as `Exact { yes: p.guess }`.

`ahead(p, decide, then)` runs `then(p.guess)` on a second thread while `decide()` finds the `Exact` answer. Its value is the one `then(decide().yes)` gives: the speculative result is kept when the guess held, otherwise `then` runs again with the exact answer. A trap in the speculative run ends that run only; the program traps if the run with the exact answer does.

```zc
import "std/guess"

fn answer(data: const u8[], sure: Probable) -> u64 {
    ahead(sure, || Exact { yes: count(data) >= 1000u64 }, |yes| summarize(data, yes))
}
```

`then` may change nothing outside itself (`E5303`): it takes no writable view from the enclosing function, uses no table, no `raw`, no C function but libm, no function value and no parallel construct, and returns a value of its own (no view). `decide` takes no writable view either, since it runs at the same time; it may read files. Both are closures. What the program prints, writes or sends, it does after `ahead` returns.

The wait drops only when `then` has something to do while `decide` waits, on a disk or on another core. A wrong guess costs nothing more as long as the discarded run is shorter than the decision plus the run that replaces it. Figures: `benchmarks/avance/LISEZMOI.md`.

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

**`--vulkan` (experimental).** With this flag a `par(gpu)` loop runs on the CPU threads, on a Vulkan device, or on both at once, and the result is the same as a CPU run. Nothing is guessed: the first run of a kernel at a given size times a small part on each side, later runs take the fastest way seen, and now and then time another one again. A loop is accepted only when it cannot trap: slices of `u32`/`i32`, indices `i` or `i ± constant` (a written slice only at `i`), `u32` arithmetic or `+% -% *%`, bit operations, shifts by a constant, comparisons and `if`. Other loops stay on the CPU and the compiler says why. `libvulkan` is loaded at run time; without it, or when an index would be out of bounds or a written slice overlaps another, every row runs on the CPU. `ZC_VK_SHARE=both` makes the CPU take rows from the front and Vulkan from the back until they meet, `ZC_VK_SHARE=0..100` fixes the part given to Vulkan (default `auto`), `ZC_VK_MIN=rows` sets the smallest run worth sending (default 65536), `ZC_VK_TRACE=1` prints what ran where, `ZC_VK_DEVICE=N` picks a device, `ZC_VK_THREADS=N` sets the CPU threads (default: all cores), `ZC_VK_CHUNK=rows` the piece size for bringing results back while the device still computes (default 262144, 0 off). Test: `python3 tests/test_vulkan_par.py`.

- A write index may add a value that stays the same for the whole loop (`t[half + i]`); every access to that array must add the same one. A cast that can truncate (`t[i as u8]` over a wide range) is not a distinct index.
- Adjacent `for`/`par for` loops over identical `[lo, hi)` ranges are fused automatically when legal, contracting dead temporaries into registers (`#[no_fuse]`, `--no-fusion`, `--dump-fusion`).
- A `par for` (or `par reduce`) under 128 iterations stays on one thread unless an iteration can run a loop; then it splits from 2 iterations.

### `par reduce` Semantics Matrix

| Mode / Type | Algebraic Requirement | Evaluation Order | Signed Overflow / Determinism |
| :--- | :--- | :--- | :--- |
| Integer ordered (`+`, `*`, `min`, `max`, `&`, `\|`, `^`) | Associative + identity element | Deterministic left-to-right chunk tree | Trapping `+ - *` (strict C11); wrapping `+% -% *%` preserves exact two's-complement monoid |
| Integer unordered (commutative monoid) | Associative + commutative + identity | Arbitrary worker completion order | Bit-exact only if no intermediate overflow traps or operator is explicitly wrapping/bitwise |
| Floating-point (`f32` / `f64`) | Non-associative IEEE 754 | Fixed canonical pairwise tree (or sequential) | Reproducible across runs with the same tile/tree shape; never assumed associative under `E5102` |

### Indirect reads are asked for ahead of time

In `acc = f(acc ^ tab[idx[i]])` each row waits on RAM, and `tab[idx[i]]` is only requested once the row before has finished computing. The compiler requests it 16 rows earlier, so the wait overlaps the work (`zclang/prefetch.py`). This is a hint: results, traps and row order are unchanged.

It applies to a `for` or `par for` loop over `a..b` when all of these hold:

- the index can be computed ahead: from the loop variable, integer values the loop does not change, reads of slices or arrays it does not write, and arithmetic (including a helper made only of arithmetic, such as a hash);
- the index is not simply `a*i + b`, which the processor already follows;
- a row is slow to finish: its reads form a chain (`big[mid[idx[i]]]`), or it has a nested loop or calls a function that loops;
- at run time, the table read is larger than 4 MiB (`-DZC_PF_MIN_BYTES=...` to change it).

It does not apply when the next index depends on the row before (`j = next[j]`), nor to `while` loops or table scans. Turn it off with `--no-prefetch`; measure with `python3 benchmarks/prefetch_bench.py`.

---

## 11. Relational Tables, Incremental Views & Phases

ZC replaces heap-allocated OOP object graphs with four flat, contextual primitives:

| Primitive | Role |
| :--- | :--- |
| `table` | Fixed-capacity SoA storage with zero-`malloc` `.snapshot()`, `.restore(s)`, `.diff(s)`, `.apply_patch(p)`, `.fork()`. |
| `state` | Disjoint partition inside a `table` (zero-branch iteration, O(1) `move_state`, per-column `invariant`). |
| `incremental view` | O(\|Δ\|) DBSP-maintained query (`from`, `where`, `group_by`, `join`, `fixpoint reach ... via`). |
| `phase` | Unit of parallel work with explicit `reads(...)` / `writes(...)` / `transitions(...)` effects (`E5401`–`E5404`). |

A `for` over a state may delete or move rows: each row present when the loop starts, and still in that state when reached, is visited once. After removing the current row, do not use it again.

A `sum` or `count` view without `group_by` reads its table again at `sync` once more than a small share of its rows have changed, which is then cheaper than one delta per row; the answer is the same. This is off when the table is forked, restored or patched.

A view computes what a loop over the rows would. Its expressions may use the row's columns, constants, operators, `as`, `?:`, struct fields and array elements; sums, minima, maxima and keys are integers. A `join` filters each side on its own (`where a.hp > 0 and b.level > 1`) and counts pairs. Anything else is refused (`E5404`). Writing inside a column (`row.pos.x = v`, `row.path[i] = v`), `.restore(s)` and `.apply_patch(p)` make the next `sync` read the tables again. A patch applies to the rows it was diffed from and to nothing else: restore its base first, or apply the patches before it in order. Otherwise `apply_patch` stops the program before writing anything, even if the values happen to be the same.

A `min` view without `group_by` is also an index: `for t in NextDue.upto(now) { ... }` visits only the rows whose value is `<= now` (unordered; call `.sync()` first).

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

**Critical path.** Build with `--phase-times` and run the program: it writes each phase's total time to `$ZC_PHASE_TIMES` on exit. Then `zc file.zc --critical-path --durations times.json` prints, for each `run_phases` call, the earliest and latest start of every phase, its slack and the longest chain (PERT / CPM). A phase also answers for the columns the functions it calls touch (`E5401` / `E5402` name the function).

**Several cores.** The phases of a wave run on several cores when that is safe (no shared rows or view, at most one of them calls C, none uses `raw`) and when the last run says it can save at least 50 µs, 500 µs on Windows (`-DZC_PHASE_PAR_MIN_NS=<ns>` changes this). The first run of a wave is in order. Results are the same either way.

**Rhythms.** `phase Economy every 15 ...` is due one instant in fifteen, and `every 15 after 7` picks which one. `run_phases_at(tick, A, B)` takes the instant (any whole number, usually a column you already keep, read once before any phase runs) and runs the phases due then, so a replay or a restored snapshot keeps the same rhythm. `run_phases` refuses a phase with `every`, and `N`, `K` are constants with `0 <= K < N` (`E5404`). `--critical-path` adds the average and the worst instant, which is where `after` helps spread the load.

**Degraded mode.** `phase Sparks optional ...` may be skipped. `run_phases_within(budget_ns, A, B)` (or `run_phases_at_within(instant, budget_ns, ...)`) always runs the other phases, and runs an optional one only if its last duration still fits in the budget after them. An optional phase may read anything, but no other phase may use what it writes, so skipping it never changes their results (`E5404`). It cannot use `raw`; what a C call does is not checked. It reads the clock, so `#[deterministic]` refuses it. A plain `run_phases` runs every phase.

### Work per distinct situation, not per row

A `for e in Table.State` loop whose body depends only on the columns of `e`, its own
locals and constants (pure functions of scalars allowed) gets the same writes for two
rows that agree bit for bit on the columns it reads. Call that tuple of values a
*situation*. The compiled program uses this on its own, with no new syntax, and the
results do not change.

* **Rows left untouched** (loops in a `phase`, tables of 256 rows or more). The table groups its rows by
  situation once; the loop then runs over one row per situation, and the next calls
  do not look at the rows at all. A row read from elsewhere is read through its
  situation; a row written on its own moves to a new one. Spawning, deleting, moving
  state, `.snapshot()`, `.restore()`, `.diff()` and `.fork()` first write the values back to the rows,
  and a grouping that did not serve enough loops is not retried right away.
* **Results cached** (a loop or recursion in the body, or about 64 operations). A
  static cache `columns read -> columns written` serves identical rows across calls,
  and sleeps when rows hardly repeat.
* Neither applies to a loop that reads anything else (an outer variable, another row,
  the world), prints, calls C, or leaves a row with `break`. Rows are not left
  untouched when a view follows the state, when two phases of one wave use the table,
  or when a `par` block also runs table loops.
* When every row differs there is nothing to share: the loop gives up after a sample and
  tries again less and less often, and the cost stays within measurement noise. It can
  still reach 10% when the extra code stops gcc from inlining a phase into its caller.
* The values held aside are ordinary memory of the program: `fork()` copies them with
  the rest and `exec` drops them with the rest. Whatever leaves the process (printing, a
  C call, shared memory, `zc_reload`) gets the value of the row. Only a tool that reads
  the table's memory from outside, such as a debugger, can see older values.
* Both use static memory. `--tiny` and `--ram-budget` keep plain loops; the cache also
  needs GCC/Clang atomics.
* `--dump-situations` says which loops qualify and why the others do not.

### Columns that only pay for the bytes they use

Write `i64`, `i32` or `u32`. When ZC can see every use of a table, those columns are stored in
blocks (`csrc/zc_col.h`): each block keeps `base + delta` on 0, 1, 2, 4 or 8 bytes and
widens by itself. Nothing changes in the program, only its memory and speed.

* It happens for a table of at least 65536 rows that is only spawned into, counted and
  walked by `for`: no handle is consumed, no `diff`, `snapshot` or `fork`, no view,
  invariant, `par`, `#[task]`, `zc_reload` or `run_until_idle`. It applies in phases too:
  a loop over a block column runs by blocks, not per distinct situation. In any doubt the
  column stays a plain array.
* Blocks are chosen only if every loop over the table that reads or writes the column is
  one they run faster: sums whose terms read one column (`s += e.x`, `s -= e.x * 3`,
  `s += e.hp as i64`, `if e.k > 0 { s += e.x }`, one accumulator per sum) and `e.x += k`
  or `e.x -= k`, checked or wrapping, for a constant or a local of the column's type.
  Any other body (a cap, `e.x += e.v`, a product of two columns, a call) keeps plain
  arrays, because walking rows through blocks was measured up to 2.8 times slower.
* Overflow is still checked: once for 512 rows when the block's range allows it,
  else row by row, so the program stops on the same row.
* The same sums over plain columns are checked once for 1024 rows, and the C compiler
  vectorizes them; blocks of 8 bytes a row are summed that way too.
* On plain `i32` columns, `e.x += t` and `e.x -= t` (`t` a constant, a local or a column
  the loop does not write, perhaps under an `if`) also go 1024 rows at a time: a chunk that
  overflows is put back and run row by row, so it stops where it did.
* One case is still slower in blocks than on a plain array: a filtered sum over values
  spread beyond 2^32 (about 25% in our measurements).
* `--dump-columns` says what was chosen and why. `--no-block-columns` turns it off, as
  do `--tiny`, `--ram-budget`, `--target`, CompCert and Windows. `zc build` keeps plain
  arrays for now.

---

### A program with no loop: `run_until_idle`

A frame loop or a server loop does not have to be a `while`. Make it a cycle of table states, give each phase one step of it, and hand them to `run_until_idle`:

```zc
table Frame [cap 1] {
    state Start { n: u8 }
    state Drawn { n: u8 }
    state Quit { n: u8 }
}

phase Update reads(Frame.Start.n) transitions(Frame: Start -> Drawn, Frame: Start -> Quit) { ... }
phase Present reads(Frame.Drawn.n) transitions(Frame: Drawn -> Start) {
    for f in Frame.Drawn {
        present()                                  // the wall: a C call, I/O or a wait
        Frame.move_state(f.handle(), Drawn -> Start, f.n)
    }
}

fn main() -> i64 {
    _f := Frame.spawn_Start(0u8)
    run_until_idle(Update, Present)                // returns once no phase has rows
    0
}
```

- A phase waits for the source state of its **first** transition and runs when that state has rows. Each round runs, in the order written, the phases that have rows.
- There is no `stop`: move the row to a state no phase waits for.
- Every cycle of states must cross a **wall**: a phase that reaches the host on every run (a C call other than libm, `mem*` and the C functions that only compute or read memory such as `toupper` or `strcmp`, I/O, a wait), at top level or in a `for` over its own source state that comes before anything able to take rows out of that state. Otherwise `E5405`. A C function of your own counts as a wall even if it only computes. The number of turns has no limit; each turn does.
- What the declarations miss (a called function that moves or spawns rows) is caught at run time: the program traps after more wall-less rounds than the rows of the scheduled tables times their states.
- A phase gives back its arrays and runs its `defer` each time it returns, so a turn cannot pile up memory. Rows are bounded by each table's capacity. Handles from the host (files, reservations) are not tracked yet.
- A search that may never finish does a bounded number of steps per turn and stays in its state. Nothing proves it ends, so the phase says so with `#[may_not_end]`, which also lets it come round without a wall.
- A phase with parameters is written with its arguments, `run_until_idle(Play(&city), Show(&city))`; they are evaluated each time it runs. `Snapshot<T>` names the type of `T.snapshot()`.
- Phases alone never sleep: a wall that waits (vsync, a blocking read) is what paces them.

**Waiting without spinning.** List a [`#[task]`](#functions-that-wait-task) beside the phases, by name and without parentheses. Its sleeps and descriptor waits then belong to the same scheduler:

```rust
#[task(cap = 16)]
fn listen(fd: i64) {
    for _ in 0..1000000 {
        task_readable(fd)
        take_one(fd)            // files a row that `Handle` picks up
    }
}

run_until_idle(Handle, Reply, listen)
```

Each turn runs the ready phases, then the task rows that are due. When neither has anything to do the program sleeps until the next deadline or descriptor (`epoll` on Linux) and uses no processor meanwhile, apart from a check every 100 ms for a descriptor closed under a waiter. It returns when no phase is ready and no listed task has a row left. A task step counts as a wall. A task that receives values has no rows to wake and cannot be listed.

The rule is Esterel's ban on instantaneous loops and Lustre's "every cycle goes through a delay", applied to table states.

---

### Functions that wait: `#[task]`

A `#[task]` function is written like any function and waits with `task_sleep(ms)` or `task_readable(fd)`. The compiler turns it into one table row per started task, so thousands of them need no thread and no stack:

```zc
#[task(cap = 64)]
fn blink(id: i64, times: i64) {
    for i in 0..times {
        task_sleep(10)
        report(id, i)
    }
}
```

`blink_spawn(id, times)` adds a row, `blink_run()` runs until none is left (one blocking call for all of them), `blink_run_virtual()` does the same on a clock that jumps to the next deadline, and `blink_pending()` counts the rows left. Variables that live across a wait must be numbers or bools, with an explicit type. Waits go in the task itself, not in a function it calls.

`task_readable(fd)` returns when `poll(fd, POLLIN)` would report something: data, end of file, a broken stream or a bad number. A regular file is ready at once. Several rows may wait on the same descriptor. Each row is woken from its own event, so rows that keep waiting cost nothing (`epoll` on Linux, `poll` elsewhere). A descriptor closed, or closed and reused, while a row waits on it is noticed within 100 ms. At most 65536 rows wait on descriptors at once, numbered below 65536, in at most 16 task functions.

A task may receive values with `task_recv()`. It is accepted when the compiler can drop the task altogether, because the values can be counted in any order:

```zc
table Out [cap 1] { state One { totals: [i64; 8] } }

#[task]
fn source(id: i64, each: i64) {
    sum: i64 := 0
    for _ in 0..each {
        v: i64 := task_recv()
        sum += v
    }
    for r in Out.One {
        r.totals[usize(id & 7)] += sum
    }
}
```

Accepted shapes, each for values and totals that are `i64`:

| in the task | as written |
| :--- | :--- |
| sum, count | `sum += f(v, id)`, `n += 1`, then `r.column += sum` |
| maximum, minimum | `best = max(best, v)` or `if v > best { best = v }`, then `r.column = max(r.column, best)` |
| filter | `if test(v, id) { ... }` around any of the above, without `else` |
| by a key | `for r in T.S { r.column[key(v, id)] += v }` inside the loop |
| two stages | `next_send(key(id), sum)` at the end, when `next` only adds up (or only takes the maximum of) what it receives, with the same operation |

A test on a running total, a value compared with another value, or a subtotal that is used any other way is refused: it needs all its values first. Overflow checks may trap in a different order when signs are mixed.

`source_spawn(id, each)` only counts the values expected, `source_send(id, v)` adds `v` into `Out` at once, and `source_pending()` is the number of values still expected. The totals are complete only when it is 0: that is the wall, and reading them earlier sees partial sums. A value is not checked against its own source's count. `zc file.zc --walls` says for each wait whether it is a wall, and why. A table column holds at most 64 bytes.

### New code, same tables: `zc_reload`

```zc
cimport "zc_reload.h"

fn main() -> i32 {
    if !zc_reloaded() {
        // set the tables up, once
    }
    // ... and when new code is ready, between two batches of work:
    why := zc_reload("./program-v2") // returns only if it did not happen
}
```

The program becomes the new file with every table as it was: rows, handles, views, waiting `#[task]` rows and received totals. Open files and sockets stay open. The new file is read before it is run: if its tables differ in name, capacity, states, column names or types, or if a task's waits are cut differently, `zc_reload` returns 2 and the old code goes on (1: unreadable, 3: could not hand over). Locals of `main`, memory owned by C code, threads and program arguments are not carried: call it from `main`, not from inside a task, once buffered input has been consumed. A waiting task resumes at the wait with the same number, in the new code. POSIX only (macOS has no `fexecve`, so there the file is run by its path); under `#[sandbox]` it needs `ffi` among the capabilities of `main`.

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
| `zc ask file.zc <fn>` (`--list`, `--answers`, `--save`) | Questions that separate a function from the variants its contracts accept; answers become `test_*` asserts |
| `zc bridge <input> [--mode ...] [--auto-plan]` | Verified C / Rust / ZC / Java / C# / Go / Python ABI bridge ([bridge.md](bridge.md)) |
| `zc lift legacy.c -o out.zc --verify` | Deterministic zero-LLM C11-to-ZC lifter |
| `zc selfhost [verify\|build\|version]` | Experimental Stage-1 native subset compiler ([../compiler_zc/README.md](../compiler_zc/README.md)) |
| `zc lsp` / `--diag=human\|ai\|json\|sarif` | Language Server Protocol & structured diagnostics |

Common compiler flags: `--emit-c <path>`, `--emit-lib`, `--emit-header <path>`, `--emit-gpu=wgsl|msl|opencl|all`, `--stats`, `--dump-fusion`, `--dump-dbsp`, `--dump-phases`, `--no-prefetch`, `--phase-times`, `--critical-path [--durations <json>] [--cores <n>]`, `--critical-svg <path>`, `--dump-situations`, `--no-situations`, `--dump-columns`, `--no-block-columns`, `--ram-budget <bytes>`, `--tiny`, `--cc auto|gcc|clang|zig|ccomp`, `--backend c11|compcert`, `--target <triple>`, `-g`, `--strict-syntax`.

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
| `E5303` | Ahead | Something in `ahead` could be seen before the exact answer |
| `E5401`–`E5404` | Relational Tables & Phases | `E5401`/`E5402` undeclared read/write, `E5403` state invariant, `E5404` bad transition/view |
| `E5501`–`E5503` | FFI Bridge | `E5501` non-C-ABI type, `E5502` missing `restrict`, `E5503` unbounded raw pointer |
| `E5601`–`E5604` | Ultra-Memory Engine | `E5601` `#[ram_budget]` exceeded, `E5602`–`E5604` `@virtual` / catalytic constraints |
| `E6001`–`E6003` | C11 Backend | Unsupported codegen, missing C compiler, link failure |
| `W2001`–`W5205` | Warnings | `W2001` unreachable arm, `W2002` unused local, `W2003` boolean blindness, `W4001` PackedCompact fallback, `W4002` legacy hint, `W5205` runtime-checked contract |

## Inline assembly

Inside `raw`, `asm(...)` and `asm_volatile(...)` are GCC extended asm. The
template is passed through unchanged. Whatever the instructions write goes
through a pointer, and operands are listed in GCC order (outputs, inputs,
clobbers), so `%0`, `%1` mean what they mean in C.

```zc
raw {
    asm_volatile("btsq %1,%0", asm_mem("m", words), asm_in("Ir", bit), asm_clobber("memory"))
    asm("rep; bsf %1,%0", asm_out("=r", as_ptr(x)), asm_in("rm", x))
}
```

## The address of a field

Inside `raw`, `as_ptr(p.field)` with `p: *S` is C's `&p->field`. Read and write
a field through it with `raw_read` / `raw_write`.

## Addresses in data

`addr_of(x)` is the address of a function, a `static` or a string literal, as
`u64`. `addr_of(x, n)` adds `n` bytes. It is a link-time constant, so a
`static` may hold it; in code it needs `raw`.

```zc
static TABLE: [u64; 2] := [addr_of(compare), addr_of("name")]
```
