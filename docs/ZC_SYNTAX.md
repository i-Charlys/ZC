# ZC Language Reference (v1.0)

**ZC** (`.zc`, CLI `zc`) is a systems language compiling to strict ISO C11 with **zero heap allocations** (`0` calls to `malloc`/`calloc`/`realloc`/`free`) and **no garbage collector**.

---

## Table of Contents

**Part I — Core Language**
1. [Primitive Types & Literals](#1-primitive-types--literals)
2. [Variables, Constants & Definite Assignment](#2-variables-constants--definite-assignment)
3. [Operators & Numeric Safety](#3-operators--numeric-safety)
4. [Composite Types](#4-composite-types)
5. [Functions, References (`&T`), UFCS & Visibility](#5-functions-references-t-ufcs--visibility)
6. [Control Flow](#6-control-flow)
7. [Compile-Time Execution & C Interop](#7-compile-time-execution--c-interop)

**Part II — Optional Safety, Parallelism & Data-Oriented Extensions**

8. [Static Contracts](#8-static-contracts)
9. [Linear Typestate, `#[wire]` & `#[deterministic]`](#9-linear-typestate-wire--deterministic)
10. [Parallelism (`par for` / `par reduce`) & Loop Fusion](#10-parallelism-par-for--par-reduce--loop-fusion)
11. [Relational Tables, Incremental Views & Phases (ZC 2.0)](#11-relational-tables-incremental-views--phases-zc-20)
12. [Toolchain CLI](#12-toolchain-cli)

---

# Part I — Core Language

## 1. Primitive Types & Literals

### 1.1 Scalar Types

| ZC Type | C11 Equivalent | Notes |
|---|---|---|
| `i8`..`i64`, `u8`..`u64` | `int8_t`..`int64_t`, `uint8_t`..`uint64_t` | Fixed-width integers |
| `i1`..`i64`, `u1`..`u64` | Smallest native int + exact mask/sign-ext | Arbitrary bit-width (`u6` = `0..63` eliminates bounds checks on `T[64]`) |
| `usize`, `isize` | `size_t`, `ptrdiff_t` | Pointer-sized integers |
| `f32`, `f64` | `float`, `double` | Non-trapping IEEE-754 floats |
| `bool` | `bool` | Distinct type (`true`/`false` only; integers are not truthy) |
| `void` / `unit` | `void` | Empty return type |
| `cstr` | `const char *` | NUL-terminated C string pointer |

### 1.2 Numeric Literals

```zc
1_000_000       // decimal (`_` separators optional)
0xFF_00         // hex
0b1010_0101     // binary
0o755           // octal (leading-zero `010` is a compile error: E1003)
42u32           // typed integer suffix (`u1`..`u64`, `i1`..`i64`)
3.14f32         // 32-bit float (`3.14` defaults to `f64`)
```

### 1.3 Byte Literals (`u8`) & String Literals (`cstr` vs `const u8[]`)

- **Byte literal (`u8`):** `'G'`, `'\n'`, `'\r'`, `'\t'`, `'\0'`, `'\\'`, `'\''`, `'\x41'`. Empty `''`, multi-char `'ab'`, and unescaped non-ASCII (`> 0x7F`) are errors (`E1001`). Always `u8` (value type, no platform `char` signedness).
- **C string (`"hello"`, type `cstr`):** NUL-terminated `const char *` without `.len` (for C FFI / logs).
- **Byte string (`b"GPU"`, type `const u8[]`):** Read-only zero-copy `{ ptr, len }` view into `.rodata`, binary-safe (no implicit NUL, allows `\x00`, supports `.len`, `b"GPU"[0] == 'G'`, `b"hello"[1..4]`).

---

## 2. Variables, Constants & Definite Assignment

```zc
x := 0                            // mutable local, inferred type (`i64`)
seq: u32 := 1                     // explicit type
x = 1                             // reassignment

const MAX_SLOTS := 64             // compile-time constant
const MAGIC: u32 := 0x5A43_4D34   // typed constant
```

- Strict C-style `{ ... }` block scope. Newlines end statements (`;` is optional).
- **Definite assignment (`E2015`) & unused warning (`W2002`):**

```zc
val: i32
if cond {
    val = 10
} else {
    val = 20
}
// Reading `val` if any path skipped assignment -> compile error E2015.
// Never reading a declared local -> warning W2002 (prefix with `_val` to silence).

buf: u8[4096] := uninit           // explicit opt-out: emits bare `uint8_t buf[4096];` (no memset)
```

---

## 3. Operators & Numeric Safety

```zc
// Arithmetic:
a + b    a - b    a * b    a / b    a % b     // standard
a +% b   a -% b   a *% b                      // modular wraparound
a +| b   a -| b                               // branchless saturating clamp
// Compound assignments (LHS evaluated once): += -= *= /= %= &= |= ^= <<= >>=

// Comparisons:
0 <= x < n          // chained: evaluates `x` once -> `(0 <= x) and (x < n)`
-1 < 1u32           // `true` (exact mathematical signed/unsigned comparison)

// Boolean & bitwise:
ready and not closed or force                 // boolean ops: `and`, `or`, `not`
a & b   a | b   a ^ b   ~a   a << n   a >> n  // bitwise ops
if (flags & MASK) == ACTIVE { ... }           // unparenthesized `flags & MASK == ACTIVE` -> E1005

// Casts & branchless ops:
b := u8(val & 0xFF)          // functional cast `T(x)`
flag := u8(a > b)            // branchless bool -> int (0 or 1)
best := a > b ? a : b        // pure scalar branches -> branchless; calls/`/`/`%` -> short-circuit if/else
sel  := select(cond, a, b)   // eager: evaluates both args, always branchless
cl   := clamp(x, lo, hi)     // branchless min / max / clamp / abs
```

---

## 4. Composite Types

| Concept | ZC Syntax | C11 Representation |
|---|---|---|
| Fixed array | `u8[16]`, `const u8[16]` | `uint8_t a[16]` |
| Slice (non-owning view) | `u8[]`, `const u8[]` | `{ uint8_t *ptr; size_t len; }` (2 registers) |
| Dynamic bounded array (0 malloc) | `u8[..]`, `u8[..1024]` | Arena-backed array (`LIFO`/`Bipolar`/`Ring`/`Packed`) |
| Structs | `struct`, `soa struct`, `packed struct`, `extern struct` | Explicit layout (see 4.2) |
| Enum / Bitflags | `enum E: u8`, `flags F: u8` | Exact-width integer (`uint8_t`) |
| Option | `?T` (`Some(v)`, `none`, `??`) | `{ bool is_some; T val; }` |
| Result | `T ! E` (`Ok(v)`, `Err(e)`, `?`) | `{ bool is_ok; union { T ok; E err; }; }` |
| Opaque handle | `opaque UdpSocket` | Distinct hidden OS/C handle |
| Raw pointer | `*u8`, `const *u8`, `*void` | `uint8_t *` (dereferenced only in `raw {}`) |
| SPSC pipe | `pipe i64[256]` | Lock-free ring channel |

### 4.1 Arrays (`T[N]`), Slices (`T[]`) & Dynamic Arrays (`T[..]`)

```zc
// Fixed-size array initialization:
grid           := [0.0; 1024]                               // repeat value N times (infers f64[1024])
zeros: u8[64]  := [..0]                                     // fill entire typed array with 0
hdr:   u8[16]  := [0x5A, 0x43, ..0]                         // prefix + fill remaining slots with 0
lut:   u8[256] := [0..4 = 0xFF, 4..=7 = 0xAA, 10 = 1, ..0]  // ranges/indices + default fill

// Slices (non-owning window into an existing buffer — bounds-checked, elided when statically proven):
rw: u8[]       := hdr[0..4]     // read-write view (`[0, 4)`, len == 4)
ro: const u8[] := hdr[0..4]     // read-only view (writes -> E2001)

// Dynamic bounded arrays (0 malloc — compiler auto-selects LIFO, Bipolar, Ring, or Packed arena):
nums: i64[..] := [1, 2, 3]
xs            := i64[..][1, 2, 3]
```

### 4.2 Structs (4 Layouts)

```zc
struct PacketMeta { flag: u8, ts: u64, kind: u8 }          // auto-reordered to minimize padding
soa struct Particle { x: f64, y: f64, vx: f64, vy: f64 }   // columnar 128B-aligned arrays in `Particle[N]` (SIMD)
packed struct WireHdr { version: u4, flags: u4, seq: u32 } // 0 padding, bit-packed via safe memcpy
extern struct CTimeSpec { tv_sec: i64, tv_nsec: i64 }      // exact C declaration order & ABI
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
```

### 4.5 Opaque Handles, Raw Pointers & Pipes

- `pub opaque UdpSocket` — declares a distinct external handle type with no visible fields.
- `*T`, `const *T`, `*void` — C FFI pointers; dereferencing (`raw_read`/`raw_write`/`ptr_add`) requires `raw { ... }`.
- `ch: pipe i64[256]` — zero-malloc lock-free SPSC channel between parallel tasks.

---

## 5. Functions, References (`&T`), UFCS & Visibility

- Parameters pass by value. In-place mutation uses a **non-null single-level reference `&T`** (C: `T * restrict`; no `&&T`; auto-derefs via `.`).
- **UFCS:** Any free function `fn f(x: T, ...)` or `fn f(x: &T, ...)` can be called as `f(&x, ...)`, `f(x, ...)`, or `x.f(...)`.
- Passing `const` or a temporary to `&T` is `E2001`. Aliasing the same mutable variable across two `&T` arguments (`swap(&a, &a)`) is `E2012`.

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

// All three calls are identical:
ring := Ring { slots: [0u32; 64], head: 0u32 }
push_slot(&ring, 42u32)
push_slot(ring, 42u32)
ring.push_slot(42u32)
```

- **Generics (monomorphized, zero vtables):** `pub fn fill_bytes[const N: usize](dst: &u8[N], val: u8) { ... }` (`[...]` avoids `<`/`>` parsing ambiguity).
- **Visibility:** Private to the current `.zc` file by default; prefix with `pub` to export. Dot `.` is used for all member/namespace access (`Status.Ok`, `r.head`, `ring.push_slot(42)`).

---

## 6. Control Flow

### 6.1 `if` / `else`, Single-Line `=>`, Condition Bindings & Branch Hints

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
```

### 6.2 Exhaustive `switch` (No Implicit Fallthrough)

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

---

## 7. Compile-Time Execution & C Interop

```zc
comptime if target.os == "windows" { ... }   // type-checked conditional compilation
cimport "zcrudp_fec_ge.h"                    // direct C header import (0 ns FFI, -flto inline)

extern "C" {
    fn puts(s: cstr) -> i32
}

fn peek(p: const *u8) -> u8 {
    return raw { raw_read(p) }               // raw pointer deref confined to `raw {}`
}
```

---

# Part II — Optional Safety, Parallelism & Data-Oriented Extensions

## 8. Static Contracts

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

- `#[deterministic]` rejects (`E5301`) `raw {}` and OS clock/network/FS/RNG calls for deterministic simulation testing (`std/sim`).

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

- Adjacent `for`/`par for` loops over identical `[lo, hi)` ranges are fused automatically when legal, contracting dead temporaries into registers (`#[no_fuse]`, `--no-fusion`, `--dump-fusion`).

---

## 11. Relational Tables, Incremental Views & Phases (ZC 2.0)

> All ZC 2.0 keywords (`table`, `state`, `cap`, `incremental`, `view`, `from`, `where`, `group_by`, `join`, `on`, `fixpoint`, `reach`, `via`, `phase`, `reads`, `writes`, `transitions`) are contextual.

```zc
// State-partitioned SoA table (zero-branch iteration over `Entities.Alive`, O(1) `move_state`):
pub table Entities [cap 1024] {
    state Alive { pos_x: f32 @spatial(morton), pos_y: f32, vel_x: f32, vel_y: f32, team: i64, hp: i32 invariant(hp > 0) }
    state Dead  { pos_x: f32, pos_y: f32, timer: f32 }
}

// Incremental views (O(|Delta|) DBSP maintenance; `.sync()`, `.get(k)`, `.count()`, `--dump-dbsp`):
pub incremental view TeamScore := from Entities.Alive where hp > 0 group_by team sum(hp)
pub incremental view Hits      := join a in Units.Alive, b in Towers.Alive on a.cell == b.cell where a.hp > 0
pub incremental view Powered   := fixpoint reach from Sources via Cables

// Effect-declared parallel phases (undeclared read = E5401, write = E5402; auto-waves via `run_phases`):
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

- Every `table` also supports zero-`malloc` `.snapshot()`, `.restore(snap)`, `.diff(snap)`, `.apply_patch(patch)`, and `.fork()`.

---

## 12. Toolchain CLI

| Command | Purpose |
|---|---|
| `zc init` / `build` / `run` / `test` | Project scaffold, SHA-256 incremental C11 build, run, tests |
| `zc fmt file.zc` (`--check`, `--stdout`) | Canonical formatter |
| `zc verify file.zc` (`--strict`, `--emit-proof-cert`) | Sub-50ms static contract verification |
| `zc explain <CODE>` / `zc explain --list` | Built-in error & warning reference (`E2012`, `W2002`, ...) |
| `zc fix file.zc` (`--dry-run`) | Apply verified quick fixes |
| `zc bridge api.zc --emit-rust ... --emit-header ...` | Verified C / Rust / ZC / Java / C# / Go / Python ABI bridge |
| `zc lift legacy.c -o out.zc --verify` | Deterministic zero-LLM C11-to-ZC lifter |
| `zc lsp` / `--diag=human\|ai\|json\|sarif` | LSP server & structured diagnostic outputs |
