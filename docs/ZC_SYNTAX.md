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
- **Integer literals & digit separators (`_`):** Decimal (`1000000`, `1_000_000`), hex (`0xFF_00`), binary (`0b1010_0101`), and octal (`0o755`; C-style leading-zero octal like `010` is rejected with `E1003`).
- **Byte / character literals (`u8`):**
  - **Valid:** Single-quoted 1-byte ASCII or escape literals: `'G'`, `'\n'`, `'\r'`, `'\t'`, `'\0'`, `'\\'`, `'\''`, `'\x41'`.
  - **Usable in:** Expressions, `const`, arrays (`['G', 'P', 'U']`), and `switch` / range patterns (`'a'..='z' => ...`).
  - **Rejected (`E1001`):** Empty `''`, multi-char `'ab'`, and unescaped non-ASCII (`> 0x7F`).
  - *Why `u8` (and not `const u8`):* Like `42` (`i64`), a scalar literal is a by-value rvalue (copied into a register); mutability belongs to the binding (`x := 'G'` vs `const X := 'G'`).
- **String literals (`cstr`) vs Byte string literals (`const u8[]`):**
  - **`"hello"` (`cstr`):** NUL-terminated C string pointer (`const char *`) for C FFI and diagnostics (no `.len`).
  - **`b"GPU"` (`const u8[]`):** Immutable zero-copy byte slice (`{ ptr, len }`) pointing to `.rodata`, with **no implicit NUL** (binary-safe, supports `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\xNN`, e.g. `b"_zcstream._udp.local\x00"`). Supports static `.len`, indexing (`b"GPU"[0] == 'G'`), sub-slicing (`b"hello"[1..4]`), and fixed-array init (`tag: u8[3] := b"GPU"`). It is `const u8[]` (unlike scalar `'G': u8`) because it borrows read-only static memory.
- **Compound assignments (single LHS evaluation):** `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=`.

## 3. Functions, Zero-`mut` References (`&T`), Uniform Access & UFCS (Zero `::`, Zero `impl`, Zero `self`)
- **Single function keyword & zero-`mut` model (`const` + `&T` + mutable-by-default `T[]`):**
  ```zc
  fn push_slot(r: &RingArq, seq: u32) {
      r.slots[r.head] = seq
      r.head = r.head +% 1
  }

  fn write_u16_be(dst: u8[], val: u16) {
      dst[0] = u8(val >> 8)
      dst[1] = u8(val & 0xFF)
  }
  ```
- **Single-level non-null references (`&T`):** Parameters needing in-place mutation take `r: &T` (nested `&&T` is forbidden). Inside the callee, `r` auto-dereferences transparently (`r.field = x`, `r[i] = y`, forwarding `r` to another `&T` parameter stays single-level). Call sites accept explicit `&x` (`parse(wire, &out)`), bare mutable lvalues, or UFCS (`ring.push_slot(42)`), reject `const` / rvalue temporaries (`E2001`), and enforce the Law of Exclusivity (`E2012` + `ZC_RESTRICT`).
- **Mutable-by-default slices (`T[]`) vs read-only views (`const T[]`):** Sub-slicing a mutable buffer (`write_u16_be(pkt[0..plen], 0x1234)`) requires zero `mut` noise at call sites, while mutation through `const` buffers or `const T[]` slices is statically rejected (`E2001`).
- **Dot `.` everywhere (zero `::`):** `Frame.new(...)`, `r.head`, `ring.push_slot(42)`.
- **UFCS (Uniform Function Call Syntax):** Any function `fn f(x: T, ...)` or `fn f(x: &T, ...)` in scope may be called either as `f(x, ...)` or as `x.f(...)`.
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
- **Bitwise operators (`&`, `|`, `^`, `~`, `<<`, `>>`):** Mixing bitwise operators with comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`) without parentheses is a **hard compile error (`E1005`, enabled by default — no flag needed)**, eliminating C's infamous `flags & MASK == ACTIVE` bug (`(flags & MASK) == ACTIVE` required).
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
| Non-owning view (slice) | `u8[]`, `const u8[]` | `{ uint8_t *ptr; size_t len; }` (2 registers, 0 copy; mutable by default) |
| Non-null parameter ref | `&T` (single-level; no `&&T`) | `T * restrict` (auto-deref in body, `E2012` disjointness) |
| Dynamic bounded array (0 malloc) | `u8[..]`, `u8[..1024]`, `i64[..][1, 2, 3]` | Auto-colored `LIFO` / `Bipolar` / `Ring` / `PackedCompact` |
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
- **Ergonomic fixed-size & VarArray initializers (`T[N]` and `T[..]`):**
  ```zc
  zeros: u8[64]  := [..0]                   // or [0; ..] — length inferred from type
  hdr:   u8[16]  := [0x5A, 0x43, ..0]       // prefix + default fill
  lut:   u8[256] := [0..4 = 0xFF, 4..=7 = 0xAA, 10 = 1, ..0]  // range & indexed fills
  nums:  i64[..] := [1, 2, 3]               // VarArray initialized from list literal
  xs             := i64[..][1, 2, 3]        // explicit canonical VarArray literal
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

## 11. Four-Walls Hardware-First Extensions (Fusion, Multi-CPU/GPU, Wire/Linear Protocols & Static Contracts)

### 11.1 Automatic Inter-Loop Fusion & Dead-Temp Contraction (Wall 1A)
- Adjacent `for` / `par for` loops (and trailing `par reduce`) over identical `[lo, hi)` domains are automatically fused when the exact rational Farkas solver proves legality (no negative-distance cross-loop dependence for `for`; strictly pointwise for `par for`).
- Block-local pointwise temporaries (`tmp[i]`) that are dead after the fused group are **contracted to loop-local register scalars** (zero backing allocation, 0 DRAM traffic for `tmp`).
- Resource-bounded grouping (`R_max` live streams cap with P0/P1/P2 Pareto pruning) prevents register spilling.
- **Opt-out & observability:** annotate a loop with `#[no_fuse]` to disable fusion; pass `--dump-fusion` to print JSON fusion & DRAM-reduction metrics (`--no-fusion` disables globally).

### 11.2 Unified Multi-CPU & Multi-GPU Parallel Syntax (Wall 2)
`par` accepts an optional execution-space & schedule clause while keeping bare `par for` / `par reduce` 100% backward compatible:
```zc
par for i in 0..n { ... }                             // default multi-CPU pool (128B ARM64 / 64B x86 cacheline aligned)
par(cpu, threads = 4) for i in 0..n { ... }           // explicit CPU thread cap
par(numa) for i in 0..n { ... }                       // NUMA-aware static affinity
par(steal) for i in 0..n { ... }                      // Chase-Lev work-stealing for irregular loops
par(gpu) for i in 0..n { ... }                        // single GPU (device 0)
par(gpu[d]) for i in 0..n { ... }                     // explicit GPU device index d
par(gpus, tile = 256, halo = 1) for i in 1..n - 1 {   // balanced multi-GPU shard + stencil halo
    out[i] = 0.25f32 * a[i - 1] + 0.5f32 * a[i] + 0.25f32 * a[i + 1]
}
s := par(all) reduce(+) i in 0..n { a[i] * b[i] }     // bit-exact heterogeneous CPU + multi-GPU reduction
```
- **Static GPU admissibility checks:** `E5105` rejects non-GPU-safe operations (`raw {}`, `region {}`, `chan`, `VarArray`, host `extern "C"` calls, recursion); `E5106` rejects WGSL/Metal `f64` (no silent truncation), SRAM tile budget overflows (`16 KiB` WGSL / `32 KiB` Metal / `48 KiB` OpenCL with `+1` odd-stride 32-bank padding), and halo mismatches.
- **Portable GPU shader emission:** `--emit-gpu=wgsl|msl|opencl|all` (optional `--emit-gpu-dir <dir>`).

### 11.3 Linear Protocol Typestate, Zero-Copy `#[wire]`, & `#[deterministic]` (Wall 3B)
- **`linear struct` (QTT `Mult.ONE` — 0 bytes runtime overhead):**
  ```zc
  pub linear struct ConnInit   { id: i32 }
  pub linear struct ConnAuthed { id: i32, epoch: i32 }
  fn handshake(c: ConnInit) -> ConnAuthed {
      id := c.id
      drop(c)
      ConnAuthed { id: id, epoch: 1 }
  }
  ```
  Forbids BOTH double-use/replay (`E3001`) AND silent drop on any path (`E3002`), plus promotion to `shared` (`E3003`). Use zero-cost `drop(x)` inside terminal transitions to consume a linear value.
- **Zero-copy `#[wire(...)]` on `packed struct`:**
  ```zc
  #[wire(magic = 0x5A433031, version = 1, endian = "le")]
  packed struct PacketHdr { magic: u32, version: u16, flags: u16 }
  // Auto-generates strict-aliasing-safe memcpy methods:
  //   PacketHdr.validate_wire(buf: const u8[]) -> PacketHdr ! i32
  //   PacketHdr.encode_wire(val: PacketHdr, buf: u8[]) -> u64 ! i32
  //   PacketHdr.wire_size() -> u64
  ```
  Annotating `#[wire(schema = "dag")]` wires `validate_wire` directly to the Lean 4.36.0-generated $O(N)$ DAG validator (`csrc/zcvid_zerocopy_validator_gen.h`).
- **`#[deterministic]` effect guard (`E5301`):** forbids `raw {}` and ambient OS clock/network/FS/RNG calls (`now_ns`, `std/net`, etc.) directly or transitively inside Deterministic Simulation Testing (`std/sim`) harnesses.

### 11.4 Static Farkas Contracts & Sub-50ms `zc verify` CLI (Wall 4)
- **Function & loop contracts (zero new reserved keywords):**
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
- **Three honest tiers (Exact Rational Two-Phase Bland Simplex + Chvátal-Gomory Integer Cuts — zero SMT/Z3, zero floats):**
  1. **`PROVED_FARKAS`:** emits machine-checkable integer Farkas + `cg_cut` certificates in `--emit-proof-cert` bundle **v2** and **elides the check at 0 ns** in C11 codegen.
  2. **`VIOLATED` (`E5201`–`E5204`):** extracts an exact integer counterexample vertex `x*` directly into `Diagnostic.facts["counterexample"]` (shown in `--diag=ai` and `--diag=human`).
  3. **`RUNTIME_CHECKED` (`W5205`, or `E5205` under `--strict` / `--contracts=strict`):** non-linear/quantified obligations degrade honestly to checked C11 assertions (`--contracts=check|debug|assume|strict`).
- **Sub-50ms AI verification loop:**
  - `zc verify file.zc [--diag=ai|human|json|sarif] [--strict] [--emit-proof-cert out.json]` (skips C11 compilation).
  - `zc verify --check-cert out.json` — offline exact-integer audit of any v1/v2 proof certificate bundle.

---

## 12. ZC 2.0 — Relational State-Space Computing, DBSP Incremental Views, Effect Phases & First-Class Time

All ZC 2.0 keywords (`table`, `state`, `cap`, `invariant`, `incremental`, `view`, `from`, `where`, `group_by`, `join`, `on`, `fixpoint`, `reach`, `via`, `phase`, `reads`, `writes`, `transitions`) are parsed **strictly contextually** — existing variables, parameters, and struct fields with those names remain 100% valid.

### 12.1 State-Partitioned & Flat SoA Tables (`table` / `state` / `invariant`)
- **State-partitioned SoA `table` (canonical capacity `[cap N]`, default `1024` if omitted):**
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
- **Flat single-state `table`:**
  ```zc
  table Scores [cap 1024] {
      team: i64
      pts: i64
  }
  ```
- **Zero-branch dense iteration, auto-lifting, & $O(1)$ state transitions:**
  - `for e in Entities.Alive { e.pos_x += e.vel_x }` scans only the dense `Alive` SoA partition with zero `if is_alive` branches.
  - `Entities.Alive.apply(integrate, dt)` auto-lifts scalar functions across the dense partition.
  - `h := Entities.spawn_Alive(...)` inserts into a state partition; `Entities.move_state(h, Alive -> Dead, ...)` performs an $O(1)$ swap-remove state transition.
  - Column `invariant(expr)` predicates are checked statically via the exact Farkas prover (`E5403` with exact counterexample on violation).

### 12.2 DBSP Incremental Views (`incremental view`)
Incremental views differentiate relational queries algebraically over $\mathbb{Z}$-sets (deltas of weight $+1 / -1$) and maintain exact bit-for-bit equality with full from-scratch recomputation across inserts, updates, and deletes:
- **Filter / Map / Group-By Aggregate (`sum`, `count` in $O(|\Delta|)$; non-invertible `min`, `max` via $O(\log N)$ indexed heap):**
  ```zc
  pub incremental view TeamScore :=
      from Entities.Alive
      where hp > 0
      group_by team
      sum(hp)
  ```
- **Equi-Join (Leibniz Bilinear DBSP rule $(\Delta A \bowtie B_{t-1}) + (A_{t-1} \bowtie \Delta B) + (\Delta A \bowtie \Delta B)$):**
  ```zc
  pub incremental view Hits :=
      join a in Units.Alive, b in Towers.Alive
      on a.cell == b.cell
      where a.hp > 0
  ```
- **Recursive Reachability Fixpoint (DBSP $\mathcal{D}^2$ with exact $-1$ retraction):**
  ```zc
  pub incremental view Powered :=
      fixpoint reach from Sources via Cables
  ```
- **View inspection & diagnostics:** call `ViewName.sync()`, `ViewName.get(key)`, `ViewName.count()`, `ViewName.delta_count()`, and inspect differentiated plans via `--dump-dbsp`.

### 12.3 Effect-Declared Phases & Conflict-Free Parallel Scheduling (`phase` / `run_phases`)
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
- **Static footprint enforcement:** reading an undeclared table column inside a `phase` raises `E5401` (`phase_undeclared_read`); writing an undeclared column raises `E5402` (`phase_undeclared_write`), both with structured `--diag=ai` facts and exact `reads(...)`/`writes(...)` fixes.
- **Minimal parallel wave DAG:** inside functions, `run_phases(Physics, Ai, Render)` analyzes declared `reads`/`writes` footprints to group conflict-free phases into lock-free parallel execution waves (`--dump-phases` prints the exact conflict DAG and wave schedule).

### 12.4 First-Class Time: Snapshots, Diffs, Patches & Parallel World Forks
Every `table` supports deterministic, zero-`malloc` value-time operations:
- `snap := Entities.snapshot()` — captures an exact point-in-time table state.
- `Entities.restore(snap)` — rewinds the table to `snap`.
- `patch := Entities.diff(snap)` and `Entities.apply_patch(patch)` — computes and applies exact $\mathbb{Z}$-set state deltas.
- `alt := Entities.fork()` — clones an isolated table state for speculative/parallel simulation without mutating the original world.

