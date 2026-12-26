"""Built-in concise explanations (`zc explain <CODE>`) for ZC diagnostic codes."""

from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Any, Dict, List, Optional


@dataclass(frozen=True)
class ErrorExplanation:
    """Structured explanation for a single ZC diagnostic code."""

    code: str
    title: str
    category: str
    cause: str
    bad: str
    good: str
    fix: str

    def to_dict(self) -> Dict[str, Any]:
        return {
            "code": self.code,
            "title": self.title,
            "category": self.category,
            "cause": self.cause,
            "bad": self.bad,
            "good": self.good,
            "fix": self.fix,
        }


_RAW_EXPLANATIONS: List[ErrorExplanation] = [
    # ------------------------------------------------------------------
    # E0xxx: CLI / Manifest / IO
    # ------------------------------------------------------------------
    ErrorExplanation(
        code="E0001",
        title="Invalid CLI flag or invocation",
        category="CLI / IO",
        cause="An unsupported CLI flag, conflicting backend/target option, or invalid input file count was passed to `zc`.",
        bad="zc --backend compcert --target x86_64-windows-gnu main.zc",
        good="zc --cc zig --target x86_64-windows-gnu main.zc -o app.exe",
        fix="Check `zc --help` and supply compatible `--cc`, `--backend`, `--target`, and input file arguments.",
    ),
    ErrorExplanation(
        code="E0002",
        title="File, module, or manifest not found",
        category="CLI / IO",
        cause="The requested `.zc` source, imported module, C header, or `zc.toml` manifest could not be found or read.",
        bad='import "missing_mod.zc";',
        good='import "existing_mod.zc";',
        fix="Verify the relative path, pass `-I <dir>` for extra search paths, or check file permissions.",
    ),
    ErrorExplanation(
        code="E0003",
        title="Invalid zc.toml manifest configuration",
        category="CLI / IO",
        cause="A field in `zc.toml` has an invalid format (for example, a linker flag instead of a bare library name).",
        bad='libs = ["-lm"]',
        good='libs = ["m"]',
        fix="Use bare library names in `zc.toml` and valid manifest schema entries.",
    ),
    # ------------------------------------------------------------------
    # E1xxx: Lexing, Parsing, Imports
    # ------------------------------------------------------------------
    ErrorExplanation(
        code="E1001",
        title="Unexpected character in source",
        category="Syntax",
        cause="The lexer encountered a character that is not valid in ZC source code outside strings or comments.",
        bad="fn main() -> i64 { x := 1 @ 2; return x }",
        good="fn main() -> i64 { x := 1 + 2; return x }",
        fix="Remove or replace the invalid character with a valid ZC operator or token.",
    ),
    ErrorExplanation(
        code="E1002",
        title="Unterminated block comment",
        category="Syntax",
        cause="A `/*` block comment reached end-of-file without a matching `*/` delimiter.",
        bad="/* TODO: finish parser\nfn main() -> i64 { return 0 }",
        good="/* TODO: finish parser */\nfn main() -> i64 { return 0 }",
        fix="Add a closing `*/` to terminate the block comment.",
    ),
    ErrorExplanation(
        code="E1003",
        title="Malformed numeric literal",
        category="Syntax",
        cause="A hexadecimal (`0x`), binary (`0b`), or numeric literal is missing digits or has an invalid suffix.",
        bad="x := 0x;",
        good="x := 0xFF;",
        fix="Provide at least one valid digit in the literal's base and a valid integer/float suffix.",
    ),
    ErrorExplanation(
        code="E1004",
        title="Unterminated string or character literal",
        category="Syntax",
        cause="A string or character literal was not closed with its matching quote before the end of line or file.",
        bad='s := "hello;',
        good='s := "hello";',
        fix='Close the literal with `"` (or escape embedded quotes with `\\"`).',
    ),
    ErrorExplanation(
        code="E1005",
        title="Syntax error (unexpected token)",
        category="Syntax",
        cause="The parser encountered a token that does not match ZC grammar at this position.",
        bad="fn add(a: i64, b: i64) -> i64 { return a + }",
        good="fn add(a: i64, b: i64) -> i64 { return a + b }",
        fix="Check missing delimiters, expression operands, or canonical ZC declaration syntax (`x := expr`, `switch`, `stop`/`next`).",
    ),
    ErrorExplanation(
        code="E1006",
        title="Invalid assignment target",
        category="Syntax",
        cause="The left-hand side of an assignment is not an assignable lvalue (variable, field, or index expression).",
        bad="fn f() { (1 + 2) = 3 }",
        good="fn f() { x := 1; x = 3 }",
        fix="Assign only to a mutable variable, struct field, or mutable array/slice element.",
    ),
    ErrorExplanation(
        code="E1007",
        title="Invalid attribute argument",
        category="Syntax",
        cause="An attribute such as `#[aara(...)]` or `#[storage(...)]` received an unexpected or typed argument.",
        bad="#[aara(deg = 2i64)] fn f(n: i64) -> i64 { return n }",
        good="#[aara(deg = 2)] fn f(n: i64) -> i64 { return n }",
        fix="Use an unsuffixed integer or valid identifier/string argument required by the attribute.",
    ),
    ErrorExplanation(
        code="E1008",
        title="Unsupported extern ABI",
        category="Syntax",
        cause="An `extern` block specified an ABI other than `\"C\"`.",
        bad='extern "stdcall" { fn foo() -> i64 }',
        good='extern "C" { fn foo() -> i64 }',
        fix='Use `extern "C"` for C11 FFI declarations.',
    ),
    ErrorExplanation(
        code="E1009",
        title="Circular module import",
        category="Syntax",
        cause="Two or more `.zc` files import each other in a cycle.",
        bad='// a.zc: import "b.zc";  // b.zc: import "a.zc";',
        good='// common.zc imported by both a.zc and b.zc',
        fix="Extract shared types/functions into a leaf module to break the import cycle.",
    ),
    ErrorExplanation(
        code="E1998",
        title="Comptime or module import failure (LSP analysis)",
        category="Syntax",
        cause="An unexpected error occurred during module import expansion, `cimport` parsing, or `comptime` evaluation in the language server.",
        bad='import "broken_module.zc"',
        good='import "valid_module.zc"',
        fix="Run `zc --check <file.zc>` to inspect the full import or `comptime` diagnostic and fix the underlying error.",
    ),
    ErrorExplanation(
        code="E1999",
        title="Internal parser failure (LSP analysis)",
        category="Syntax",
        cause="The parser raised an unexpected syntax exception while analyzing an incomplete or malformed buffer in the language server.",
        bad="fn broken( {",
        good="fn ok() -> i32 { 0i32 }",
        fix="Complete or correct the syntax near the reported cursor location and re-run `zc --check <file.zc>`.",
    ),
    ErrorExplanation(
        code="E2001",
        title="Type error, unknown symbol/field, or arity mismatch",
        category="Types & Exclusivity",
        cause="An expression's type does not match what is expected, a referenced variable/function/field does not exist, or a call passes the wrong number of arguments.",
        bad="fn add(a: i64, b: i64) -> i64 { return a + b }\nfn main() -> i64 { return add(1) }",
        good="fn add(a: i64, b: i64) -> i64 { return a + b }\nfn main() -> i64 { return add(1, 2) }",
        fix="Match the expected type (use explicit casts like `i64(x)` when converting), fix typos in identifiers/fields, or pass the required arguments.",
    ),
    ErrorExplanation(
        code="E2002",
        title="Invalid switch scrutinee type",
        category="Types & Exclusivity",
        cause="A `switch` expression attempted to match on a type that does not support pattern matching.",
        bad="fn f(x: f64) -> i64 { return switch x { _ => 0 } }",
        good="fn f(x: i64) -> i64 { return switch x { 0 => 1, _ => 0 } }",
        fix="Use `if`/`else` for floating-point values or `switch` on integers, bools, enums, options, or results.",
    ),
    ErrorExplanation(
        code="E2003",
        title="Non-exhaustive switch expression",
        category="Types & Exclusivity",
        cause="One or more enum variants or domain values are not covered by any `switch` arm.",
        bad="enum Color { Red, Blue }\nfn f(c: Color) -> i64 { return switch c { Color.Red => 1 } }",
        good="enum Color { Red, Blue }\nfn f(c: Color) -> i64 { return switch c { Color.Red => 1, Color.Blue => 2 } }",
        fix="Add arms for every missing variant or a catch-all `_ => ...` arm.",
    ),
    ErrorExplanation(
        code="E2004",
        title="Duplicate definition",
        category="Types & Exclusivity",
        cause="Two items (functions, structs, enums, flags, contracts, fields, or variants) share the same name in the same scope.",
        bad="struct Pt { x: i64, x: i64 }",
        good="struct Pt { x: i64, y: i64 }",
        fix="Rename or remove the duplicate declaration.",
    ),
    ErrorExplanation(
        code="E2005",
        title="Non-C-ABI type in extern \"C\" signature",
        category="Types & Exclusivity",
        cause="An `extern \"C\"` function used a ZC-only type (such as a closure, managed slice, or non-extern struct) that has no stable C ABI representation.",
        bad='extern "C" { fn bad(s: const i64[]) -> i64 }',
        good='extern "C" { fn ok(p: *i64, len: usize) -> i64 }',
        fix="Use C-ABI-compatible primitives, `*T` pointers, or `extern struct` types at the FFI boundary.",
    ),
    ErrorExplanation(
        code="E2006",
        title="Invalid contiguous slice of ring buffer",
        category="Types & Exclusivity",
        cause="A `#[storage(ring)]` buffer wraps around circularly in memory and cannot be borrowed as a single contiguous slice.",
        bad="q := i64[..16] #[storage(ring)]; s := q[0..4]",
        good="q := i64[..16]; s := q[0..4]",
        fix="Access ring elements by index/push/pop, or remove `#[storage(ring)]` if contiguous slicing is required.",
    ),
    ErrorExplanation(
        code="E2008",
        title="Monomorphization recursion limit exceeded",
        category="Types & Exclusivity",
        cause="Recursive generic instantiation produced unbounded distinct type instantiations.",
        bad="fn boom<T>(x: T) -> i64 { return boom([x; 2]) }",
        good="fn ok<T>(x: T, n: i64) -> i64 { if n <= 0 { return 0 } return ok(x, n - 1) }",
        fix="Ensure generic recursion reuses the same type parameters instead of constructing ever-larger nested types.",
    ),
    ErrorExplanation(
        code="E2009",
        title="Private symbol accessed from another module",
        category="Types & Exclusivity",
        cause="A function, type, or constant defined without `pub` was referenced from a different `.zc` module.",
        bad="// mod.zc: fn helper() -> i64 { return 1 }\n// main.zc: helper()",
        good="// mod.zc: pub fn helper() -> i64 { return 1 }\n// main.zc: helper()",
        fix="Mark the symbol `pub` in its defining module if it is part of the module's public API.",
    ),
    ErrorExplanation(
        code="E2010",
        title="Compile-time constant evaluation or range error",
        category="Types & Exclusivity",
        cause="A `comptime` expression overflowed its target integer type or failed constant evaluation.",
        bad="const X: u8 := 300;",
        good="const X: u16 := 300;",
        fix="Widen the integer type or keep the compile-time value within `[min, max]` of the target type.",
    ),
    ErrorExplanation(
        code="E2011",
        title="Unsatisfied or unknown contract bound",
        category="Types & Exclusivity",
        cause="A generic type argument does not implement a required `contract` method or names an undefined contract.",
        bad="contract Hashable { fn hash(self) -> u64 }\nfn f<T: Hashable>(x: T) -> u64 { return x.hash() }",
        good="struct Key { id: u64 }\nfn hash(k: Key) -> u64 { return k.id }",
        fix="Implement the missing contract function(s) for the concrete type or fix the contract name.",
    ),
    ErrorExplanation(
        code="E2012",
        title="Law of Exclusivity violation (aliased mutable borrow)",
        category="Types & Exclusivity",
        cause="The same variable or slice root was passed mutably more than once, or both mutably and immutably in the same call, violating ZC's zero-borrow-checker aliasing guarantee.",
        bad="fn swap_add(a: i64[], b: const i64[]) { a[0] = a[0] + b[0] }\n// swap_add(buf, buf)",
        good="swap_add(buf[0..mid], buf[mid..n])",
        fix="Split into disjoint sub-slices, pass separate buffers, or copy scalar values before calling.",
    ),
    ErrorExplanation(
        code="E2015",
        title="Use of possibly uninitialized variable (definite assignment)",
        category="Types & Exclusivity",
        cause="A variable declared without an initializer (`x: T`) was read along a control-flow path where it was not definitely assigned.",
        bad="fn f(cond: bool) -> i64 {\n  x: i64\n  if cond { x = 1 }\n  return x\n}",
        good="fn f(cond: bool) -> i64 {\n  x: i64\n  if cond { x = 1 } else { x = 0 }\n  return x\n}",
        fix="Assign the variable on every branch (including `else`), give it a default (`x := 0`), or explicitly opt out for I/O buffers with `x: T := uninit`.",
    ),
    ErrorExplanation(
        code="E2016",
        title="Non-diverging `guard ... else` block",
        category="Types & Exclusivity",
        cause="The `else` block of a `guard cond else { ... }` statement can fall through instead of unconditionally diverging via `return`, `stop`, `next`, or labeled block yield.",
        bad="fn f(x: i64) -> i64 {\n  guard x > 0i64 else { _ := x }\n  x\n}",
        good="fn f(x: i64) -> i64 {\n  guard x > 0i64 else { return -1i64 }\n  x\n}",
        fix="End the `guard ... else` block with `return`, `stop`, `next`, or an explicit diverging exit.",
    ),
    ErrorExplanation(
        code="E2050",
        title="Static out-of-bounds array or slice index",
        category="Types & Exclusivity",
        cause="A constant index expression is provably negative or `>= N` for a fixed-size array `T[N]` or slice `T[]`.",
        bad="arr := [1i64, 2i64]\nx := arr[2]",
        good="arr := [1i64, 2i64]\nx := arr[1]",
        fix="Keep constant indices strictly within `0..N` (non-negative and less than the array length).",
    ),
    ErrorExplanation(
        code="E2051",
        title="Invalid `#[memo(N)]` or `#[memo_ring(N)]` attribute signature",
        category="Types & Exclusivity",
        cause="A `#[memo(N)]` or `#[memo_ring(N)]` memoization attribute was duplicated, had a capacity outside `1..=1048576`, or annotated a function that does not take a single by-value integer parameter returning a non-void scalar.",
        bad="#[memo(0)]\nfn bad(a: i64, b: i64) -> i64 { a + b }",
        good="#[memo(64)]\nfn fib(n: i64) -> i64 { if n <= 1i64 { n } else { fib(n - 1i64) + fib(n - 2i64) } }",
        fix="Use a single `#[memo(N)]` / `#[memo_ring(N)]` with `1 <= N <= 1048576` on a single-integer-argument scalar function.",
    ),
    ErrorExplanation(
        code="E2090",
        title="Typed hole or synthesis placeholder requires an expression",
        category="Types & Exclusivity",
        cause="A typed hole (`_?`, `hole(\"name\")`) or synthesis placeholder (`synth()`) was left in the source; the compiler recorded its expected type, in-scope bindings with exact Farkas integer bounds, and enclosing `ensures(...)` obligations.",
        bad="fn inc(x: i64) -> i64 requires(x >= 0) ensures(result == x + 1) => synth()",
        good="fn inc(x: i64) -> i64 requires(x >= 0) ensures(result == x + 1) => x + 1",
        fix="Run `zc holes <file.zc>` to inspect expected types, bounds, and candidates, or run `zc synth <file.zc> --apply` to synthesize and formally prove a verified replacement.",
    ),
    ErrorExplanation(
        code="E2091",
        title="Contract specification unsatisfiable or synthesis failed",
        category="Types & Exclusivity",
        cause="The exact Farkas CEGIS synthesizer (`zc synth`) proved that no integer expression can satisfy the function's `requires(...)` and `ensures(...)` clauses (contradictory specification), or no candidate within the structured synthesis templates satisfied all obligations.",
        bad="fn impossible(x: i64) -> i64 requires(x > 0) ensures(result > x and result < x) => synth()",
        good="fn next_val(x: i64) -> i64 requires(x >= 0) ensures(result == x + 1) => synth()",
        fix="Resolve contradictory `requires(...)`/`ensures(...)` constraints, inspect bounds with `zc holes <file.zc> --diag=ai`, or write the expression manually.",
    ),
    ErrorExplanation(
        code="E2998",
        title="Internal typecheck failure (LSP analysis)",
        category="Types & Exclusivity",
        cause="The typechecker raised an unexpected error while analyzing an incomplete buffer in the language server.",
        bad="fn f(x: ???) -> i64 { x }",
        good="fn f(x: i64) -> i64 { x }",
        fix="Run `zc --check <file.zc>` to inspect the underlying type diagnostic.",
    ),
    ErrorExplanation(
        code="E2999",
        title="Internal monomorphization failure (LSP analysis)",
        category="Types & Exclusivity",
        cause="Generic instantiation raised an unexpected error while analyzing an incomplete buffer in the language server.",
        bad="struct Box[T] { val: T }\nfn main() -> i32 { _ := Box { val: 1 }; 0i32 }",
        good="struct Box[T] { val: T }\nfn main() -> i32 { _ := Box[i64] { val: 1i64 }; 0i32 }",
        fix="Provide valid generic type arguments and run `zc --check <file.zc>` for full diagnostics.",
    ),
    # ------------------------------------------------------------------
    # E3xxx: QTT Linearity, Regions, Escaping Slices, Concurrency
    # ------------------------------------------------------------------
    ErrorExplanation(
        code="E3001",
        title="Linear or region resource consumed more than once (or in loop)",
        category="QTT & Regions",
        cause="A linear (`own`) variable was used after being moved/consumed, or moved inside a loop body where multiple iterations would reuse it.",
        bad="fn f(own x: Buf) { drop(x); drop(x) }",
        good="fn f(own x: Buf) { drop(x) }",
        fix="Consume linear resources exactly once, or pass a borrowed view (`const T[]`/`T[]`) instead of moving.",
    ),
    ErrorExplanation(
        code="E3002",
        title="Linear resource or channel dropped without consumption",
        category="QTT & Regions",
        cause="A linear (`own`) variable or channel went out of scope without being consumed or used.",
        bad="fn f(own x: Buf) -> i64 { return 0 }",
        good="fn f(own x: Buf) -> i64 { consume(x); return 0 }",
        fix="Explicitly consume, return, or close the linear resource before scope exit or early `return`.",
    ),
    ErrorExplanation(
        code="E3003",
        title="Invalid QTT multiplicity conversion",
        category="QTT & Regions",
        cause="A linear (`own`, multiplicity 1) resource was discarded into an `erased` (0) binding or promoted to a `shared` (omega) binding.",
        bad="fn f(own x: Buf) { shared y := x }",
        good="fn f(own x: Buf) { own y := x; consume(y) }",
        fix="Keep linear ownership (`own`) when binding or forwarding linear resources.",
    ),
    ErrorExplanation(
        code="E3004",
        title="Runtime use or mutation of erased (0-multiplicity) binding",
        category="QTT & Regions",
        cause="A binding marked `erased` exists only for static verification/types and cannot be read or mutated at runtime.",
        bad="fn f(erased n: i64) -> i64 { return n }",
        good="fn f(n: i64) -> i64 { return n }",
        fix="Remove the `erased` qualifier if the value is needed at runtime.",
    ),
    ErrorExplanation(
        code="E3005",
        title="Inconsistent linear consumption across branches",
        category="QTT & Regions",
        cause="A linear (`own`) resource was consumed in one branch of an `if`/`switch` but left unconsumed in another.",
        bad="fn f(cond: bool, own x: Buf) { if cond { consume(x) } }",
        good="fn f(cond: bool, own x: Buf) { if cond { consume(x) } else { consume(x) } }",
        fix="Ensure every branch either consumes the linear resource or leaves it live uniformly.",
    ),
    ErrorExplanation(
        code="E3006",
        title="Region nesting depth exceeded",
        category="QTT & Regions",
        cause="Nested `region { ... }` blocks exceeded the certified static depth limit `ZC_RD_MAX_DEPTH`.",
        bad="region { region { ... /* > max depth */ } }",
        good="region { /* flatten nested arenas */ }",
        fix="Flatten unnecessary nested `region` blocks or extract inner work into a helper function.",
    ),
    ErrorExplanation(
        code="E3007",
        title="Escaping slice / region lifetime violation",
        category="QTT & Regions",
        cause="A non-owning slice (`const T[]`/`T[]`) or inner-region reference attempted to escape its declaring scope/region, outlive its backing buffer, or be used after `pop(...)` shrank the backing `T[..]` array.",
        bad="fn bad() -> const i64[] {\n  a: i64[4] := [1, 2, 3, 4]\n  return a[0..4]\n}",
        good="fn good(out: i64[]) -> i64 {\n  out[0] = 1\n  return 1\n}",
        fix="Never return slices to local/inner-region buffers; pass a caller-owned `T[]` output slice (destination-passing style) or return an owned value.",
    ),
    ErrorExplanation(
        code="E3008",
        title="Illegal mutation or consumption of outer variable in parallel block",
        category="QTT & Regions",
        cause="A `parallel` branch mutated or consumed a variable declared outside the read-only barrier (`d_ro`).",
        bad="x := 0; parallel({ x = 1 }, { x = 2 })",
        good="r := parallel({ 1 }, { 2 }); x := r.0 + r.1",
        fix="Return values from `parallel` branches or communicate through typed SPSC/MPSC channels.",
    ),
    ErrorExplanation(
        code="E3009",
        title="Invalid shared variable in parallel block",
        category="QTT & Regions",
        cause="The `shared` argument of `parallel(...)` referenced an unknown or invalid variable.",
        bad="parallel({ 1 }, { 2 }, missing_var)",
        good="cfg := 42; parallel({ cfg + 1 }, { cfg + 2 }, cfg)",
        fix="Pass an in-scope immutable variable or channel as the `shared` argument.",
    ),
    ErrorExplanation(
        code="E3010",
        title="Unsafe concurrent channel access",
        category="QTT & Regions",
        cause="Multiple concurrent receivers or conflicting send/recv capabilities were used on the same SPSC/MPSC channel.",
        bad="parallel({ recv(ch) }, { recv(ch) }, ch)",
        good="parallel({ send(ch, 1) }, { recv(ch) }, ch)",
        fix="Use exactly one consumer branch per channel (SPSC: 1 producer/1 consumer; MPSC: N producers/1 consumer).",
    ),
    ErrorExplanation(
        code="E3011",
        title="Channel payload exceeds page size",
        category="QTT & Regions",
        cause="A zero-copy channel's element type exceeds `ZCRUDP_PAGE_SIZE` (4096 bytes).",
        bad="ch := chan<u8[8192]>(16)",
        good="ch := chan<u8[256]>(16)",
        fix="Keep channel message payloads <= 4096 bytes or pass compact descriptors/handles.",
    ),
    ErrorExplanation(
        code="E3012",
        title="Potential channel deadlock under nested parallel fallback",
        category="QTT & Regions",
        cause="A blocking `recv(...)` inside a nested `parallel` could deadlock when executed sequentially.",
        bad="parallel({ parallel({ recv(ch) }, { 0 }, ch) }, { send(ch, 1) }, ch)",
        good="parallel({ recv(ch) }, { send(ch, 1) }, ch)",
        fix="Avoid blocking `recv` inside nested `parallel` blocks or use `try_recv`.",
    ),
    ErrorExplanation(
        code="E3999",
        title="Internal QTT/region analysis failure (LSP analysis)",
        category="QTT & Regions",
        cause="The QTT multiplicity and region escape analyzer raised an unexpected error on an incomplete buffer in the language server.",
        bad="// malformed region or linear resource usage",
        good="// well-formed region and linear bindings",
        fix="Run `zc --check <file.zc>` to inspect the full QTT/region diagnostic.",
    ),
    # ------------------------------------------------------------------
    # E4xxx: Storage Coloring & Strict Canonical Syntax
    # ------------------------------------------------------------------
    ErrorExplanation(
        code="E4001",
        title="Storage class constraint violation",
        category="Storage & Strict Syntax",
        cause="An explicit `#[storage(...)]` annotation conflicts with the variable's lifetime overlap graph (for example, non-laminar intervals forced to `lifo`).",
        bad="a := ... #[storage(lifo)]; b := ... #[storage(lifo)] // interleaved death",
        good="a := ...; b := ... // let storage coloring select bipolar/lane automatically",
        fix="Remove the conflicting `#[storage(...)]` hint or reorder scopes so lifetimes nest cleanly.",
    ),
    ErrorExplanation(
        code="E4002",
        title="Deprecated legacy syntax rejected under --strict-syntax (or unknown storage hint)",
        category="Storage & Strict Syntax",
        cause="Legacy pre-canonical syntax (`let`, `Slice<T>`, `MutSlice<T>`, `Result<T, E>`, `Option<T>`, `[T; N]`, `None`, `ptr<T>`, `match`, `break`, `continue`, `::`) was used under `--strict-syntax`, or an unknown `#[storage(...)]` hint was written.",
        bad="let x: Slice<i64> = arr[0..4]; match v { 0 => break, _ => continue }",
        good="x: const i64[] := arr[0..4]; switch v { 0 => stop, _ => next }",
        fix="Run `zc fix <file.zc>` or `zc fmt` to migrate to ZC's canonical syntax (`:=`, `const T[]`, `T[]`, `T[N]`, `T ! E`, `?T`, `none`, `*T`, `switch`, `stop`, `next`, `.`).",
    ),
    ErrorExplanation(
        code="E4999",
        title="Internal storage coloring failure (LSP analysis)",
        category="Storage & Strict Syntax",
        cause="The storage coloring pass raised an unexpected error while analyzing an incomplete buffer in the language server.",
        bad="// invalid storage class combination",
        good="// valid automatic or explicit storage hints",
        fix="Run `zc --check <file.zc>` to inspect the full storage coloring diagnostic.",
    ),
    # ------------------------------------------------------------------
    # E5xxx: AARA Stack Bounds & Farkas Disjoint-Write Verification
    # ------------------------------------------------------------------
    ErrorExplanation(
        code="E5001",
        title="AARA stack-bound verification failed (infeasible LP or exceeded budget)",
        category="AARA & Farkas",
        cause="The exact rational AARA LP solver could not synthesize a valid stack/region potential within the requested degree or `#[aara(budget = ...)]` byte limit (for example, dynamic allocation inside an unbounded loop).",
        bad="#[aara(budget = 64)] fn f(n: i64) -> i64 { /* allocates > 64 B */ return 0 }",
        good="#[aara(budget = 4096)] fn f(n: i64) -> i64 { return 0 }",
        fix="Hoist allocations out of loops, wrap per-iteration scratch buffers in `region { ... }`, or increase `#[aara(deg = ...)]` / `budget`.",
    ),
    ErrorExplanation(
        code="E5002",
        title="AARA LP unbounded",
        category="AARA & Farkas",
        cause="The AARA linear program admitted a recession ray with unboundedly negative objective.",
        bad="// malformed negative cost constraint in AARA LP",
        good="// non-negative stack frame and allocation costs",
        fix="Check function recursion/loop bounds and ensure all dynamic size expressions are non-negative.",
    ),
    ErrorExplanation(
        code="E5003",
        title="AARA degree out of bounds or int64_t certificate overflow",
        category="AARA & Farkas",
        cause="The requested `#[aara(deg = ...)]` exceeds `ZC_AARA_MAX_DEG` (8) or cleared-denominator integer certificates overflow signed 64-bit `int64_t`.",
        bad="#[aara(deg = 12)] fn f(n: i64) -> i64 { return n }",
        good="#[aara(deg = 2)] fn f(n: i64) -> i64 { return n }",
        fix="Use an AARA polynomial degree in `0..8` and keep static byte sizes within 64-bit integer range.",
    ),
    ErrorExplanation(
        code="E5101",
        title="Farkas parallel disjoint-write verification failed (data race / colliding affine indices)",
        category="AARA & Farkas",
        cause="Inside `par for`, the exact rational Farkas solver could not prove that write indices across distinct iterations `i != j` are disjoint (or an illegal control-flow jump/aliasing occurred). When possible, the compiler reports a concrete colliding `(i, j)` counterexample.",
        bad="par for i in 0..n {\n  out[i] = a[i]\n  out[i + 1] = b[i] // collides: iter i=0 writes out[1], iter j=1 writes out[1]\n}",
        good="par for i in 0..n {\n  out[2 * i] = a[i]\n  out[2 * i + 1] = b[i]\n}",
        fix="Make write index expressions provably injective and pairwise disjoint across iterations (e.g. `2*i` and `2*i+1`, or write only `out[i]`), or use a sequential `for` loop.",
    ),
    ErrorExplanation(
        code="E5102",
        title="Parallel reduction determinism or Farkas injectivity violation",
        category="AARA & Farkas",
        cause="A `par reduce` used a non-associative floating-point operation (breaking bit-exact determinism) or a `par for` write index could not be proven injective across iterations (e.g. stride `0` or non-affine index).",
        bad="par for i in 0..n { out[0] = i } // all iterations collide at index 0",
        good="par for i in 0..n { out[i] = i }",
        fix="Use an injective affine index `a*i + b` with `a != 0` for `par for` writes, and integer/associative ops (or explicit `#[fast_math]`) for `par reduce`.",
    ),
    ErrorExplanation(
        code="E5105",
        title="Non-GPU-safe operation or call inside GPU `par(gpu|gpus|all)` kernel",
        category="AARA & Farkas",
        cause="Inside a `par(gpu)`, `par(gpu[idx])`, `par(gpus)`, or `par(all)` kernel, the body used a host-only construct (`raw {}`, `region {}`, `chan`, `VarArray`, host `extern \"C\"` calls, closures, strings, or recursion) that cannot execute safely on GPU compute devices.",
        bad="par(gpu) for i in 0..n { raw { host_syscall(i) } }",
        good="par(gpu) for i in 0..n { out[i] = 2.0f32 * a[i] + b[i] }",
        fix="Restrict GPU kernel bodies to pure scalar arithmetic, affine array indexing, pure math intrinsics (`sqrt`, `fma`, `min`, `max`, `abs`), and structured control flow.",
    ),
    ErrorExplanation(
        code="E5106",
        title="GPU target dialect incompatibility (`f64`, SRAM tile overflow, or halo mismatch)",
        category="AARA & Farkas",
        cause="A GPU kernel exceeded the target workgroup SRAM budget (16 KiB WGSL / 32 KiB Metal / 48 KiB OpenCL with +1 odd-stride 32-bank padding), used native `f64` when targeting WGSL/Metal without silent truncation, or accessed stencil offsets beyond the declared `halo=H` radius.",
        bad="par(gpus, tile = 8192, halo = 0) for i in 1..n - 1 { out[i] = a[i - 1] + a[i + 1] }",
        good="par(gpus, tile = 256, halo = 1) for i in 1..n - 1 { out[i] = a[i - 1] + a[i + 1] }",
        fix="Use `f32` for WGSL/Metal (or target OpenCL for `f64`), keep `tile` within target SRAM limits (e.g. `tile = 256`), and set `halo` >= max stencil offset.",
    ),
    ErrorExplanation(
        code="E5201",
        title="Static Farkas precondition `requires(...)` violated at call site",
        category="Static Contracts",
        cause="The exact rational Two-Phase Bland Simplex Farkas + Chvátal-Gomory prover found a concrete integer counterexample showing the caller does not guarantee the callee's `requires(...)` precondition.",
        bad="fn adv(h: i64, cap: i64) -> i64 requires(cap > 0) { h }\nfn main() -> i64 { adv(0, 0) }",
        good="fn adv(h: i64, cap: i64) -> i64 requires(cap > 0) { h }\nfn main() -> i64 { adv(0, 8) }",
        fix="Inspect `facts.counterexample`, guard the call site with an `if`, or strengthen the caller's `requires(...)`.",
    ),
    ErrorExplanation(
        code="E5202",
        title="Static Farkas postcondition `ensures(...)` violated",
        category="Static Contracts",
        cause="The exact Farkas + Chvátal-Gomory prover found an exact integer counterexample (`facts.counterexample`) where the returned `result` violates the function's `ensures(...)` postcondition.",
        bad="fn ring_advance(head: i64, cap: i64) -> i64 requires(cap > 0 and 0 <= head and head < cap) ensures(result < cap) { head + 1 }",
        good="fn ring_advance(head: i64, cap: i64) -> i64 requires(cap > 0 and 0 <= head and head < cap) ensures(result < cap) { nxt := head + 1\n  if nxt == cap { 0 } else { nxt } }",
        fix="Inspect the exact integer counterexample in `--diag=ai` / human output and fix the violating branch or tighten `requires(...)`.",
    ),
    ErrorExplanation(
        code="E5203",
        title="Loop `invariant(...)` failed on entry or inductive step",
        category="Static Contracts",
        cause="A `while` or `for` loop `invariant(...)` either did not hold on loop entry (init) or was not preserved across a loop body iteration (inductive step), with a concrete counterexample.",
        bad="i := 0\nwhile i < n invariant(i > 0) { i += 1 }",
        good="i := 0\nwhile i < n invariant(0 <= i and i <= n) { i += 1 }",
        fix="Adjust initialization before the loop, update the loop body, or weaken/strengthen `invariant(...)` so both entry and step hold.",
    ),
    ErrorExplanation(
        code="E5204",
        title="Loop termination variant `decreases(...)` violated",
        category="Static Contracts",
        cause="A loop `decreases(V)` variant was either not proven non-negative (`V >= 0`) while the loop guard holds, or failed to strictly decrease (`V' < V`) on a loop iteration.",
        bad="while i < n invariant(0 <= i and i <= n) decreases(n - i) { i += 0 }",
        good="while i < n invariant(0 <= i and i <= n) decreases(n - i) { i += 1 }",
        fix="Ensure the loop body strictly decreases `V` on every iteration and that `invariant ∧ guard => V >= 0`.",
    ),
    ErrorExplanation(
        code="E5205",
        title="Non-linear or unproved contract rejected under `--strict` / `--contracts=strict`",
        category="Static Contracts",
        cause="A contract expression fell outside linear integer arithmetic + Chvátal-Gomory cuts (e.g., general variable*variable multiplication or array quantifiers). Under `--strict`, Tier-3 runtime fallback is rejected so unproved obligations are never confused with proved ones.",
        bad="fn sq(x: i64) -> i64 ensures(result == x * x) { x * x } // under --strict",
        good="fn dbl(x: i64) -> i64 requires(x >= 0) ensures(result == 2 * x) { x + x }",
        fix="Express the contract using linear integer arithmetic (`+`, `-`, `* const`, `min`, `max`, `abs`), or compile without `--strict` to use honest checked runtime guards.",
    ),
    ErrorExplanation(
        code="E5206",
        title="Missing mathematical contract under `--require-proofs` / `--ai-proofs`",
        category="Static Contracts",
        cause="Under `--require-proofs` (AI-proof enforcement mode), every user-defined function (other than parameterless `main` and `#[test]` functions) must declare at least one statically provable mathematical contract (`requires(...)` and/or `ensures(...)`). Tier-3 runtime fallbacks are also forbidden (`E5205`).",
        bad="fn clamp_pos(x: i64) -> i64 { if x < 0 { 0 } else { x } } // under --require-proofs",
        good="fn clamp_pos(x: i64) -> i64 ensures(result >= 0) { if x < 0 { 0 } else { x } }",
        fix="Add a statically provable `requires(...)` and/or `ensures(...)` clause expressing the function's mathematical specification.",
    ),
    ErrorExplanation(
        code="E5301",
        title="Non-deterministic effect forbidden inside `#[deterministic]` function",
        category="Determinism & DST",
        cause="A function annotated with `#[deterministic]` (or one of its transitive callees) performed an impure ambient operation (`raw {}`, `now_ns`, OS clock/network/filesystem/RNG calls), breaking bit-exact Deterministic Simulation Testing (`Trace = F(seed)`).",
        bad="#[deterministic]\nfn step() -> i64 { now_ns() }",
        good="#[deterministic]\nfn step(now_virtual_ns: i64) -> i64 { now_virtual_ns + 1000 }",
        fix="Remove `raw {}` and ambient OS calls; pass virtual time, PRNG, and fault-injected I/O explicitly via `std/sim` (`ZcSimWorld`).",
    ),
    ErrorExplanation(
        code="E5401",
        title="Phase reads undeclared table column",
        category="Relational & Phases",
        cause="A `phase` read a table state column that was not listed in its `reads(...)` (or `writes(...)`) footprint, breaking static conflict analysis and race-free parallel wave scheduling.",
        bad="phase Physics writes(Entities.Alive.pos_x) {\n  for e in Entities.Alive { e.pos_x = e.pos_x + e.vel_x }\n}",
        good="phase Physics reads(Entities.Alive.vel_x) writes(Entities.Alive.pos_x) {\n  for e in Entities.Alive { e.pos_x = e.pos_x + e.vel_x }\n}",
        fix="Add the read column to the phase's `reads(...)` clause (or apply the attached verified quick-fix).",
    ),
    ErrorExplanation(
        code="E5402",
        title="Phase writes undeclared table column",
        category="Relational & Phases",
        cause="A `phase` mutated a table state column that was not listed in its `writes(...)` footprint, which could cause silent data races in parallel `run_phases(...)` waves.",
        bad="phase Physics reads(Entities.Alive.vel_x) {\n  for e in Entities.Alive { e.pos_x = e.pos_x + e.vel_x }\n}",
        good="phase Physics reads(Entities.Alive.vel_x) writes(Entities.Alive.pos_x) {\n  for e in Entities.Alive { e.pos_x = e.pos_x + e.vel_x }\n}",
        fix="Add the written column to the phase's `writes(...)` clause (or apply the attached verified quick-fix).",
    ),
    ErrorExplanation(
        code="E5403",
        title="Static Farkas table state `invariant(...)` violated",
        category="Relational & Phases",
        cause="A row spawn, column write, or state transition assigned a value that violates a table state's `invariant(...)` predicate, proved false by ZC's exact rational Farkas solver with a concrete integer counterexample.",
        bad="table Entities [cap 64] { state Alive { hp: i32 invariant(hp > 0) } }\n// Entities.spawn_Alive(0) or e.hp = 0",
        good="table Entities [cap 64] { state Alive { hp: i32 invariant(hp > 0) } }\n// Entities.spawn_Alive(100) or Entities.move_state(h, Alive -> Dead, ...)",
        fix="Inspect `facts.counterexample`, supply a value satisfying the state invariant, or transition the row to a state whose invariant allows it.",
    ),
    ErrorExplanation(
        code="E5404",
        title="Invalid table state transition, phase schedule, or incremental view definition",
        category="Relational & Phases",
        cause="A `move_state` transition targeted an undefined state or was not declared in the enclosing phase's `transitions(...)` clause, a `run_phases(...)` call referenced an unknown phase, or an `incremental view` referenced an unknown table, state, or column.",
        bad="phase Cull writes(Entities.Alive.hp) {\n  Entities.move_state(h, Alive -> Dead, 0.0)\n}",
        good="phase Cull writes(Entities.Alive.hp) transitions(Entities: Alive -> Dead) {\n  Entities.move_state(h, Alive -> Dead, 0.0)\n}",
        fix="Declare `transitions(Table: Src -> Dst)` on the phase, verify all table/state/column names in `incremental view`, and check `run_phases(...)` arguments.",
    ),
    ErrorExplanation(
        code="E5405",
        title="Invalid `#[sovereign]` ZcCapsule v3 native lowering contract",
        category="Relational & Phases",
        cause="A function annotated with `#[sovereign]` is lowered directly inside `codegen_c11` into a sealed binary `ZcCapsule v3` executed via Dual-Map RW->RX native codegen. It accepts bare `#[sovereign]`, must return `i64`, and accepts only `i64` scalar and `i64[]` slice parameters.",
        bad="#[sovereign]\nfn bad_kernel(x: f64) -> f64 { x }",
        good="#[sovereign]\nfn good_kernel(x: i64, n: i64, dst: i64[], src: const i64[]) -> i64 { ... }",
        fix="Remove duplicate/unknown arguments on `#[sovereign]` and restrict the signature to `i64` scalars, `i64[]` slices, and an `i64` return type.",
    ),
    ErrorExplanation(
        code="E5406",
        title="Invalid holographic law / entropy event / observer attribute",
        category="Relational & Phases",
        cause="A `#[holographic_law(...)]`, `#[entropy_event]`, or `#[holographic_observer]` attribute was duplicated, given invalid arguments, or applied to an incompatible function signature.",
        bad="#[holographic_law]\n#[holographic_law]\nfn bad() -> i64 { 0i64 }",
        good="#[holographic_law(step)]\nfn evolve(x: i64) -> i64 { x + 1i64 }",
        fix="Attach at most one valid holographic attribute matching the required signature and arguments.",
    ),
    ErrorExplanation(
        code="E5407",
        title="Invalid or duplicate `swarm wire` declaration",
        category="Relational & Phases",
        cause="A `swarm wire` declaration specified an unsupported transport mode or duplicated an existing `swarm wire` name.",
        bad="swarm wire bus { payload: u64, escrow: 16, mode: invalid }",
        good="swarm wire bus { payload: u64, escrow: 16, mode: ring }",
        fix="Use a supported `swarm wire` mode and ensure every `swarm wire` name is unique.",
    ),
    # ------------------------------------------------------------------
    # E55xx: Polyglot Verified ABI Bridge (`zc bridge`)
    # ------------------------------------------------------------------
    ErrorExplanation(
        code="E5501",
        title="Non-C-ABI type crossing `zc bridge` FFI boundary",
        category="FFI Bridge",
        cause="A function exported or imported across the `zc bridge` ABI boundary uses a type with no stable C ABI representation (such as a non-`#[repr(C)]` Rust struct, Rust `String`/`Vec`/`Box`, double-reference `&&T`, `T **`, or a non-`extern` ZC struct with hidden padding or field reordering).",
        bad="pub struct BadMsg { name: String, data: Vec<u8> }\npub fn send_bad(m: BadMsg) -> i32 { 0 }",
        good="#[repr(C)]\npub struct GoodMsg { id: u64, count: u32, flags: u32 }\npub fn send_good(m: GoodMsg) -> i32 { 0 }",
        fix="Annotate cross-ABI structs with `#[repr(C)]` (Rust) or `pub extern struct` / `pub packed struct` (ZC), and replace owned heap containers (`String`/`Vec`) with borrowed slices (`&[u8]` / `const u8[]`).",
    ),
    ErrorExplanation(
        code="E5502",
        title="C FFI aliasing risk (`restrict` missing on mutable pointer parameters)",
        category="FFI Bridge",
        cause="A C function takes multiple mutable pointer parameters (or a mutable and immutable pointer of the same element type) without C11 `restrict`, so generating a safe Rust `&mut [T]` wrapper could violate Rust's no-alias exclusivity rule and trigger undefined behavior.",
        bad="int32_t mix_bufs(uint8_t *dst, size_t dst_len, uint8_t *src, size_t src_len);",
        good="int32_t mix_bufs(uint8_t * restrict dst, size_t dst_len, const uint8_t * restrict src, size_t src_len);",
        fix="Add C11 `restrict` qualifiers to disjoint pointer parameters in the C header, or pass `--allow-unchecked-c` only if aliasing exclusivity is enforced externally.",
    ),
    ErrorExplanation(
        code="E5503",
        title="Unbounded raw C pointer without paired length parameter",
        category="FFI Bridge",
        cause="A C function accepts a raw data pointer (`T *` / `const T *` / `void *`) without an immediately paired length parameter (`size_t` / `uint32_t` / `uint64_t`), preventing safe Rust slice (`&[T]` / `&mut [T]`) wrapper synthesis.",
        bad="int32_t hash_raw(const uint8_t *data);",
        good="int32_t hash_raw(const uint8_t * restrict data, size_t data_len);",
        fix="Pair every C buffer pointer with an explicit length parameter (`const T * restrict ptr, size_t len`), or pass `--allow-unchecked-c` to opt out of safe slice checking.",
    ),
    # ------------------------------------------------------------------
    # E56xx: Ultra-Memory Engine (RAM Budgets, Rematerialization, Catalytic)
    # ------------------------------------------------------------------
    ErrorExplanation(
        code="E5601",
        title="Static RAM budget exceeded (`#[ram_budget(...)]`)",
        category="Ultra-Memory Engine",
        cause="The exact static memory footprint (`static_globals + pinned_globals + phase_overlay_scratchpad + worst_call_stack`) exceeded the declared `#[ram_budget(...)]` byte limit (even by 1 byte).",
        bad="#[ram_budget(65536)]\n// static_globals=16384 + overlay=49152 + call_stack=4096 = 69632 B > 65536 B",
        good="#[ram_budget(65536)]\n// overlay disjoint phases or mark pure DRAM-spilling buffers `@virtual` / `bitpacked struct`",
        fix="Split overlapping buffer lifetimes across phases, pack fields into `bitpacked struct`, compress constant LUTs with `zc pack`, or run `zc mem-plan <spec.json> --ram-budget <bytes>` to inspect the exact byte map.",
    ),
    ErrorExplanation(
        code="E5602",
        title="Impure or mutated-input computation rejected for rematerialization (`@virtual`)",
        category="Ultra-Memory Engine",
        cause="A computation marked `@virtual` (explicit rematerialization) is either non-deterministic/impure (reads RNG, clocks, I/O, or ambient state) or has an input buffer mutated before its last consumer use, violating Lock 1 (Purity & Immutability).",
        bad="@virtual\nfn sample(src: u32[]) -> u32 { /* src mutated before last use or calls rand() */ }",
        good="@virtual\nfn weight(src: const u32[], i: usize) -> u32 { return src[i] * 3 + 1 }",
        fix="Remove `@virtual` so the result is stored in RAM, or make the computation deterministically pure over inputs that remain immutable until the last consumer finishes.",
    ),
    ErrorExplanation(
        code="E5603",
        title="Rematerialization fan-out explosion rejected (`@virtual`)",
        category="Ultra-Memory Engine",
        cause="Rematerializing a high-fan-out computation would multiply per-element recompute cycles (`fan_out_reads * recompute_cycles_per_elem`) past the maximum allowed DRAM-miss overhead (`dram_miss_cycles_per_elem * max_overhead_factor`), risking an O(N) -> O(N^2) performance cliff (Lock 3).",
        bad="@virtual // fan_out_reads=64, recompute=50 cycles/elem -> 3200 cycles >> 4 * 120 DRAM miss cycles",
        good="// Store high-fan-out table in overlaid RAM or reduce fan-out via loop fusion / Treeverse checkpoints",
        fix="Store high-fan-out intermediates in the phase overlay scratchpad, fuse consumer loops to reduce `fan_out_reads`, or use Treeverse checkpointing (`plan_treeverse_checkpoints`).",
    ),
    ErrorExplanation(
        code="E5604",
        title="Non-reversible operation inside catalytic scratchpad borrow",
        category="Ultra-Memory Engine",
        cause="A catalytic memory borrow temporarily reuses dirty RAM under the invariant that the workspace is restored bit-for-bit before release; a lossy or non-invertible write (`AND`, `OR`, shift-truncation, or direct clobber) destroys original bits and cannot be reversed.",
        bad="// catalytic borrow: dst[i] = dst[i] & mask (lossy: cleared bits cannot be recovered)",
        good="// catalytic borrow: dst[i] = dst[i] ^ tmp; ...; dst[i] = dst[i] ^ tmp (exact XOR involution)",
        fix="Restrict catalytic workspace updates to algebraically reversible operations (XOR, modular add/sub, Feistel rounds) paired with their exact inverse before releasing the borrow.",
    ),
    ErrorExplanation(
        code="E5999",
        title="Internal AARA verification failure (LSP analysis)",
        category="AARA & Farkas",
        cause="The AARA stack-bound verifier raised an unexpected error while analyzing an incomplete buffer in the language server.",
        bad="// malformed stack bound or recursion pattern",
        good="// well-formed bounded function with #[aara(deg = ...)]",
        fix="Run `zc --check <file.zc>` to inspect the full AARA verification diagnostic.",
    ),
    # ------------------------------------------------------------------
    # E6xxx: C11 Backend & Codegen
    # ------------------------------------------------------------------
    ErrorExplanation(
        code="E6001",
        title="Unsupported C11 codegen construct",
        category="C11 Backend",
        cause="The C11 backend encountered an unsupported storage class or type layout during code emission.",
        bad="// unsupported backend combination",
        good="// standard ISO C11 supported construct",
        fix="Check storage hints and target backend flags (`--backend c11` vs `--backend compcert`).",
    ),
    ErrorExplanation(
        code="E6002",
        title="C11 compiler or toolchain binary not found",
        category="C11 Backend",
        cause="The requested backend compiler (`gcc`, `clang`, `zig`, `ccomp`, `ar`) or sanitizer runtime was not found in `PATH`.",
        bad="zc --cc clang main.zc # when clang is not installed",
        good="zc --cc auto main.zc",
        fix="Install the requested compiler, adjust `PATH`, or use `--cc auto` (run `zc doctor` to inspect toolchains).",
    ),
    ErrorExplanation(
        code="E6003",
        title="C11 backend compilation or link failure",
        category="C11 Backend",
        cause="The underlying C compiler (`gcc`/`clang`/`zig cc`/`ccomp`) or linker returned a non-zero exit code.",
        bad="zc main.zc -lmissing_lib",
        good="zc main.zc -lm",
        fix="Inspect the reported C compiler/linker message, check `-I`/`-L`/`-l` flags, or inspect `--emit-c` output.",
    ),
    ErrorExplanation(
        code="E6101",
        title="Static dynamic-type lattice TypeError in lifted Python code",
        category="Dynamic Lifting",
        cause="The dynamic tag-set lattice proved that an operation in lifted Python code will unconditionally fail at runtime with a `TypeError` (for example, adding an `int` and a `str`, or indexing a non-container).",
        bad='x = 1 + "hello"  # provable TypeError',
        good='x = 1 + 2',
        fix="Ensure operands have compatible runtime tags across all control-flow paths before lifting.",
    ),
    # ------------------------------------------------------------------
    # Warnings
    # ------------------------------------------------------------------
    ErrorExplanation(
        code="W2001",
        title="Unreachable switch arm",
        category="Warnings",
        cause="A `switch` arm is completely shadowed by earlier patterns and can never execute.",
        bad="switch x { _ => 0, 1 => 1 }",
        good="switch x { 1 => 1, _ => 0 }",
        fix="Move specific patterns before catch-all `_` patterns or remove the dead arm.",
    ),
    ErrorExplanation(
        code="W2002",
        title="Unused local variable",
        category="Warnings",
        cause="A local variable was declared (initialized or uninitialized) and never read before leaving scope.",
        bad="fn f() -> i64 { val: i32; return 0 }",
        good="fn f() -> i64 { _val: i32; return 0 }",
        fix="Remove the unused variable or prefix its name with `_` (e.g. `_val`) if intentional.",
    ),
    ErrorExplanation(
        code="W2003",
        title="Adjacent bare boolean literals (boolean blindness)",
        category="Warnings",
        cause="A function call passed two or more consecutive bare `true`/`false` literals, making the call site ambiguous and easy to transpose.",
        bad="open_cfg(path, true, false)",
        good="open_cfg(path, CfgFlags.ReadOnly)",
        fix="Replace bare boolean parameters with typed `flags`, an `enum`, or descriptive local bindings.",
    ),
    ErrorExplanation(
        code="W3001",
        title="Trivial pass-through wrapper function (`zc lean`)",
        category="Warnings",
        cause="A non-entry function does nothing except forward its parameters verbatim to another function.",
        bad="fn wrap(x: i64) -> i64 { compute(x) }",
        good="// call compute(x) directly",
        fix="Call the target function directly or remove the redundant pass-through wrapper.",
    ),
    ErrorExplanation(
        code="W3002",
        title="Dead private function (`zc lean`)",
        category="Warnings",
        cause="A private (non-`pub`, non-entry) function is never called anywhere in the translation unit.",
        bad="fn unused_helper(x: i64) -> i64 { x + 1i64 }",
        good="pub fn api_helper(x: i64) -> i64 { x + 1i64 }",
        fix="Delete the unused private function or mark it `pub` if it is part of the module's public API.",
    ),
    ErrorExplanation(
        code="W3003",
        title="Non-trivial function without contract, assert, or test (`zc lean`)",
        category="Warnings",
        cause="A function with branching, loops, or `raw {}` blocks has no `requires`/`ensures` contract, no `assert(...)`, and no `test_*` caller.",
        bad="fn clamp(x: i64) -> i64 { if x < 0i64 { 0i64 } else { x } }",
        good="fn clamp(x: i64) -> i64 ensures(result >= 0i64) { if x < 0i64 { 0i64 } else { x } }",
        fix="Add a `requires(...)`/`ensures(...)` contract, an `assert(...)`, or a `test_*` unit test.",
    ),
    ErrorExplanation(
        code="W3004",
        title="Shortcut marker missing upgrade trigger (`zc lean`)",
        category="Warnings",
        cause="A `// shortcut: <limit>` technical-debt comment omitted the comma-separated upgrade condition explaining when the shortcut must be replaced.",
        bad="// shortcut: fixed 64-entry table",
        good="// shortcut: fixed 64-entry table, upgrade to dynamic hash map when entries > 48",
        fix="Use the format `// shortcut: <limit>, <when to upgrade>`.",
    ),
    ErrorExplanation(
        code="W3005",
        title="Single-caller private helper (`zc lean --level=ultra`)",
        category="Warnings",
        cause="A private helper function is called from only one call site in the file.",
        bad="fn step_once(x: i64) -> i64 { x + 1i64 }",
        good="// inline into the single caller unless isolating real complexity",
        fix="Inline the helper into its sole caller or keep it only if it isolates distinct complexity.",
    ),
    ErrorExplanation(
        code="W4001",
        title="Dynamic array fell back to relocatable PackedCompact storage",
        category="Warnings",
        cause="Because lifetimes overlapped non-laminarly beyond bipolar lanes, storage coloring placed the `VarArray` in `PackedCompact` (which may compact/relocate on growth).",
        bad="// >2 mutually interleaved dynamic arrays in one region",
        good="// scope temporary VarArrays in inner `region { ... }` blocks",
        fix="Nest temporary allocations inside `region { ... }` or annotate `#[storage(packed)]` explicitly if compaction is intended.",
    ),
    ErrorExplanation(
        code="W4002",
        title="Legacy syntax hint (auto-fixable to canonical ZC)",
        category="Warnings",
        cause="A deprecated pre-canonical syntax form was detected (`let`, `Slice<T>`, `match`, `break`, `continue`, `::`, etc.).",
        bad="let x := 1; match x { 1 => break, _ => continue }",
        good="x := 1; switch x { 1 => stop, _ => next }",
        fix="Run `zc fix <file.zc>` or `zc fmt` to rewrite to canonical ZC syntax.",
    ),
    ErrorExplanation(
        code="W5205",
        title="Contract degraded to Tier-3 RUNTIME_CHECKED fallback",
        category="Warnings",
        cause="A contract expression could not be statically proved by linear Farkas + Chvátal-Gomory cuts (e.g. non-linear multiplication or unresolved integrality gap) and will be enforced via a checked C11 runtime assertion instead of 0-ns static elision.",
        bad="fn sq(x: i64) -> i64 ensures(result == x * x) { x * x }",
        good="fn inc(x: i64) -> i64 requires(x >= 0) ensures(result > x) { x + 1 }",
        fix="Rewrite with linear arithmetic for 0-ns static proof, or pass `--contracts=check` / `--contracts=strict` explicitly.",
    ),
]


EXPLANATIONS: Dict[str, ErrorExplanation] = {e.code: e for e in _RAW_EXPLANATIONS}


def get_explanation(code: str) -> Optional[ErrorExplanation]:
    """Look up a diagnostic explanation by code (case-insensitive)."""
    key = code.strip().upper()
    return EXPLANATIONS.get(key)


def list_explanations() -> List[ErrorExplanation]:
    """Return all built-in explanations ordered by diagnostic code."""
    return [EXPLANATIONS[k] for k in sorted(EXPLANATIONS.keys())]


def format_explanation_human(exp: ErrorExplanation) -> str:
    """Format a concise human-readable explanation for `zc explain <CODE>`."""
    lines = [
        f"{exp.code}: {exp.title} [{exp.category}]",
        "",
        f"Cause: {exp.cause}",
        "",
        "Bad:",
    ]
    for bl in exp.bad.splitlines():
        lines.append(f"  {bl}")
    lines.append("")
    lines.append("Good:")
    for gl in exp.good.splitlines():
        lines.append(f"  {gl}")
    lines.append("")
    lines.append(f"Fix: {exp.fix}")
    return "\n".join(lines)


def format_explanation_ai(exp: ErrorExplanation) -> str:
    """Format a compact JSON explanation for `zc explain <CODE> --diag=ai`."""
    return json.dumps(exp.to_dict(), separators=(",", ":"), ensure_ascii=False)


def format_explanation_list_human() -> str:
    """Format a compact index of all diagnostic codes for `zc explain --list`."""
    lines: List[str] = []
    for exp in list_explanations():
        lines.append(f"{exp.code}  [{exp.category}] {exp.title}")
    return "\n".join(lines)


def format_explanation_list_ai() -> str:
    """Format a compact JSON index of all diagnostic codes for `zc explain --list --diag=ai`."""
    payload = [
        {"code": e.code, "category": e.category, "title": e.title}
        for e in list_explanations()
    ]
    return json.dumps({"codes": payload}, separators=(",", ":"), ensure_ascii=False)
