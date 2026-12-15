# M2a Explorer 3 Technical Blueprint — Comptime Generics (`F05`), `isize` & Suffixes (`F11`), Module Private Isolation (`F12`), Generic `impl` (`F13`), Static BSS Cap (`F14`)

**Assigned Scope:** Sub-Milestone M2a Partition 3 (`m2a_exp3_generics_modules_mem`)
**Repository Root:** `/home/antigravity/i-Charlys/ZC`
**Mode:** Read-only exploration + live reproducer verification (zero repo modifications; `git status` untouched).

---

## Executive Summary & Cross-Deliverable Matrix

All 5 defects were reproduced live against `zclang/` and audited across `zclang/`, `stdlib/std/` (31 modules), `examples/` (12 files), `projects/` (3 multi-file projects), `compiler_zc/zc1.zc`, `python/test_zclang_e2e.py`, `tests/`, and `benchmarks/zc_vs_c_vs_rust.py`.

| Feature | Root Cause (Exact File & Lines) | Target M2 Files | Error Codes | Critical Repo-Wide Constraints Caught |
|---|---|---|---|---|
| **F05 (`P0-05`)** | `zclang/comptime.py:1995-2000` omits `type_args=expr.type_args` when lowering `StructLitExpr`; `zclang/monomorphize.py:2612-2620` silently drops `type_args` on non-generic structs. | `comptime.py`, `monomorphize.py` | `E2001` | Audit of all 31 `Expr` / 10 `Stmt` / 9 `TopItem` nodes in `_ComptimeLowerer`: only `StructLitExpr` drops `type_args` today; `ImplBlock` in `comptime.py:1538-1547` MUST also forward `target_type_args` once F13 adds it. |
| **F11 (`P0-11`)** | `isize` missing from `parser.py:178-195, 236, 2184, 4471, 4482`, `typecheck.py:236`, `monomorphize.py:1132, 1700`; `usize`/`isize` suffixes rejected by `lexer.py:209-223, 594-601`. | `lexer.py`, `parser.py`, `typesys.py`, `monomorphize.py`, `typecheck.py` | `E1003`, `E2001` | `usize` is ALREADY a 64-bit alias to `u64` (`parser.py:2184`, `cimport.py:503`, `c_lift.py:194`, `test_zclang_e2e.py:3499` asserts `sizeof(...) == 16u64`). Aliasing `isize -> i64` and `usize -> u64` (including suffixes) gives 100% parity with `driver.py:4172`, `cimport.py:510`, Farkas BCE, AARA, and zero macOS/Windows/Linux regressions. |
| **F12 (`P0-12` core)** | `comptime.py:2126-2343` merges all imported modules into a single flat namespace + shared `evaluator.consts`/`comptime_fns`; non-`pub` helpers in two imported modules collide with `E2004`. | `ast.py`, `comptime.py`, `monomorphize.py`, `typecheck.py` | `E2004`, `E2009`, `E2011` | **Two hard invariants caught:** (1) `V35_IMPORT_FILES` (`test_zclang_e2e.py:2495-2554`) and `math_helper.zc` (`test_zc1_v1_bootstrap.py:125-184`) have `0` `pub` items (non-strict legacy modules) — ONLY isolate modules with `is_imported and has_any_pub`; (2) All 7 `zc10_priv_*` negative tests (`test_zclang_e2e.py:7400-7420`) assert **`E2009`** (NOT `E2001`/`E2002`), so `Program.private_symbol_origins` MUST track original private names for `E2009` diagnostics! |
| **F13 (`P0-13`)** | `parser.py:1752-1789` expects `{` immediately after `impl[T] Box`; `monomorphize.py:2045-2102` checks `tname in self.structs` (ignoring `self.generic_structs`). | `ast.py`, `parser.py`, `comptime.py`, `monomorphize.py` | `E1005`, `E2001`, `E2004`, `E2011` | **Two parser traps caught:** (1) `_try_parse_struct_bracket_type_args` (`parser.py:2267-2274`) intentionally returns `None` for single `[T]`/`[64]` — `_parse_impl_block` MUST parse `[...]` directly; (2) `Box[Point].new()` vs `arr[i].method()` MUST NOT misparse `arr[i].field` as `PathExpr`! |
| **F14 (`P0-14` core)** | `typecheck.py` never caps `FixedArrayTy`/`StructTy`/`EnumTy` byte size; `aara_verifier.py:4122-4131, 6355-6357` ignores fixed-array size (`hwm_bytes_const=0 B`); `mem_budget.py` only runs when `--ram-budget`/`#[ram_budget]` is set (`driver.py:2214`). | `typesys.py`, `typecheck.py`, `aara_verifier.py`, `mem_budget.py` | `E5601` (`EXIT_AARA`) | **Two hard invariants caught:** (1) Largest legitimate object in the entire repo is `2 MiB` (`tests/test_stdlib_sort_scan.py:399`); `zc1.zc` max struct is `1.00 MiB` (`3.33 MiB` total). Cap at `256 MiB` single object / `512 MiB` total BSS (well under x86-64 `-mcmodel=small` & Windows PE 2 GiB ceiling); (2) `test_compiler_interconnects.py:97, 286` assert exact `hwm_bytes_const` & `ram_budget.total_bytes` — track `static_bss_bytes` separately on `FnAaraCertificate` so zero double-counting occurs! |

---

## Verified Live Reproducer Outputs (Baseline)

Executed read-only via `python3 -B -c` against `zclang.driver.compile_source(..., check_only=True, dump_analysis=True)`:

```text
F05_explicit_generic_lit: ERROR [('E2001', 'cannot infer type parameter `T` for struct `FixedBuf`; specify `FixedBuf[...]`')]
F05_wrong_arity:          COMPILED OK (rc=0, main_hwm=0)  # BUG: Box[i32, i32] on 1-param struct Box[T] accepted!
F11_isize_and_suffix:     ERROR [('E1003', 'invalid integer literal suffix `isize`')]
F12_two_priv_helpers:     ERROR [('E2004', 'duplicate function definition `helper`')]
F13_generic_impl:         ERROR [('E1005', 'expected `{` to open `impl` block')]
F14_10tb_bss:             COMPILED OK (rc=0, main_hwm=0)  # BUG: 10 TB static BSS compiles with 0 B AARA and SIGSEGVs!
```

---

## Deliverable 1 — F05 (`P0-05`): Preserve `StructLitExpr.type_args` in `comptime.py` + Full AST Audit

### 1.1 Exact Observed Code & Full `_ComptimeLowerer` Audit

- **Bug 1 (`zclang/comptime.py:1995-2000`)**:
  ```python
  if isinstance(expr, StructLitExpr):
      return StructLitExpr(
          name=expr.name,
          fields=tuple((fn, self._lower_expr(fe)) for fn, fe in expr.fields),
          span=expr.span,
      )  # BUG: drops `type_args=expr.type_args` (defaults to `()`)!
  ```
- **Bug 2 (`zclang/monomorphize.py:2612-2620`)**:
  When `expr.name` is a **non-generic** struct (`expr.name not in self.generic_structs`), `_rewrite_expr` reconstructs `StructLitExpr(name=expr.name, fields=tuple(new_fields), span=expr.span)` without checking `if expr.type_args:`, silently ignoring `Point[i32] { x: 1i32 }`!
- **Complete field-by-field audit of EVERY AST node in `zclang/ast.py` vs `_ComptimeLowerer` (`zclang/comptime.py:1524-2124`)**:
  - **TopItems (`comptime.py:1533-1610`)**:
    - `FnDef` (`1623-1637`): all 13 fields preserved (`attrs, name, params, return_type, body, span, is_pub, extern_abi, generic_params, impl_target, is_comptime=False, requires, ensures`).
    - `ImplBlock` (`1538-1547`): currently preserves all 5 fields (`attrs, generic_params, target_name, methods, span`). **MUST add `target_type_args=item.target_type_args` for F13!**
    - `ConstDef` (`1548-1566`): all 6 fields preserved.
    - `TableDef` (`1567-1579`): all 7 fields preserved. (Note: `TableStateDef.invariants`/`TableColumnDef.invariants` aren't lowered for comptime blocks, harmless for M2a.)
    - `PhaseDef` (`1580-1601`): all 10 fields preserved.
    - `StructDef`, `EnumDef`, `FlagsDef`, `ContractDecl`, `ExternBlock`, `OpaqueDef`, `IncrementalViewDef`: passed through untouched at line 1603.
  - **Statements (`comptime.py:1708-1845`)**:
    - `LetStmt` (7/7), `BlockYieldStmt` (3/3), `AssignStmt` (4/4), `WhileStmt` (9/9), `ForEachStmt` (7/7), `ForStmt` (10/10), `ParForStmt` (12/12), `ReturnStmt` (2/2), `ExprStmt` (2/2), `BreakStmt`/`ContinueStmt` (pass-through) — **0 dropped fields**.
  - **Expressions (`comptime.py:1847-2124`)**:
    - `CallExpr` (`1873-1878`): **preserves `turbofish_args=expr.turbofish_args`** (4/4).
    - `Block` (4/4), `IfExpr` (7/7), `MatchExpr` (3/3), `RegionExpr` (2/2), `RawBlockExpr` (2/2), `ParallelExpr` (4/4), `ClosureExpr` (4/4), `BinExpr` (4/4), `ChainedCmpExpr` (3/3), `TernaryExpr` (4/4), `UnaryExpr` (3/3), `TryExpr` (2/2), `IndexExpr` (3/3), `SubSliceExpr` (6/6), `FieldExpr` (3/3), `TupleIndexExpr` (3/3), `CastExpr` (3/3), `VarArrayNewExpr` (3/3), `VarArrayLitExpr` (3/3), `ArrayRepeatExpr` (3/3), `ArrayLitExpr` (2/2), `ArrayFillExpr` (4/4), `RangeExpr` (4/4), `ParReduceExpr` (12/12), `ChanNewExpr` (4/4), `TupleExpr` (2/2), leaf nodes (`SizeofExpr`, `UninitExpr`, `PathExpr`, `BytesLitExpr`, `LitExpr`, `StateTransitionExpr`, `IdentExpr`, `HoleExpr`) — **0 dropped fields**.
    - **`StructLitExpr` (`1995-2000`)**: ONLY node dropping a field (`type_args`)!
- **Monomorphizer chain verification (`zclang/monomorphize.py:2539-2620`, `1578-1675`, `510-529`)**:
  - `monomorphize.py:510-529` (`_subst_expr`): ALREADY preserves and substitutes `expr.type_args` (including `const_subst` for const generic params!).
  - `monomorphize.py:2539-2558`: When `expr.name in self.generic_structs` and `expr.type_args` is non-empty, normalizes `norm_targs` (substituting global const dims via `_subst_global_const_te` and nested generic structs via `_normalize_struct_type_expr`), calls `self._instantiate_generic_struct(expr.name, norm_targs, expr.span)`, which checks `if len(raw_args) != len(gparams)` at line 1587 (`E2001`), checks const > 0 at line 1600 (`E2001`), checks type vs int at line 1608 (`E2001`), verifies contract bounds at line 1626 (`E2011`), and rewrites all field expressions with expected field types from `self.struct_fields[spec_name]`.
  - **One subtle gap in `monomorphize.py:2543-2548`**: if a const generic argument is a `NamedType` naming a top-level `const` (e.g., `const CAP := 64; FixedBuf[u8, CAP] { len: 10 }`), `_subst_global_const_te(NamedType("CAP"))` leaves `NamedType("CAP")` unchanged, and `_instantiate_generic_struct` line 1597 resolves `targ.name in self.const_ints` -> `64`! That ALREADY works!
  - **One missing check in `monomorphize.py:2612-2620`**: non-generic struct with explicit `type_args` (`Point[i32] { x: 1 }`) must raise `E2001`.

### 1.2 Surgical Implementation Blueprint (F05)

1. **`zclang/comptime.py:1995-2000`** (`_ComptimeLowerer._lower_expr`):
   ```python
   if isinstance(expr, StructLitExpr):
       return StructLitExpr(
           name=expr.name,
           fields=tuple((fn, self._lower_expr(fe)) for fn, fe in expr.fields),
           span=expr.span,
           type_args=expr.type_args,
       )
   ```
2. **`zclang/monomorphize.py:2612`** (`_Monomorphizer._rewrite_expr`, non-generic `StructLitExpr` branch):
   ```python
   if expr.type_args:
       raise ZcError.single(
           code="E2001",
           message=f"struct `{expr.name}` is not generic and does not accept type arguments",
           span=expr.span,
       )
   ```

### 1.3 Verification Cases (F05)
- Positive: `struct FixedBuf[T, const N: usize] { len: i64 }; b := FixedBuf[u8, 64] { len: 10 }` -> compiles & executes cleanly under `-O3` & UBSan.
- Positive: `struct FixedBuf[T, const N: usize] { data: T[N], len: i64 }; const CAP := 16; b := FixedBuf[u8, CAP] { data: [0u8; 16], len: 3 }` -> compiles & executes cleanly.
- Positive: Generic struct literal inside a generic function (`fn make[T](v: T) -> Box[T] { Box[T] { val: v } }`) and with `comptime { 2 + 2 }` field values (`FixedBuf[u8, 64] { len: comptime { 4 + 6 } }`).
- Negative (`E2001`): `Box[i32, i32] { v: 1i32 }` on `struct Box[T]` -> rejects with `E2001` (`expects 1 generic argument(s), found 2`).
- Negative (`E2001`): `FixedBuf[64, u8] { len: 1 }` (swapped int/type args) -> rejects with `E2001`.
- Negative (`E2001`): `Point[i32] { x: 1i32 }` on non-generic `struct Point { x: i32 }` -> rejects with `E2001`.

---

## Deliverable 2 — F11 (`P0-11`): Implement `isize` Primitive & `usize`/`isize` Literal Suffixes

### 2.1 Exact Observed Code & Repo-Wide Architecture Analysis

- **How `usize` is currently implemented across `zclang/`**:
  - `zclang/parser.py:193`: `"usize"` in `_CONTEXTUAL_PRIM_TYPE_NAMES`.
  - `zclang/parser.py:236`: `"usize"` in `_is_castable_prim_name`.
  - `zclang/parser.py:2184-2185`: `if tok.lexeme == "usize": return PrimType(name="u64", span=tok.span)`.
  - `zclang/parser.py:4471`: `pname = "u64" if ptok.lexeme == "usize" else ptok.lexeme` (functional cast `usize(x)`).
  - `zclang/parser.py:4482`: `PrimType(name="u64" if ttok.lexeme == "usize" else ttok.lexeme, span=ttok.span)` (`usize[..cap]`).
  - `zclang/monomorphize.py:1132, 1700`: `"usize"` in `_MONO_PRIM_TYPE_NAMES`; `_normalize_struct_type_expr` maps `te.size == "usize"` -> `"u64"` (for 1-arg generic structs like `Box[usize]`).
  - `zclang/typecheck.py:236`: `"usize"` in `_RESERVED_TYPE_NAMES`.
  - `zclang/cimport.py:503, 510`: `("size_t",): "u64"`, `("ptrdiff_t",): "i64"`.
  - `zclang/c_lift.py:194-195`: `"usize": "u64"`, `"isize": "i64"`.
  - `zclang/driver.py:4172-4173`: `"isize": (64, True)`, `"usize": (64, False)`.
  - `zclang/codegen_gpu.py:84-85, 110-111, 307-308, 598-603, 818-846`: already maps `"usize"` and `"isize"` to 64-bit unsigned/signed!
  - `zclang/bridge.py:4476-4532`: already maps `"usize"` and `"isize"` for Java/C#/Go/Rust FFI!
- **Why aliasing `isize -> i64` and `usize -> u64` (instead of distinct `PrimTy("usize")` / `PrimTy("isize")`) is strictly the right design**:
  1. **Zero regressions on existing tests & `sizeof`**: `python/test_zclang_e2e.py:3499-3501, 3615, 9026-9029` assert `sizeof(AutoLayout) != 16u64`. `sizeof(T)` returns `U64_TY` (`typecheck.py:5330`, `monomorphize.py:2647`). If `usize` were a distinct incompatible `PrimTy("usize")`, either `x: usize := sizeof(T)` would fail `E2001` or changing `sizeof` to return `USIZE_TY` would break all 7 existing `sizeof(...) == ...u64` E2E tests!
  2. **Zero regressions on `cimport`, `stdlib`, and `codegen_c11` optimizations**: `cimport.py:503,510` maps `size_t -> u64` and `ptrdiff_t -> i64`; `codegen_c11.py` has 30+ `== I64_TY` / `== U64_TY` fast paths (Farkas BCE `irange`, loop unrolling, induction variable narrowing, closure fast path, `INT64_C`/`UINT64_C`). Aliasing keeps every single optimization active automatically!
  3. **macOS ARM64 / Linux / Windows ABI safety**: `extern "C"` shims in `csrc/zclang_std_shim.c` all use `int64_t`/`uint64_t` (`PROJECT.md:98`). (Note: C stdlib functions like `strlen` use `cimport "<string.h>"`, never hand-redeclared `extern "C"` prototypes after `#include <string.h>`, as fixed in commit `0433c8f`.)
  4. **Zero `.zc` variable collisions**: repo-wide grep across `stdlib/`, `examples/`, `projects/`, `compiler_zc/zc1.zc`, `tests/`, `python/` confirmed `0` `.zc` variables or functions named `isize`. (`compiler_zc/zc1.zc:797, 800, 1434, 1437, 3185-3186` are `zc1`'s own parser/emitter strings.)
  5. **Strict signed/unsigned separation preserved**: `1usize` (`u64`) and `1isize` (`i64`) remain strictly distinct from each other and from `i32`/`u32` — `1isize + 1usize`, `x: isize := 1usize`, `x: usize := -1`, `-1usize`, and `9223372036854775808isize` all cleanly reject with `E2001`!

### 2.2 Surgical Implementation Blueprint (F11)

1. **`zclang/lexer.py`**:
   - `_is_valid_int_suffix(suffix: str)` (`lines 209-218`):
     ```python
     def _is_valid_int_suffix(suffix: str) -> bool:
         if suffix in ("usize", "isize"):
             return True
         if len(suffix) < 2 or len(suffix) > 3:
             return False
         ...
     ```
   - `_VALID_INT_SUFFIXES` (`lines 221-223`): add `{"usize", "isize"}`.
   - Hint at `line 600`: update to ``"valid integer suffixes are `u1`..`u64`, `i1`..`i64`, `usize`, and `isize`"``.
2. **`zclang/parser.py`**:
   - Add helper right after `_is_castable_prim_name` (`line 237`):
     ```python
     def _normalize_prim_name(name: str) -> str:
         if name == "usize":
             return "u64"
         if name == "isize":
             return "i64"
         return name

     def _normalize_int_suffix(suffix: Optional[str]) -> Optional[str]:
         if suffix == "usize":
             return "u64"
         if suffix == "isize":
             return "i64"
         return suffix
     ```
   - `_CONTEXTUAL_PRIM_TYPE_NAMES` (`line 193`): add `"isize"` next to `"usize"`.
   - `_is_castable_prim_name` (`line 236`): `return name in ("f32", "f64", "bool", "usize", "isize") or parse_int_prim_name(name) is not None`.
   - `_parse_atom_type` (`lines 2184-2187`):
     ```python
     if _is_prim_type_ident_name(tok.lexeme):
         return PrimType(name=_normalize_prim_name(tok.lexeme), span=tok.span)
     ```
   - `_parse_int_lit_pat` (`lines 3257, 3267`): `suffix=_normalize_int_suffix(tok.int_suffix)` and `suffix=_normalize_int_suffix(int_tok.int_suffix)`.
   - `_parse_primary_expr` `INT_LIT` (`line 4280`): `suffix=_normalize_int_suffix(tok.int_suffix)`.
   - `_parse_primary_expr` functional cast (`line 4471`): `pname = _normalize_prim_name(ptok.lexeme)`.
   - `_parse_primary_expr` `T[..cap]` (`line 4482`): `PrimType(name=_normalize_prim_name(ttok.lexeme), span=ttok.span)`.
3. **`zclang/typesys.py`**:
   - Defensive alias handling in `resolve_type_expr` (`lines 1486-1494`):
     ```python
     if isinstance(texpr, PrimType):
         if texpr.name == "usize":
             return U64_TY
         if texpr.name == "isize":
             return I64_TY
         ...
     ```
4. **`zclang/monomorphize.py`**:
   - `_MONO_PRIM_TYPE_NAMES` (`line 1132`): add `"isize"` next to `"usize"`.
   - `_normalize_struct_type_expr` (`line 1700`):
     ```python
     name=("u64" if te.size == "usize" else ("i64" if te.size == "isize" else te.size)),
     ```
5. **`zclang/typecheck.py`**:
   - `_RESERVED_TYPE_NAMES` (`line 236`): add `"isize"` next to `"usize"`.

### 2.3 Verification Cases (F11)
- Positive: `1usize`, `0xFFusize`, `0b1010usize`, `0o77usize`, `1_000usize`, `18446744073709551615usize` (`UINT64_MAX`), `1isize`, `-1isize`, `-9223372036854775808isize` (`INT64_MIN`).
- Positive: `x: isize := -42isize`, `y: usize := 10usize`, `isize(y)`, `usize(42)`, `y as isize`, `x as usize`, `sz: usize := sizeof(isize)` (`== 8usize`), `a[1usize]`, `a[1isize]`, `const K: isize := -5isize`, `comptime { 1isize + 2isize }`, `switch x { -1isize => 1, 0isize..10isize => 2, _ => 3 }`, `Box[isize]`, `const isize[]`, `isize[4]`, `isize[..8]`, `extern "C" { fn f(n: usize, off: isize) -> isize }`.
- Negative: `-1usize` (`E2001`), `1isize + 1usize` (`E2001`), `9223372036854775808isize` (`E2001` range overflow), `struct isize { x: i64 }` (`E2004`).

---

## Deliverable 3 — F12 (`P0-12` Core Half): Isolate Non-`pub` Module-Private Symbols Across Imported Modules

### 3.1 Exact Observed Code & Critical Repo Invariants

- **Where flattening currently happens (`zclang/comptime.py:2126-2343`)**:
  - `expand_imports_cimports_and_comptime` recursively parses every `ImportDecl` at line 2229, runs `_process_items` directly into a single flat `merged: List[TopItem]` list, and shares ONE `evaluator.consts` and ONE `evaluator.comptime_fns` dict across all modules.
  - Consequently:
    1. Two imported modules `a.zc` and `b.zc` defining private `fn helper()` collide with `E2004` in `monomorphize.py:2038` / `typecheck.py:1994`.
    2. Two imported modules defining private `const K`, `struct S`, `enum E`, `flags F`, `comptime fn ct()` collide with `E2004` — and for `const K` / `comptime fn ct()`, module `b.zc` **silently overwrites** module `a.zc`'s value in `evaluator.consts` / `evaluator.comptime_fns` BEFORE `_ComptimeLowerer` lowers `a.zc`!
- **Repo-wide visibility audit (ALL 31 `stdlib/std/*.zc`, 12 `examples/`, 3 `projects/`, `tests/`, `python/`)**:
  - **All 31 `stdlib/std/*.zc`** modules have `pub > 0` (`std/json.zc` has 8 private helpers, `std/sort.zc` has 34 private helpers/consts, `std/fmt.zc` has 1, `std/delta_state.zc` has 1; 0 cross-module calls to private items).
  - **All 4 library modules in `projects/`** (`c7_shannon.zc`, `perron_graphon.zc`, `protocol.zc`, `bucket_dedup.zc`, `lean_scanner.zc`) have `pub > 0` and 0 cross-module private calls.
  - **Legacy opt-in rule MUST be preserved**:
    - `python/test_zclang_e2e.py:2495-2554` (`V35_IMPORT_FILES`: `common/types.zc`, `codec/enc.zc`, `fec/xor_fec.zc`) and `tests/test_zc1_v1_bootstrap.py:125-184` (`math_helper.zc`) have **`0` `pub` items** and export all items to importers (matching `_strict_pub_modules` in `typecheck.py:1397-1410` and `monomorphize.py:1808-1823`).
    - Therefore, ONLY isolate non-`pub` items in **imported modules that opt into `pub` visibility** (`is_imported and has_any_pub`).
  - **ALL 7 `E2009` negative visibility tests (`python/test_zclang_e2e.py:7400-7420`) MUST KEEP EMITTING `E2009` (exit 3)**:
    - `zc10_priv_fn_direct` (`secret_helper(b)`) -> `E2009`
    - `zc10_priv_fn_ufcs` (`b.secret_helper()`) -> `E2009`
    - `zc10_priv_field_read` (`b.secret`) -> `E2009`
    - `zc10_priv_struct_ctor` (`PrivBox { v: 1 }`) -> `E2009`
    - `zc10_priv_enum_ctor` (`PrivKind.A`) -> `E2009`
    - `zc10_priv_const_array_dim` (`a: u8[PRIV_DIM] := [0u8; 8]`) -> `E2009`
    - `zc10_priv_const_repeat` (`a := [0u8; PRIV_DIM]`) -> `E2009`
    - **CRITICAL TRAP AVOIDED:** If private items are simply renamed without recording their original names, external callers attempting to access `secret_helper` / `PrivBox` / `PrivKind` / `PRIV_DIM` would receive `E2001` ("unknown symbol/type") instead of `E2009`, breaking ALL 7 E2E tests!

### 3.2 Surgical Implementation Blueprint (F12 — Designed to Plug Directly Into M2b1 F17)

1. **`zclang/ast.py:68-76`** (`Program`):
   Add a frozen-dataclass-safe metadata tuple (default `()` so zero callers break):
   ```python
   @dataclass(frozen=True)
   class Program(AstNode):
       items: Tuple[TopItem, ...]
       span: SourceSpan
       cimport_headers: Tuple[str, ...] = ()
       csource_files: Tuple[str, ...] = ()
       link_libs: Tuple[str, ...] = ()
       # Tuple of (orig_name, mangled_name, kind, def_file) for isolated module-private symbols
       private_symbol_origins: Tuple[Tuple[str, str, str, str], ...] = ()
   ```
   *(Note: M2b1 F17 `import "std/fs" as fs` will reuse the exact same `_ModuleSymbolRenamer` helper below for aliased module symbols!)*

2. **`zclang/comptime.py`** — Add scope-aware `_ModuleSymbolRenamer` and invoke it per imported module BEFORE `_process_items`:
   - **Helper signature:**
     ```python
     def _isolate_module_private_items(
         items: Tuple[TopItem, ...],
         mod_id: int,
         def_file: str,
     ) -> Tuple[Tuple[TopItem, ...], List[Tuple[str, str, str, str]]]:
     ```
   - **Step A (`has_any_pub` check — recursive through `ComptimeIfTop`)**:
     Return `(items, [])` immediately if the module has NO `pub` top-level item (and no `StructDef` with any `pub` field).
   - **Step B (Collect private declaration tables — recursive through `ComptimeIfTop`)**:
     Assign prefix `prefix = f"zcm{mod_id}__"` (starts with `z` — avoids C11 §7.1.3 leading `__` / `_[A-Z]` reserved identifiers!).
     Categorize every non-`pub` item in `items` (skipping `ExternBlock`, any `FnDef` with `extern_abi is not None`, any `StructDef`/`OpaqueDef` with `cimport_header is not None`, and `fn main`):
     - `type_renames: Dict[str, str]` for private `StructDef`, `EnumDef`, `FlagsDef`, `OpaqueDef`, `ContractDecl` (recording kind `"struct"` / `"enum"` / `"flags"` / `"opaque"` / `"contract"`).
     - `const_renames: Dict[str, str]` for private `ConstDef` (kind `"constant"`).
     - `fn_renames: Dict[str, str]` for private `FnDef` (including `is_comptime=True`! kind `"function"`).
     - `table_renames: Dict[str, str]` for private `TableDef`, `IncrementalViewDef`, `PhaseDef` (kind `"table"` / `"view"` / `"phase"`).
     - Record `(orig_name, mangled_name, kind, def_file)` in `origins`.
     *(Note: If the SAME module defines multiple UFCS overloads of a private `fn foo(x: i64)` and `fn foo(x: f64)`, BOTH map to the SAME `zcm{mod_id}__foo`, so `monomorphize.py:2000-2036` still groups and lowers them as UFCS overloads!)*
   - **Step C (Scope-aware AST rewrite of THIS module's `items` ONLY)**:
     - Track `shadowed_vals: Set[str]` (function params, `LetStmt` binds, `ForStmt.var`, `ForEachStmt.var`, `ParForStmt.var`, `ParReduceExpr.var`, `CondInit` decls, `ClosureExpr.params`, `MatchArm` pattern vars) AND `shadowed_types: Set[str]` (generic type/const params in scope on `StructDef`/`FnDef`/`ImplBlock`/`ContractDecl`).
     - Rename declarations: `FnDef.name`, `ConstDef.name`, `StructDef.name`, `EnumDef.name`, `FlagsDef.name`, `OpaqueDef.name`, `ContractDecl.name`, `TableDef.name`, `IncrementalViewDef.name`, `PhaseDef.name`, `ImplBlock.target_name` (and `m.impl_target` on methods inside `ImplBlock`, NOT `m.name`!).
     - Rename references inside `TypeExpr`:
       - `NamedType(name, type_args)`: if `name not in shadowed_types`: rename if in `type_renames` (or if in `const_renames` when used as a const generic arg inside `type_args`!); recursively rewrite `type_args`.
       - `FixedArrayType.size`, `VarArrayType.cap`, `ChanType.cap`: if `isinstance(dim, str)` and `dim not in shadowed_types` and `dim in const_renames`: replace with `const_renames[dim]`.
       - `GenericParam.bounds`: rename any private contract bound in `type_renames`.
     - Rename references inside `Expr` / `Stmt` / `Pattern`:
       - `IdentExpr(name)`: if `name not in shadowed_vals`: check `const_renames` / `fn_renames` / `table_renames` / `type_renames` (e.g., `PrivFlags`, `PrivEnum`, `PrivStruct` as receiver of `.member`).
       - `StructLitExpr(name, fields, type_args)`: rename `name` if in `type_renames`; rewrite `type_args` & `fields`.
       - `PathExpr(qualifier, member, type_args)`: rename `qualifier` if in `type_renames`; rewrite `type_args`.
       - `CtorPat(enum_name, ctor_name, args)`: rename `enum_name` if in `type_renames`; rewrite `args`.
       - `ArrayRepeatExpr(value, count)`: if `isinstance(count, str)` and `count not in shadowed_types` and `count in const_renames`: replace `count`.
       - `FieldExpr(target, field)`: rewrite `target`, **NEVER blindly rename `field`** (avoids corrupting struct fields or `impl` methods of the same name!). Same-module UFCS calls `b.secret_helper()` are resolved safely via `private_by_file` in `monomorphize.py` and `typecheck.py`!
       - Recurse through `ComptimeIfTop`, `ComptimeIfExpr`, `ComptimeBlockExpr`, `FnDef.requires`, `FnDef.ensures`, `WhileStmt`/`ForStmt`/`ForEachStmt` `invariants`/`decreases`, `EnumDef` variant discriminants, `FlagsDef` member values, `TableDef` capacity/invariants, `PhaseDef` reads/writes/transitions/body, `IncrementalViewDef` sources/exprs.
   - **Call site in `expand_imports_cimports_and_comptime` (`comptime.py:2229-2240`)**:
     ```python
     imp_prog = parse_source(imp_src, filename=str(target_path))
     imp_items, mod_origins = _isolate_module_private_items(
         imp_prog.items, next_mod_id, str(target_path)
     )
     if mod_origins:
         next_mod_id += 1
         all_private_origins.extend(mod_origins)
     ...
     _process_items(imp_items, target_path.parent, child_own, child_imp)
     ```
     And pass `private_symbol_origins=tuple(all_private_origins)` to `lowerer.lower_program(...)` -> `Program(...)` (`comptime.py:1604, 2335`).

3. **`zclang/monomorphize.py`**:
   - Forward `private_symbol_origins=self.prog.private_symbol_origins` at `monomorphize.py:2225-2231`.
   - Build in `__init__` (`line 1195`):
     ```python
     self._private_by_file: Dict[Tuple[str, str], str] = {}
     self._private_orig_index: Dict[str, Tuple[str, str]] = {}
     for orig_n, mangled_n, kind, def_f in prog.private_symbol_origins:
         self._private_by_file[(def_f, orig_n)] = mangled_n
         self._private_orig_index.setdefault(orig_n, (kind, def_f))
     ```
   - Add helper `_check_private_orig_access(self, name: str, use_span: SourceSpan, *, allowed_kinds: Optional[Set[str]] = None) -> None`:
     If `name in self._private_orig_index`: `kind, def_file = self._private_orig_index[name]`; if `(allowed_kinds is None or kind in allowed_kinds)` and `use_span.file != def_file`: raise `ZcError.single(code="E2009", message=f"{kind} `{name}` is private to module `{def_file}`", span=use_span, hint=f"prefix `{name}` with `pub` in `{def_file}` to export it across modules")`.
   - Wire in 4 exact spots in `monomorphize.py`:
     1. `_check_const_visibility` (`line 1202`): if `cdef is None`: call `self._check_private_orig_access(name, use_span, allowed_kinds={"constant"})`. Also call `_check_const_visibility` in `_subst_global_const_te` when a `FixedArrayType.size` / `VarArrayType.cap` / `ChanType.cap` `str` is NOT in `self.const_ints` (and NOT a generic param), and in `ArrayRepeatExpr` (`line 2916`) when `cnt` is `str` and not in `self.const_ints`!
     2. Same-file UFCS lookup in `_rewrite_call_expr` (`around line 3330`, where `callee` is `FieldExpr` and UFCS lookup searches `self.ufcs_overloads` / `self.concrete_fns` / `self.generic_fns`): if `callee.field` not found locally/globally, check `priv_mangled = self._private_by_file.get((callee.span.file, callee.field))` and dispatch to `priv_mangled`!
     3. Contract bound satisfaction (`line 1497`): when `cand_node is None`, if `cm.name in self._private_orig_index` (`kind == "function"`), raise `E2011` with the private-function message matching lines 1525-1533!
     4. Generic struct / type lookup when `NamedType` / `StructLitExpr` references an unknown name: let `typecheck.py` emit `E2009` (or check `_check_private_orig_access` before raising `E2001` on unknown const/type).

4. **`zclang/typecheck.py`**:
   - Build `self._private_by_file` and `self._private_orig_index` from `self.prog.private_symbol_origins` in `__init__` (`line 915`).
   - Add `_check_private_orig_access(name, use_span, allowed_kinds=...)` raising `E2009`.
   - Wire into 7 exact lookup-failure sites (right before raising `E2001`/`E2002`):
     1. `_resolve_te` (`NamedType` not in `enums`/`structs`/`flags`/`opaques`, and `FixedArrayType` unresolved `str` dim) -> `_check_private_orig_access(...)` -> `E2009`.
     2. `IdentExpr` (`line 4782`, before `_raise_unknown_symbol`) -> `_check_private_orig_access(expr.name, expr.span)`.
     3. `IdentExpr` bare 0-ary enum variant lookup (`lines 4748-4769`): skip private enums from other modules (`einfo.ast_node.span.file != expr.span.file and einfo.ast_node.span.file in self._strict_pub_modules and not einfo.is_pub`) so two modules defining private `enum Kind { A, B }` never collide as "ambiguous enum variant `A`"! If `matches` is empty and a hidden private enum matched, raise `E2009`!
     4. `StructLitExpr` (`line 5351`, when `expr.name not in self.structs`) -> `_check_private_orig_access(expr.name, expr.span, allowed_kinds={"struct"})`.
     5. `PathExpr` (`line 4789`, when `expr.qualifier` not found) and `FieldExpr` (`line 4990`, when `target` is `IdentExpr` not found as local/enum/flags/table) -> `_check_private_orig_access(qualifier, expr.span)`.
     6. `CallExpr` (`direct call` when `callee.name` not found, AND `UFCS call` `recv.field(...)` when field/method/global fn not found):
        - First check same-file UFCS: `priv_mangled = self._private_by_file.get((callee.span.file, callee.field))`; if present in `self.fns`, resolve to `priv_mangled`!
        - Else check cross-file `_check_private_orig_access(name, callee.span, allowed_kinds={"function"})` -> `E2009`!
     7. `CtorPat` (`switch` pattern when `enum_name` not found) and `ArrayRepeatExpr` (unresolved `str` count) -> `_check_private_orig_access(...)` -> `E2009`.

### 3.3 Verification Cases (F12)
- Positive: `main.zc` imports `a.zc` and `b.zc` where BOTH define private `fn helper() -> i64`, private `const K`, private `struct S`, private `enum Kind { A, B }`, private `flags F: u8 { X }`, private `comptime fn ct() -> i64`, AND `main.zc` ALSO defines its own `fn helper() -> i64` -> compiles & returns exact sum of all 3!
- Positive: `a.zc` and `b.zc` each define private UFCS `fn tag(x: i64) -> i64` and call `v.tag()` internally -> zero collision!
- Positive: Legacy `V35_IMPORT_FILES` (`test_zclang_e2e.py:2495`) and `tests/test_zc1_v1_bootstrap.py` (`math_helper.zc`) pass 100% unchanged.
- Negative (`E2009`): All 7 `zc10_priv_*` cases in `test_zclang_e2e.py:7400-7420` emit `E2009` (exit 3).
- Negative (`E2009`): Importing BOTH `a.zc` and `b.zc` (each with private `fn helper()`) and calling `helper()` directly from `main.zc` (which does NOT define `helper`) emits `E2009`!

---

## Deliverable 4 — F13 (`P0-13`): Generic `impl[T] Box[T] { ... }` Blocks

### 4.1 Exact Observed Code & Edge-Case Analysis

- **`zclang/ast.py:308-316`**: `ImplBlock` has `generic_params` and `target_name: str`, but NO `target_type_args`.
- **`zclang/ast.py:1121-1126`**: `PathExpr` has `qualifier: str` and `member: str`, but NO `type_args` (needed for `Box[i64].new(...)` / `FixedBuf[u8, 64].empty()`).
- **`zclang/parser.py:1752-1789`** (`_parse_impl_block`):
  - Line 1756 reads `target_tok` and line 1757 immediately requires `{` (`E1005` on `impl[T] Box[T]`).
  - **TRAP CAUGHT (`parser.py:2254-2274`)**: `_try_parse_struct_bracket_type_args()` returns `None` for single `[IDENT]` (`[T]`) and `[INT]` (`[64]`). `_parse_impl_block` MUST parse `[...]` directly (no fixed-array ambiguity after `impl Target`!).
  - Lines `1867-1948` (`_parse_param`): `self` / `&self` / `mut self` / `const self` builds `NamedType(name=impl_target, span=...)` with empty `type_args=()`. Must forward `impl_target_type_args` into `self_ty = NamedType(name=impl_target, span=..., type_args=impl_target_type_args)`.
- **`zclang/comptime.py:1538-1547`**: Must preserve `target_type_args=item.target_type_args` on `ImplBlock`.
- **`zclang/monomorphize.py`**:
  - Line 2049 checks `if tname not in self.structs and tname not in self.enums` — rejects every generic struct in `self.generic_structs` with `E2001`!
  - Line 507 (`_subst_expr` on `PathExpr`): must also substitute `expr.type_args` and preserve it.
  - Line 3197-3285 (`_rewrite_call_expr`): handles concrete `self.methods[(tname, mname)]` only; never consults `self._struct_spec_origins[recv_ty.name]` to dispatch generic `impl` methods on specialized structs like `Box__i64` or `FixedBuf__u8_64`!
  - Line 1481-1486 (`_verify_contract_bounds`): checks `self.methods.get((concrete_ty.name, cm.name))` only; should also check `self.generic_methods` for specialized generic structs!

### 4.2 Surgical Implementation Blueprint (F13)

1. **`zclang/ast.py`**:
   - `ImplBlock` (`line 308`): add `target_type_args: Tuple[Union[TypeExpr, int], ...] = ()`.
   - `PathExpr` (`line 1121`): add `type_args: Tuple[Union[TypeExpr, int], ...] = ()`.

2. **`zclang/parser.py`**:
   - **`_parse_impl_block` (`lines 1752-1789`)**:
     After `target_tok`, parse optional `[arg1, arg2, ...]` directly (accepting positive unsuffixed `INT_LIT` or `self._parse_type()`, rejecting empty `[]`) or legacy `<...>` via `_try_parse_angle_type_args()`.
     Pass `impl_target=target_tok.lexeme, impl_target_type_args=target_type_args` into `_parse_fn_def` -> `_parse_param_list` -> `_parse_param`.
   - **`_parse_param` (`lines 1912, 1938`)**:
     Build `self_ty = NamedType(name=impl_target, span=..., type_args=impl_target_type_args)`.
   - **`_parse_postfix_expr` (`lines 3980-4001`)** — **Safe disambiguation for static associated calls `Box[i64].new(10)` & `FixedBuf[u8, 64].empty()` without breaking `arr[i].field` / `arr[i].method()`**:
     Add speculative helper `_try_parse_generic_type_path_args(self) -> Optional[Tuple[Tuple[Union[TypeExpr, int], ...], Token]]`:
     - Only triggered when `isinstance(expr, IdentExpr)` and `self._at(TokenKind.LBRACKET)`.
     - Speculatively parses `[arg1, arg2, ...]` (positive unsuffixed `INT_LIT` or `_parse_type()`), then requires `.IDENT(` (or `::IDENT(`) immediately after `]`.
     - **Disambiguation rule (ZERO false positives on `arr[i].method()` / `arr[0].method()`):** succeed in the parser ONLY if `len(args) >= 2` OR the single arg is NOT a bare `int` and NOT a bare non-primitive `NamedType(type_args=())` (i.e., `PrimType`, `SliceType`, `PtrType`, `OptionType`, `ResultType`, `TupleType`, `FnType`, `NamedType` with `type_args`, `FixedArrayType`, etc.).
     - When it succeeds, emit `PathExpr(qualifier=expr.name, member=member_tok.lexeme, span=..., type_args=tuple(args))` (so the next loop iteration parses `(call_args)` into `CallExpr(callee=PathExpr(...), args=...)`).
     - For single-arg user-struct/const cases like `Box[Point].new(p)` or `Fixed[64].empty()`, they parse cleanly as `CallExpr(FieldExpr(IndexExpr(IdentExpr("Box"), IdentExpr("Point")), "new"), (p,))` — and `monomorphize.py` resolves them when `Box in self.generic_structs` and `Box` is NOT a local variable!

3. **`zclang/comptime.py:1538-1547`**:
   - Forward `target_type_args=item.target_type_args` when reconstructing `ImplBlock`.

4. **`zclang/monomorphize.py`**:
   - Add `_GenericImplMethodEntry`:
     ```python
     @dataclass(frozen=True)
     class _GenericImplMethodEntry:
         struct_name: str
         method_name: str
         fdef: FnDef
         impl_gparams: Tuple[GenericParam, ...]
         method_gparams: Tuple[GenericParam, ...]
         target_type_args: Tuple[Union[TypeExpr, int], ...]
         has_self: bool
         is_mut_self: bool
     ```
     and `self.generic_methods: Dict[Tuple[str, str], _GenericImplMethodEntry] = {}` in `_Monomorphizer.__init__`.
   - **Update `_subst_expr` (`line 507`)** for `PathExpr`: substitute `expr.type_args` (mapping `const_subst` & `_subst_type_expr`) and preserve `type_args=tuple(new_targs)`.
   - **Update Pass 2 (`lines 2043-2102`)** to handle all 4 `ImplBlock` forms:
     1. **Non-generic target with `target_type_args`**: if `tname not in self.generic_structs` and `item.target_type_args` -> raise `E2001: type '{tname}' is not generic`.
     2. **Concrete `impl` on non-generic struct/enum (`impl Point` / `impl[T] Point`)**: unchanged!
     3. **Concrete specialized `impl` on generic struct (`impl Box[i64]`)** (`tname in self.generic_structs and not item.generic_params`):
        - Require `item.target_type_args` matching `len(gs.generic_params)` (else `E2001`).
        - Normalize `norm_targs` and instantiate `spec_name = self._instantiate_generic_struct(tname, norm_targs, item.span)`.
        - Rewrite each method's `self` param type to `NamedType(spec_name)` and register in `self.methods[(spec_name, m.name)]` with `self_target=spec_name`!
     4. **Generic `impl` on generic struct (`impl[T] Box[T]`, `impl[T, const N: usize] FixedBuf[T, N]`, `impl[T: Add] Box[T]`, or shorthand `impl[T] Box`)** (`tname in self.generic_structs and item.generic_params`):
        - If `not item.target_type_args` (shorthand `impl[T] Box`): if `len(item.generic_params) == len(gs.generic_params)` and const-flags match, synthesize `eff_targs = tuple(NamedType(gp.name, gp.span) for gp in item.generic_params)` and update `self` param's `type_expr` to `NamedType(tname, p.type_expr.span, type_args=eff_targs)`; else raise `E2001`.
        - Else validate `len(item.target_type_args) == len(gs.generic_params)` (else `E2001`).
        - Validate no duplicate method `(tname, m.name)` in `self.generic_methods`, no duplicate generic param across `item.generic_params + m.generic_params` (`E2004`), and valid contract bounds via `self._validate_generic_param_bounds(all_gparams, f"{tname}.{m.name}")`.
        - Store `_GenericImplMethodEntry` in `self.generic_methods[(tname, m.name)]`.
   - **Add helper `_instantiate_generic_impl_method(...)`** (used by instance calls, static associated calls, UFCS calls, and contract checks):
     - Binds `impl_gparams` by unifying `gentry.target_type_args` against concrete `orig_args` (or explicit `PathExpr.type_args`, or `arg_tys`/`expected` for `Box.new(10)`).
     - Resolves `spec_struct = self._instantiate_generic_struct(gentry.struct_name, resolved_struct_args, call_span)` so `self_target = spec_struct`!
     - Rewrites call args with substituted expected param types.
     - Delegates to `_instantiate_generic(..., template_id=f"gimpl:{gentry.struct_name}::{gentry.method_name}", fdef=gentry.fdef, gparams=gentry.impl_gparams + gentry.method_gparams, self_target=spec_struct, turbofish_args=prebound_impl_targs + method_turbofish, ...)` — automatically inheriting recursion guards (`E2008`), deduplication cache, contract bound verification (`E2011` on `impl[T: Add] Box[T]`!), `Self` substitution, and `_normalize_struct_type_expr`!
   - **Wire dispatch in 5 spots in `monomorphize.py`**:
     1. **Instance method call `b.get()` / `b.set(42)` / `b.pair[f64](3.14)` (`lines 3221-3285`)**: after checking `self.methods.get((recv_ty.name, callee.field))`, check if `recv_ty.name in self._struct_spec_origins`: extract `(orig_struct, orig_args)` and look up `self.generic_methods.get((orig_struct, callee.field))`.
     2. **Static associated call `Box[i64].new(10)` / `FixedBuf[u8, 64].empty()` (`line 3066`, `PathExpr`)**: check `(callee.qualifier, callee.member) in self.generic_methods`.
     3. **Single-arg static associated call `Box[Point].new(p)` / `Fixed[64].empty()` (`line 3147`, `FieldExpr` whose target is `IndexExpr(IdentExpr(q), idx)`)**: when `q in self.generic_structs` and `self._lookup_env(env, q) is None` and `(q, callee.field) in self.generic_methods`: convert `idx` (`IdentExpr` -> `NamedType`, `LitExpr("int")` -> `int`) into `PathExpr(q, callee.field, type_args=(targ,))` and dispatch!
     4. **Inferred static associated call `Box.new(10)` and `Self.helper(...)` inside a generic `impl` (`line 3197`)**:
        - If `callee.target.name in self.generic_structs` and `(callee.target.name, callee.field) in self.generic_methods`: delegate to `PathExpr(callee.target.name, callee.field, type_args=())`.
        - If `callee.target.name in self._struct_spec_origins` (from `Self` substitution -> `Box__i64.helper(...)`) and `(orig_struct, callee.field) in self.generic_methods`: dispatch with `orig_args` prebound!
     5. **Free UFCS call `get(b)` (`line 3506`)** and **contract bound satisfaction (`line 1481`)**: also consult `self._struct_spec_origins` + `self.generic_methods`!

### 4.3 Verification Cases (F13)
- Positive: `struct Box[T] { val: T }; impl[T] Box[T] { fn get(&self) -> T { self.val } fn set(&self, v: T) { self.val = v } fn take(self) -> T { self.val } fn peek(const self) -> T { self.val } fn new(v: T) -> Self { Self { val: v } } }` — test with `Box[i64]`, `Box[f64]`, `Box[Point]`, `Box[i64].new(10)`, `Box[Point].new(p)`, `Box.new(10)`, `b.set(42)`, `b.get()`, `b.peek()`, `b.take()`.
- Positive: `struct FixedBuf[T, const N: usize] { data: T[N], len: i64 }; impl[T, const N: usize] FixedBuf[T, N] { fn cap(&self) -> usize { N } fn push_at(&self, i: i64, v: T) { self.data[i] = v } fn empty() -> FixedBuf[T, N] { ... } }` — test `FixedBuf[u8, 64]`, `FixedBuf[i64, 16]`.
- Positive: Shorthand `impl[T] Box { ... }`, concrete specialized `impl Box[i64] { fn double(&self) -> i64 { self.val * 2 } }`, method-level generic `impl[T] Box[T] { fn pair[U](&self, u: U) -> (T, U) { (self.val, u) } }`, method calling `self.other()` and `Self.new(...)`.
- Positive: Contract-bounded `impl[T: Add] Box[T] { fn add_val(&self, x: T) -> T { add(self.val, x) } }` passes for `Box[i64]` (when `add(i64, i64)` exists) and rejects `Box[NoAdd]` with **`E2011`**.
- Regression guard: `arr[i].field`, `arr[0].field`, `arr[i].method()` on fixed arrays and slices of structs continue to work 100%!

---

## Deliverable 5 — F14 (`P0-14` Core Half): Reject Absurd Huge Static BSS Allocations at Compile Time

### 5.1 Root-Cause Trace & Repo-Wide Maximum Size Audit

- **Why `a := [0u8; 9999999999999]` currently reports `hwm_const=0 B` and SIGSEGVs**:
  1. `zclang/typecheck.py:4263-4271, 5177-5191` (`ArrayRepeatExpr`) and `zclang/typesys.py:1518-1535` (`FixedArrayType`) perform ZERO upper-bound check on `elem_size * count`.
  2. `zclang/aara_verifier.py:4122-4131` (`_walk_stmt` on `LetStmt`) and `6355-6357` (`_walk_expr` on `ArrayRepeatExpr`) return `_SymTrace.empty()` (`0 B`) for fixed arrays — reporting `hwm_bytes_const = 0 B` even for a 10 TB `.bss` allocation!
  3. `zclang/driver.py:2214`: `analyze_program_mem_budget(...)` ONLY runs when `--ram-budget` or `#[ram_budget(...)]` is present! (And M2 does NOT own `driver.py` — M3 owns `driver.py`.)
  4. `zclang/codegen_c11.py:6911-6914`: promotes `total_bytes >= 4096` to `static _Alignas(128) Zc_ARR_P_u8_9999999999999 zv_a;` + `memset(...)` -> 10 TB `.bss` -> instant `SIGSEGV` (`rc=-11`)! Worse, inside recursive/`par for` functions (`codegen_c11.py:6928`), `(uint32_t)sizeof(c_ty)` silently truncates >4 GiB sizes!
- **Repo-wide audit of largest legitimate static allocations**:
  - Largest single array across ALL of `stdlib/`, `examples/`, `projects/`, `compiler_zc/`, `tests/`, `python/`, `benchmarks/`:
    - `tests/test_stdlib_sort_scan.py:399`: `buf := [0u8; 2097152]` (**2.00 MiB**)
    - `tests/test_stdlib_sort_scan.py:257` & `tests/test_perf_soundness.py:312`: `[0i64; 200000]` (**1.60 MiB**)
    - `compiler_zc/zc1.zc`: max single struct `LexBuf` = **1.00 MiB** (`1,048,600 B`), sum of all large bindings = **3.33 MiB** (`3,489,096 B`)
    - `projects/zc_stream_unify/src/main.zc`: max single array = **1.00 MiB**, sum of all large bindings = **3.29 MiB**
    - `projects/math_cert_hunter/src/main.zc`: max struct = **0.10 MiB**
    - `benchmarks/zc_vs_c_vs_rust.py`: max ZC static array = **64 KiB** (`65,536 B`)
  - **Platform hard ceiling**: x86-64 Linux `-mcmodel=small` and Windows PE/COFF cap total `.data` + `.bss` at **2 GiB** (`2,147,483,648 B`).
  - **Chosen exact defaults**:
    - `MAX_STATIC_OBJECT_BYTES = 256 * 1024 * 1024` (**256 MiB** = `268_435_456 B`) — **128×** headroom over the largest repo array!
    - `MAX_TOTAL_STATIC_BSS_BYTES = 512 * 1024 * 1024` (**512 MiB** = `536_870_912 B`) — **150×** headroom over `zc1.zc`!
    - Zero-sized element trap caught: `c_size_estimate(UNIT_TY)` returns `0` (`typesys.py:1370`), while `codegen_c11.py:2636` emits `uint8_t` (1 B) per `unit` element -> use `max(1, _align_up(elem_sz, elem_align)) * count` so `[(); 9999999999999]` is ALSO rejected!
- **AARA double-count trap caught (`tests/test_compiler_interconnects.py:97, 286`)**:
  - `mem_budget.py:2325-2379` ALREADY charges local `FixedArrayTy` bindings separately from `aara.hwm_bytes_const` (`is_aara_counted = False`), and `test_compiler_interconnects.py:286` asserts exact `total_bytes == 2048` (`1024 B LUT + 1024 B a + 0 B hwm_bytes_const`).
  - Therefore, NEVER add fixed-array `.bss` size into `FnAaraCertificate.hwm_bytes_const`! Instead, add a dedicated `static_bss_bytes: int = 0` field to `FnAaraCertificate` (and expose it in `to_json_dict()`!) while enforcing the per-object (`256 MiB`) and total-program (`512 MiB`) static BSS caps inside BOTH `typecheck.py` AND `aara_verifier.py`!

### 5.2 Surgical Implementation Blueprint (F14)

1. **`zclang/typesys.py`**:
   - Define exact integer constants (exported in `__all__`):
     ```python
     MAX_STATIC_OBJECT_BYTES: int = 256 * 1024 * 1024       # 256 MiB single static object cap
     MAX_TOTAL_STATIC_BSS_BYTES: int = 512 * 1024 * 1024    # 512 MiB total program static BSS cap
     ```
   - Add exact arbitrary-precision helper `checked_static_byte_size(ty, enums=None, structs=None) -> int` (zero floats; treats `unit`/`void` elements of `FixedArrayTy` as `1 B` matching C11 `uint8_t` storage) and human formatter `format_byte_size(n: int) -> str` (using exact integer division/shifts only — e.g. `TiB`/`GiB`/`MiB`/`KiB`/`B`, zero floats!).

2. **`zclang/typecheck.py`**:
   - Add helper `_check_static_object_size(self, ty: Type, span: SourceSpan, context: str = "static object") -> int`:
     ```python
     sz = checked_static_byte_size(ty, self.enums, self.structs)
     if sz > MAX_STATIC_OBJECT_BYTES:
         raise ZcError.single(
             code="E5601",
             message=(
                 f"{context} `{ty.pretty()}` requires {sz} B ({format_byte_size(sz)}), "
                 f"exceeding the maximum static object size of {MAX_STATIC_OBJECT_BYTES} B (256 MiB)"
             ),
             span=span,
             exit_code=EXIT_AARA,
             hint="allocate large buffers (> 256 MiB) via virtual memory (`std/vmem` or `std/mmap`) instead of static stack/BSS arrays",
             kind="static_bss_overflow",
             facts={"size_bytes": sz, "limit_bytes": MAX_STATIC_OBJECT_BYTES},
         )
     return sz
     ```
   - Invoke `_check_static_object_size` at 6 exact sites in `typecheck.py`:
     1. `_resolve_te` when returning a `FixedArrayTy` (covers `x: u8[9999999999999] := uninit`, `x: u8[N]`, `const C: u8[N]`, `sizeof(u8[N])`, param types, nested `u8[65536][65536]`).
     2. `_check_expr` on `ArrayRepeatExpr` (`line 4263`) and `_synth_expr` on `ArrayRepeatExpr` (`line 5191`) — covers `a := [0u8; 9999999999999]`, `[0u8; 9999999999999][0]`, `[[0u8; 65536]; 65536]`.
     3. `_check_array_fill_expr` (`line 4089`).
     4. End of struct layout (`line 1750`, after `self.structs[name] = StructDefInfo(...)`) — catches `struct Huge { a: u8[200_000_000], b: u8[200_000_000] }`!
     5. End of enum layout (`line 1907`, after `self.enums[name] = EnumDefInfo(...)`) — catches `enum Huge { A(u8[300_000_000]), B }`!
     6. `TableDef` registration (`capacity * sum(col_sizes) > MAX_STATIC_OBJECT_BYTES`) and `#[memo(N)]` / `#[memo_ring(N)]` validation (`cap * (key_sz + val_sz + 1) > MAX_STATIC_OBJECT_BYTES`)!

3. **`zclang/aara_verifier.py`**:
   - Add `static_bss_bytes: int = 0` field to `FnAaraCertificate` (`line 1138`) and include `"static_bss_bytes": self.static_bss_bytes` in `FnAaraCertificate.to_json_dict()` (`line 1156`).
   - Add helper `_compute_fn_static_bss_bytes(self, fdef: FnDef) -> int` walking all non-elided `LetStmt`s (including `uninit`, `ArrayRepeatExpr`, `ArrayFillExpr`, `ArrayLitExpr`, struct/tuple bindings containing fixed arrays) in `fdef.body`:
     - Sums `checked_static_byte_size(bty, self.tc.enums, self.tc.structs)` for every local binding whose size `>= 4096` (matching `_STATIC_BUF_THRESHOLD` in `codegen_c11.py`), and checks each single binding against `MAX_STATIC_OBJECT_BYTES`.
   - In `_AaraVerifier.verify_all()` (`line 1785`), compute exact total program static BSS footprint:
     - `global_consts_bytes`: sum over `self.tc.consts` aggregate constants
     - `tables_bytes`: sum over `self.tc.tables` column arenas (`capacity * sum(col_sizes)`)
     - `memos_bytes`: sum over `#[memo]`/`#[memo_ring]` `.bss` tables
     - `fn_bss_bytes`: sum of `cert.static_bss_bytes` across all functions
     - `total_static_bss = global_consts_bytes + tables_bytes + memos_bytes + fn_bss_bytes`
     - If `total_static_bss > MAX_TOTAL_STATIC_BSS_BYTES`: raise `ZcError.single(code="E5601", exit_code=EXIT_AARA, ...)` reporting exact `total_static_bss` vs `512 MiB` limit (with breakdown in `facts`)!
   - Also expose `"total_static_bss_bytes": self.total_static_bss_bytes` on `AaraCertificateReport` (`line 1168`, default `0` for backward compatibility).

4. **`zclang/mem_budget.py`**:
   - Import `MAX_STATIC_OBJECT_BYTES`, `MAX_TOTAL_STATIC_BSS_BYTES` from `zclang.typesys`.
   - In `verify_ram_budget(...)` / `analyze_program_mem_budget(...)`: ensure `E5601` is also raised if any single buffer exceeds `MAX_STATIC_OBJECT_BYTES` or unbudgeted static BSS exceeds `MAX_TOTAL_STATIC_BSS_BYTES` (and if user supplies an explicit `#[ram_budget(...)]` > `MAX_TOTAL_STATIC_BSS_BYTES`, still enforce the hard `1 GiB` / `MAX_TOTAL_STATIC_BSS_BYTES` linker-safety ceiling).

### 5.3 Verification Cases (F14)
- Negative (`E5601`, `EXIT_AARA = 5`):
  - `a := [0u8; 9999999999999]` (10 TB)
  - `a := [0u8; 99999999999999999999999999]` (overflows 64-bit `size_t` — arbitrary-precision Python `int` handles cleanly!)
  - `x: u8[9999999999999] := uninit`
  - `a := [[0u8; 65536]; 65536]` (4 GiB nested fixed array)
  - `a := [(); 300_000_000]` (zero-sized `unit` elements backed by `uint8_t` -> 300 MB > 256 MiB!)
  - `struct Huge { a: u8[200_000_000], b: u8[200_000_000] }` (400 MB struct > 256 MiB)
  - `const HUGE: u8[300_000_000] := [0u8; 300_000_000]` (300 MB global const > 256 MiB)
  - Program total BSS overflow: three separate functions/locals each allocating `[0u8; 200_000_000]` (600 MB total > 512 MiB!)
- Positive (must continue to compile & pass with 0 regressions):
  - `buf := [0u8; 2097152]` (2 MiB, `tests/test_stdlib_sort_scan.py`)
  - `compiler_zc/zc1.zc` 3-stage bootstrap (`3.33 MiB` total large bindings)
  - `tests/test_compiler_interconnects.py` (`exact_total == 2048 B`, `hwm_bytes_const == 0` / `1056`)
  - `--dump-analysis` reports non-zero `static_bss_bytes == 65536` on `a := [0u8; 65536]` while keeping `hwm_bytes_const == 0`!

---

## Implementation Order & Interaction Notes for M2a Worker

Recommended surgical order to avoid merge friction across shared files (`ast.py`, `parser.py`, `comptime.py`, `monomorphize.py`, `typecheck.py`):
1. **F11 (`isize` + suffixes)**: `lexer.py`, `parser.py`, `typesys.py`, `monomorphize.py`, `typecheck.py` (smallest surface; enables `isize` in F13/F05 tests immediately).
2. **F05 (`StructLitExpr.type_args`)**: `comptime.py:1995-2000`, `monomorphize.py:2612`.
3. **F13 (Generic `impl[T] Box[T]`)**: `ast.py` (`ImplBlock.target_type_args`, `PathExpr.type_args`), `parser.py`, `comptime.py:1538-1547`, `monomorphize.py`.
4. **F12 (Module private-symbol isolation)**: `ast.py` (`Program.private_symbol_origins`), `comptime.py`, `monomorphize.py`, `typecheck.py` (note: `_ModuleSymbolRenamer` must ALSO traverse `ImplBlock.target_type_args` and `PathExpr.type_args` added by F13!).
5. **F14 (Static BSS overflow cap)**: `typesys.py`, `typecheck.py`, `aara_verifier.py`, `mem_budget.py`.

**Zero-regression mandatory check suite after applying all 5:**
- `python3 -B tests/test_zc1_v1_bootstrap.py`
- `python3 -B python/test_zclang_e2e.py --mode all` (especially `V35_IMPORT_FILES`, `zc10_vis_ok`, all 7 `zc10_priv_*` `E2009` checks, `sizeof` checks)
- `python3 -B tests/test_compiler_interconnects.py` (exact `hwm_bytes_const` & `ram_budget` byte parity)
- `python3 -B tests/test_soundness_fixes.py`, `tests/test_audit_regressions.py`, `tests/test_v1_syntax.py`, `tests/test_ergonomics_v1.py`, `tests/test_unified_string_literals.py`, `tests/test_unused_var_warning.py`, `tests/test_stdlib_sort_scan.py`
- `python3 -B bin/zc fmt --check stdlib examples projects compiler_zc`
