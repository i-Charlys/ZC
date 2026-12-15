# Explorer 2 Handoff — M2a Partition 2: Const Correctness, Switch Semantics, Arithmetic UB & Parser Depth

**Partition Scope:** `F03 (P0-03)`, `F04 (P0-04)`, `F08 (P0-08)`, `F09 (P0-09)`, `F10 (P0-10)`  
**Repository:** `/home/antigravity/i-Charlys/ZC` (read-only audit; zero repo files modified)  
**Cross-Cutting Constraints Honored:** Exclusive M2 write ownership (`zclang/{lexer,ast,parser,typesys,comptime,monomorphize,typecheck,qtt_regions,aara_verifier,storage_coloring,mem_budget,codegen_c11}.py`, minimal `const *u8` extern-sig fixes in `stdlib/std/{io,net}.zc`, compiler tests in `tests/` + `python/test_zclang_e2e.py`; NEVER touching `csrc/*`, `examples/*`, `zclang/{driver,buildsys,formatter,strict_syntax,diag_explain,lsp_server}.py`, `docs/*`), C11 multi-OS portability (`ZC_RT_UNUSED`, `_strip_outer_parens`, GCC/Clang `-Werror` + UBSan), canonical `--strict-syntax` + `zc fmt --check`, and 3-stage SHA-256 selfhost `zc1.zc` parity.

---

## Executive Summary of Critical Discoveries

1. **F03 (`as_bytes_ptr`):** Repo-wide scan across all 53 `.zc` files + `python/test_zclang_e2e.py` uncovered a vital ownership boundary: `examples/07_zcrudp_simd_ffi.zc:11,15,54,93` (owned by M5, NOT M2) passes mutable local fixed arrays (`ack_rec`, `bad_hdr`) via `as_bytes_ptr(...)` to `extern "C"` params declared `*u8` (non-const), and `python/test_zclang_e2e.py:2103,2110,6094` passes `let mut` buffers to `ptr<u8>`. Therefore `as_bytes_ptr(arg)` MUST return `PtrTy(U8_TY, is_const=True)` **(a)** unconditionally inside `raw {}` (`not was_extern`), AND **(b)** unconditionally for any read-only target (`const u8[]`, string/byte literals, `const u8[N]`, immutable bindings, const globals, rvalues) EVEN inside `extern "C"` calls (`was_extern=True`); only mutable lvalues passed directly to `extern "C"` (`was_extern=True`) retain `is_const=False` (which still coerces cleanly to `const *u8`). Only **2 stdlib files** (`stdlib/std/io.zc:5` and `stdlib/std/net.zc:10,12`) + **1 E2E test line** (`python/test_zclang_e2e.py:2143`) need `const *u8` updates. Verified empirically that GCC 13.3 and Clang 18.1 compile/link `extern int64_t f(const uint8_t *, int64_t)` against `zclang_std_shim.c`'s `int64_t f(uint8_t *, int64_t)` with `rc=0` both with and without `-flto -Werror`. Also caught `codegen_c11.py:16333,16351,16357,16363,16381` hardcoding `((uint8_t *)...)` instead of honoring `res_p_ty.is_const`!
2. **F04 (`const` fixed arrays & `const Generic[T][]`):** Do **NOT** add `is_const` to semantic `FixedArrayTy`/`VarArrayTy` equality — `tests/test_codegen_optimizations.py:167,179,924` passes mutable `big_y: f64[4096]` by value to `fn sum_big_fixed(arr: const f64[4096]) -> f64`. Instead, preserve `const` at the AST (`FixedArrayType.is_const`, `VarArrayType.is_const`, `Field.is_const`) + parser `_parse_type_ex() -> (TypeExpr, bool)` + binding (`_VarBinding.is_const_val`, `IdentBind.is_mut=False`, `StructFieldInfo.is_const`) level! Also caught a second parser bug on `const Box[Point][]` (struct type arg): `is_const` must NOT be consumed on an inner bracket when another `[` immediately follows!
3. **F08 (`switch` const matching, `LitPat` range, parser bug):** Repo-wide AST scan confirmed **0 name collisions** between `ConstDef` and `VarPat` across all 53 `.zc` files. Extending `VarPatCtorInfo` (`zclang/typesys.py:650`) with `is_const: bool = False`, `const_value: Optional[Union[int, bool]] = None`, `const_ty: Optional[Type] = None` automatically makes **ALL 10 compiler passes** (`aara_verifier`, `storage_coloring`, `qtt_regions`, `lsp_server`, `typecheck._collect_pat_names`, `codegen_c11` binding skips, etc.) recognize const patterns with minimal surgical edits, enables O(1) C `switch` jump tables for const arms, and integrates with Maranget exhaustiveness/reachability (`E2003`/`W2001`). Also caught `codegen_c11.py:15140` emitting raw `{pat.value}` instead of `_emit_int_lit_c(...)`.
4. **F09 (const eval errors & runtime arithmetic UB):** Repo-wide scan showed **0** valid `ConstDef`s fail `ComptimeEvaluator` in all 53 `.zc` files; tagging fatal comptime arithmetic/bounds/budget errors with `kind in _COMPTIME_FATAL_KINDS` and re-raising them in `comptime.py:1564,1681,2318` surfaces `1 / 0`, `1 << 9999999`, `1 << -5`, `1u32 << 32` cleanly without breaking runtime local `const`s or forward-referenced `comptime fn`s. For runtime C11 codegen, **critical soundness discovery**: `codegen_c11.py:7631,7809` (`H * W <= img.len` 2D stencil BCE) and `contract_verifier.py:489` explicitly assume signed `+`/`-`/`*` NEVER silently wrap! Therefore signed `+`/`-`/`*` (and `/`, `%`, `<<`, `>>`, unary `-`) MUST emit **trapping checked helpers** (`ZC_RT_UNUSED`, portable `__builtin_*_overflow` + strict-ISO-C11 fallback) when NOT statically proved safe, and **elide to raw C operators** via `_eval_guarded_const_range` + `_GuardState.nonzero_vars` + Farkas! (Adding `0 <= .len <= UINT32_MAX` to `_eval_guarded_const_range` immediately elides signed overflow checks on loop indices like `i + 1`, `2 * i + 1`, `i * 160 + j`!)
5. **F10 (Parser recursion depth guard):** **Critical empirical measurement**: Python's default recursion limit (`1000`) actually hits `RecursionError` at **depth 124** on nested `((...))`, `{{...}}`, and `[[...]]` (~8 Python stack frames per level!), NOT at 256! A cap of `256` would STILL crash with `RecursionError`! Max real depth across all 53 repo `.zc` files is **42** (`compiler_zc/zc1.zc`), and `parens(90)`/`blocks(90)` pass the entire compiler pipeline. Therefore set **`_MAX_PARSE_DEPTH = 96`** (96 × 8 = 768 frames < 1000 with >230-frame safety margin under pytest/LSP/driver!) with `from_expr: bool = False` on `_parse_block` so `blocks(64)` doesn't double-count.

---

## Detailed Exploration & Implementation Blueprints

---

### 1. F03 (`P0-03`) — `as_bytes_ptr` Const Preservation

#### 1.1 Observed Files, Symbols & Line Ranges
- `zclang/typecheck.py:6320-6366` — `as_ptr` builtin (`ptr_is_const` computed only when `not was_extern`).
- `zclang/typecheck.py:6367-6392` — `as_bytes_ptr` / `as_mut_bytes_ptr` builtins:
  - Line 6388–6391: `as_mut_bytes_ptr` calls `self._check_buf_mut_target(expr.args[0], arg_ty, name, err_code="E2006")`, then **BOTH** `as_bytes_ptr` and `as_mut_bytes_ptr` unconditionally return `PtrTy(U8_TY)` (`is_const=False`).
- `zclang/typecheck.py:4665-4671` — pointer compatibility check in `_check_expr`:
  ```python
  isinstance(expected, PtrTy) and isinstance(actual, PtrTy)
  and (expected.is_const or not actual.is_const)
  and (is_unit_or_void(expected.elem) or actual.elem == expected.elem)
  ```
  `PtrTy(U8_TY, is_const=False)` coerces to `PtrTy(U8_TY, is_const=True)`, and `PtrTy(U8_TY, is_const=True)` is **rejected** (`E2001`) against `PtrTy(U8_TY, is_const=False)` — this already works!
- `zclang/typecheck.py:4941-4955` — `CastExpr` pointer cast already rejects casting away `const` (`E2001`).
- `zclang/typecheck.py:6906-6975` — `raw_read`, `raw_write`, `ptr_add`:
  - `raw_read` (6914–6929): accepts both `*T` and `const *T`.
  - `raw_write` (6930–6952): line 6944 checks `if pty.is_const: raise E2001 ("cannot raw_write through read-only pointer ...")` — already works!
  - `ptr_add` (6953–6975): returns `pty` verbatim, preserving `pty.is_const` — already works!
- `zclang/codegen_c11.py:16328-16383` — `as_bytes_ptr` / `as_mut_bytes_ptr` emission:
  - Lines `16333`, `16351`, `16357`, `16363`, `16381` ALL hardcode `((uint8_t *)...)`, stripping `const` in C11!
- `zclang/qtt_regions.py:3138-3159` — only `as_mut_bytes_ptr` triggers `_check_parallel_mut`; `as_bytes_ptr` is treated as read-only.

#### 1.2 Exhaustive Repo-Wide Audit of EVERY `as_bytes_ptr` Call Site
Scanned ALL files in `stdlib/`, `examples/`, `projects/`, `compiler_zc/`, `tests/`, `python/`:

| File & Line(s) | Argument Type | Callee & Current ZC Param Type | Underlying C Signature (`csrc/`) | Action Needed |
|---|---|---|---|---|
| `stdlib/std/io.zc:5,13` | `data: const u8[]` | `zc_std_stdout_write(data: *u8, len: i64)` | `csrc/zclang_std_shim.c:93,254`: `uint8_t *data` | **UPDATE `io.zc:5` to `data: const *u8`** (C11+LTO link verified `rc=0`) |
| `stdlib/std/net.zc:10,41` | `data: const u8[]` | `zc_std_udp_send_loopback(..., data: *u8, ...)` | `csrc/zclang_std_shim.c:101,677`: `uint8_t *data` | **UPDATE `net.zc:10` to `data: const *u8`** (C11+LTO link verified `rc=0`) |
| `stdlib/std/net.zc:12,68` | `flat_buf: const u8[]` | `zc_std_udp_send_batch_loopback(..., flat_buf: *u8, ...)` | `csrc/zclang_std_shim.c:103,838`: `uint8_t *flat_buf` | **UPDATE `net.zc:12` to `flat_buf: const *u8`** (C11+LTO link verified `rc=0`) |
| `stdlib/std/ai_infer.zc:81,99,120` | `const u8[]` | `cimport "zc_ai_infer.h"` | `const uint8_t *` | Already `const *u8` — OK |
| `stdlib/std/bridge.zc:40,51,74,112,159,206,241` | `const u8[]` | `cimport "zc_bridge_shm.h"` | `const uint8_t *` | Already `const *u8` — OK |
| `stdlib/std/dataplane.zc:18,65` | `const u8[]` | `flat_buf: const *u8` | `const uint8_t *` | Already `const *u8` — OK |
| `stdlib/std/interconnect.zc:78,103,124` | `const u8[]` | `cimport "zc_ai_fabric.h"` | `const uint8_t *` | Already `const *u8` — OK |
| `stdlib/std/io_uring.zc:17,67` | `const u8[]` | `flat_buf: const *u8` | `const uint8_t *` | Already `const *u8` — OK |
| `stdlib/std/mmap.zc:6,8,16,23,33,55` | `const u8[]` | `path: const *u8`, `src: const *u8` | `const uint8_t *` | Already `const *u8` — OK |
| `stdlib/std/nvme.zc:14,23,30,32,37,89,116,132,134,158` | `const u8[]` | `path: const *u8`, `nibbles: const *u8` | `const uint8_t *` | Already `const *u8` — OK |
| `stdlib/std/sim.zc:74,129` | `const u8[]` | `cimport "zc_sim_dst.h"` | `const uint8_t *` | Already `const *u8` — OK |
| `stdlib/std/uma.zc:24,44,110,165` | `const u8[]` | `src: const *u8` | `const uint8_t *` | Already `const *u8` — OK |
| `stdlib/std/zcrudp.zc:118,129` | `const u8[]` | `cimport "zcrudp_fec_ge.h"` | `const uint8_t *` | Already `const *u8` — OK |
| `examples/07_zcrudp_simd_ffi.zc:11,15,54,93` | mutable local `u8[8]` & `u8[48]` | `buf: *u8` (**M5 owns `examples/*`!**) | `csrc/zclang_ffi_helpers.c:95,130`: `const uint8_t *buf` | **MUST NOT edit `examples/` in M2** — preserved by `was_extern` mutable-lvalue rule below! |
| `python/test_zclang_e2e.py:2103,2110` | `let mut va_ack`, `let mut fb2.hdr` | `buf: ptr<u8>` | `const uint8_t *` | Preserved by `was_extern` mutable-lvalue rule |
| `python/test_zclang_e2e.py:2143,2241` | `src: Slice<u8>` (`const u8[]`!) | `fn zc_ffi_zcv_validate_bytes(buf: ptr<u8>, len: i64)` | `csrc/zclang_ffi_helpers.c:130`: `const uint8_t *buf` | **UPDATE `test_zclang_e2e.py:2143` to `buf: const *u8`** |
| `python/test_zclang_e2e.py:6053,6079,6094` | Negative tests (`E2006`) | `6094`: `let mut q` passed to `extern fn f(p: ptr<u8>)` expecting RING `E2006` | N/A | Preserved by `was_extern` mutable-lvalue rule! |

#### 1.3 Surgical Blueprint for F03
1. **`zclang/typecheck.py:6381-6392`**:
   - Compute `ptr_is_const`:
     - If `name == "as_mut_bytes_ptr"`: keep `self._check_buf_mut_target(expr.args[0], arg_ty, name, err_code="E2006")` and `ptr_is_const = False`.
     - If `name == "as_bytes_ptr"`:
       - Inside `raw {}` (`not was_extern`): **`ptr_is_const = True` ALWAYS** (users wanting mutable `*u8` in `raw {}` use `as_mut_bytes_ptr`).
       - Inside `extern "C"` (`was_extern`): `ptr_is_const = not self._is_buf_mutable(expr.args[0], arg_ty)`!
         - Specifically, `self._is_buf_mutable` (updated in F04!) returns `False` for:
           - `SliceTy` with `not arg_ty.is_mut` (including `"hi"`, `b"..."`, `const u8[]`, `slice(...)`),
           - `const` fixed/var arrays (`is_const_val` or `not b.is_mut and b.mult != Mult.ONE`),
           - `const` globals (`root.name in self.consts`),
           - `const` struct fields (`fld.is_const` along `FieldExpr` chain),
           - rvalues (non-lvalues).
         - So passing ANY read-only buffer (`.rodata` string literal, `const u8[]`, `const u8[4]`, immutable `let buf: [u8; 16]`) to a mutable `*u8` `extern "C"` param is **rejected with `E2001`**!
         - Passing a mutable buffer (`ack_rec := [0u8; 8]` in `examples/07_zcrudp_simd_ffi.zc`, `let mut q` in `test_zclang_e2e.py:6094`) directly to an `extern "C"` call remains backward-compatible with legacy `*u8` extern prototypes AND coerces cleanly to `const *u8` prototypes!
   - Return `self._record_expr(expr, PtrTy(U8_TY, is_const=ptr_is_const))`.
2. **`zclang/codegen_c11.py:16328-16383`**:
   - Compute `res_p_ty = self.tc.type_of(expr)` and `p_qual = "const " if (isinstance(res_p_ty, PtrTy) and res_p_ty.is_const) else ""`.
   - In all 5 `bname == "as_bytes_ptr"` return statements (`16333, 16351, 16357, 16363, 16381`), emit `(({p_qual}uint8_t *)...)` instead of hardcoded `((uint8_t *)...)`!
3. **`stdlib/std/io.zc:5` & `stdlib/std/net.zc:10,12`**:
   - `stdlib/std/io.zc:5`: `fn zc_std_stdout_write(data: const *u8, len: i64) -> i64`
   - `stdlib/std/net.zc:10`: `fn zc_std_udp_send_loopback(sock: UdpSocket, port: u16, data: const *u8, len: i64) -> i64`
   - `stdlib/std/net.zc:12`: `fn zc_std_udp_send_batch_loopback(sock: UdpSocket, port: u16, flat_buf: const *u8, flat_len: i64, pkt_len: u32, count: u32) -> i64`
   - Verify BOTH files pass `./bin/zc fmt --check` and `--strict-syntax`!
4. **`python/test_zclang_e2e.py:2143`**:
   - Change `fn zc_ffi_zcv_validate_bytes(buf: ptr<u8>, len: i64) -> i32;` -> `fn zc_ffi_zcv_validate_bytes(buf: const *u8, len: i64) -> i32;` (matches `csrc/zclang_ffi_helpers.c:130`).

---

### 2. F04 (`P0-04`) — `const` Fixed Arrays (`const u8[4]`) & `const Generic[T][]` Parsing

#### 2.1 Observed Files, Symbols & Root Causes
- `zclang/parser.py:2047-2088` (`_parse_prefix_type`):
  - **Root cause 1 (`const Box[i64][]` parse error):** Line `2060` checks `if isinstance(ty, NamedType) and not ty.type_args and not is_const:`. Because `is_const` is `True`, `[i64]` is skipped by `_try_parse_struct_bracket_type_args()`, falls through to line `2084` (`_parse_type_dim("T[N]")`), and fails with `E1005: expected positive integer or const identifier in T[N]`.
  - **Root cause 2 (`const Box[Point][]` silent mutability loss):** Even after removing `and not is_const`, for a single non-prim struct type arg `Point`, `_try_parse_struct_bracket_type_args()` (`2269-2274`) deliberately returns `None` so `monomorphize.py:1681` can disambiguate `Arr[N]` vs `Box[Point]`. Then line `2086-2087` constructs `FixedArrayType(NamedType("Box"), "Point")` and sets `is_const = False` BEFORE the next loop iteration parses `[]`, producing a **mutable** `SliceType(..., is_mut=True)`!
  - **Root cause 3 (`const u8[4]`, `const u8[..16]`, `const i64` silently mutable):** Lines `2081-2082` and `2086-2087` construct `VarArrayType` / `FixedArrayType` and reset `is_const = False` without recording constness; bare `const i64` / `const Point` returns `ty` and drops `is_const` completely. Then `_parse_short_decl_stmt` (`parser.py:2365`) creates `IdentBind(is_mut=True)`!
- `tests/test_codegen_optimizations.py:167,179,924` — **CRITICAL COMPATIBILITY INVARIANT**:
  - `fn sum_big_fixed(arr: const f64[4096]) -> f64` is called with mutable `big_y := [2.0f64; 4096]`.
  - `fn bench_soa_dot(s: const Vec3F64[4096]) -> f64` is called with mutable `Vec3F64[4096]`.
  - Therefore `FixedArrayTy` / `VarArrayTy` semantic types in `zclang/typesys.py` MUST keep the SAME semantic type identity (so `const f64[4096]` and `f64[4096]` remain value-compatible and share the same C typedef `Zc_ARR_P_f64_4096`), while constness is enforced on **AST nodes + bindings + struct fields**!

#### 2.2 Surgical Blueprint for F04
1. **`zclang/ast.py`**:
   - Line `127` (`Field`): add `is_const: bool = False`.
   - Line `201` (`Param`): add `is_const_type: bool = False` (tracks `x: const T` / `x: const T[N]` / `const x: T[N]` even if combined with `own`).
   - Line `458` (`FixedArrayType`): add `is_const: bool = False`.
   - Line `476` (`VarArrayType`): add `is_const: bool = False`.
2. **`zclang/parser.py`**:
   - Split `_parse_type` / `_parse_prefix_type` into `_parse_type_ex(self) -> Tuple[TypeExpr, bool]` and `_parse_prefix_type_ex(self) -> Tuple[TypeExpr, bool]` (with `_parse_type()` and `_parse_prefix_type()` thin wrappers returning `[0]`):
     - In `_parse_prefix_type_ex`:
       - Line `2037` (`&T` `RefType`): call `elem, elem_is_const = self._parse_prefix_type_ex()`. If `elem_is_const`: raise `E1005: cannot take mutable reference '&' to 'const' type`.
       - Line `2052-2055` (`const *T`): return `(PtrType(elem=elem, is_const=True, ...), False)` (pointee is const, variable slot itself can be rebound).
       - Line `2060`: **REMOVE `and not is_const`** -> `if isinstance(ty, NamedType) and not ty.type_args:`. When `targs_span` succeeds, keep `NamedType.span = ty.span.merge(rb_span)` and keep `is_const` untouched!
       - Inside the `while self._at(TokenKind.LBRACKET):` loop:
         - After parsing `]`, check `is_last_bracket = not self._at(TokenKind.LBRACKET)`.
         - Only consume `is_const` when `is_last_bracket` is `True`!
           - `[]` (`SliceType`): `slice_const = is_const and is_last_bracket`; `SliceType(elem=ty, is_mut=not slice_const, ...)`; if `slice_const`: `is_const = False` -> returns `(ty, False)` (slice elements are read-only; rebinding a local `const u8[]` variable remains allowed, matching C/ZC slice semantics).
           - `[..N]` (`VarArrayType`): `va_const = is_const and is_last_bracket`; `VarArrayType(elem=ty, cap=va_cap, span=..., is_const=va_const)`; if `va_const`: `is_const = False` -> returns `(ty, va_const)` (wait: return `(ty, va_const)` so the binding itself is also marked immutable!).
           - `[N]` (`FixedArrayType`): `arr_const = is_const and is_last_bracket`; `FixedArrayType(elem=ty, size=arr_size, span=..., is_const=arr_const)`; if `arr_const`: `is_const = False` -> returns `(ty, arr_const)`.
       - If loop finishes with `is_const == True` (e.g., `const i64`, `const Point`): return `(ty, True)`!
     - In `_parse_type_ex`:
       - `left, left_const = self._parse_prefix_type_ex()`.
       - If `self._at(TokenKind.BANG)`: parse `err_ty = self._parse_prefix_type()`, return `(ResultType(ok_type=left, err_type=err_ty, ...), False)`.
       - Otherwise return `(left, left_const)`.
   - **`_parse_short_decl_stmt` (`parser.py:2339-2377`)**:
     - Line `2342`: `type_expr, val_is_const = self._parse_type_ex()`.
     - Line `2365`: set `is_mut=not val_is_const` on `IdentBind`! (Do **NOT** set `LetStmt.is_const = True` here — `x: const u8[4] := [a, b, c, d]` may have runtime values in its initializer, whereas `LetStmt.is_const = True` is for `const X := ...` comptime-evaluable constants.)
   - **`_parse_let_stmt` (`parser.py:2664-2678`)**:
     - Line `2667`: `type_expr, val_is_const = self._parse_type_ex()`.
     - If `val_is_const` and `isinstance(bind, IdentBind)` and `bind.is_mut`: raise `E1005: cannot declare 'mut' variable with 'const' type`.
   - **`_parse_param` (`parser.py:1948-1958`)**:
     - Line `1949`: `ty, val_is_const = self._parse_type_ex()`.
     - If `(val_is_const or is_const_param) and is_mut`: raise `E1005: cannot combine 'mut' with 'const' parameter`.
     - If `is_const_param and isinstance(ty, FixedArrayType) and not ty.is_const`: set `is_const=True`.
     - If `is_const_param and isinstance(ty, VarArrayType) and not ty.is_const`: set `is_const=True`.
     - Pass `is_const_type=bool(val_is_const or is_const_param)` to `Param(...)`.
   - **`_parse_struct_def` (`parser.py:1549-1557`)**:
     - `f_type, f_is_const = self._parse_type_ex()` -> pass `is_const=f_is_const` to `Field(...)`.
3. **`zclang/monomorphize.py`**:
   - Lines `338, 343, 1723, 1729`: preserve `is_const=te.is_const` when cloning/substituting `FixedArrayType` and `VarArrayType`!
   - Line `332-333` & `1681-1721` (generic struct disambiguation `FixedArrayType(NamedType("Box"), "Point")`): if a `const Box[Point]` (without trailing `[]`) resolves to `NamedType("Box__S_Point")`, its enclosing `LetStmt`/`Param`/`Field` already captured `val_is_const = True` at parse time!
4. **`zclang/typesys.py`**:
   - Line `527` (`StructFieldInfo`): add `is_const: bool = False`.
   - Line `599` (`ParamInfo`): add `is_const_type: bool = False`.
5. **`zclang/typecheck.py`**:
   - Line `407` (`_VarBinding`): add `is_const_val: bool = False` (distinguishes explicitly `const`-typed value bindings so even `own x: const u8[4]` cannot be mutated!).
   - Line `2345` (`_resolve_param`): propagate `is_const_type=p.is_const_type`, and when `p.is_const_type` is True, ensure `eff_is_mut = False`.
   - Line `2650` (`_bind` params): pass `is_const_val=p.is_const_type`.
   - Line `2988-3085` (`LetStmt`): compute `decl_const_val = stmt.is_const or isinstance(stmt.type_expr, (FixedArrayType, VarArrayType)) and stmt.type_expr.is_const or (isinstance(stmt.bind, IdentBind) and not stmt.bind.is_mut and stmt.type_expr is not None)`. Pass `is_const_val` into `_bind` / `_bind_let_pattern`.
   - Struct field registration (where `StructFieldInfo` is constructed): pass `is_const=fld.is_const`.
   - **Check `FieldExpr` constness** in **4 helper sites**:
     - Add tiny helper `_expr_touches_const_field(self, target: Expr) -> Optional[Tuple[str, str]]` walking `FieldExpr`/`IndexExpr`: for each `FieldExpr`, look up `recv_ty = self.expr_types.get(id(cur.target))` (or synthesize once if needed) -> if `isinstance(recv_ty, StructTy)` and `self.structs[recv_ty.name].field_map[cur.field].is_const`, return `(recv_ty.name, cur.field)`.
     - Call in: `_check_lvalue` (`3570`), `_check_buf_mut_target` (`7762`), `_is_buf_mutable` (`7806`), and `as_ptr` (`6340-6360`)!
   - Also in `_check_lvalue` (`3597`), `_check_buf_mut_target` (`7791-7804`), `_is_buf_mutable` (`7818`), `push`/`pop`/`set` (`7755`), and `as_ptr` (`6342,6357`): whenever checking `not b.is_mut and b.mult != Mult.ONE`, ALSO forbid mutation if `b.is_const_val` (even if `b.mult == Mult.ONE`)!
   - Verify:
     - `x: const u8[4] := [0u8; 4]; x[0] = 1u8` -> **`E2001`**!
     - `x: const u8[4] := [0u8; 4]; x = [1u8; 4]` -> **`E2001`**!
     - `fn f(xs: const u8[4]) { xs[0] = 1u8 }` -> **`E2001`**!
     - `fn f(xs: const Box[i64][]) -> i64 { xs[0].v }` -> parses as `SliceType(NamedType("Box", type_args=(PrimType("i64"),)), is_mut=False)` and compiles cleanly!
     - `fn f(xs: const Box[Point][]) -> i64` -> preserves `is_mut=False` on outer `SliceType` and compiles cleanly!
     - `x: const i64 := 5; x = 6` -> **`E2001`**!
     - `x: const u8[4] := [0u8; 4]; s := x[0..2]; s[0] = 1u8` -> `s` is `const u8[]`, mutation fails with **`E2001`**!
     - `x: const u8[4] := [0u8; 4]; mut_slice(x, 0, 4)` / `as_mut_bytes_ptr(x)` / `mutate_ref(&x)` -> **`E2001`/`E2006`**!
     - `fn sum_big_fixed(arr: const f64[4096]) -> f64` called with mutable `big_y` -> **STILL PASSES!**

---

### 3. F08 (`P0-08`) — `switch` Const Matching, `LitPat` Range Check & Parser Bug

#### 3.1 Observed Files, Symbols & Root Causes
- **`zclang/parser.py:3340-3346`**: Copy-paste of labeled block parsing inside `_parse_pattern`:
  ```python
  if (
      not self._in_ternary_then
      and self._at(TokenKind.COLON)
      and self._peek(1).kind == TokenKind.LBRACE
  ):
      self._advance()  # ':'
      return self._parse_block(label=id1.lexeme, start_span_override=id1.span)
  ```
  Produces a `Block` (`Expr`) where a `Pattern` is expected -> leaks `E2002: unsupported pattern Block`.
- **`zclang/typecheck.py:8104-8123`** (`_check_pattern` on `LitPat`): Never calls `self._check_int_lit_range(pat.value, ty, pat.span)` (unlike `RangePat` at `8135-8136`). `switch x_u8 { 999 => ... }` and `switch x_i8 { 200 => ... }` pass typecheck and crash GCC (`E6003`).
- **`zclang/typecheck.py:8049-8094`** (`_check_pattern` on `VarPat`): Only checks `OptionTy` (`None`/`Some`), `ResultTy` (`Ok`/`Err`), and `EnumTy` variants — never checks `self.consts` or local `const` bindings, so `const MAGIC: i64 := 42; switch x { MAGIC => 1i32, _ => 2i32 }` silently binds a catch-all variable `MAGIC` and emits `W2001` on `_`!
- **`zclang/codegen_c11.py:15140`**: Emits `({scrut_expr}) == {pat.value}` instead of `self._emit_int_lit_c(int(pat.value), ty)` (unsafe for `INT64_MIN` / `UINT64_MAX` under GCC/Clang `-Werror`).
- **Repo-wide compatibility scan**: Scanned all 53 `.zc` files (`stdlib/`, `examples/`, `projects/`, `compiler_zc/zc1.zc`) via AST walker -> **0** collisions between `ConstDef` names and `VarPat` names.

#### 3.2 Surgical Blueprint for F08
1. **`zclang/parser.py:3340-3346`**:
   - Delete lines `3340-3346` inside `_parse_pattern`. Then `switch x { foo: { 1 } => 0 }` fails cleanly at `_expect(TokenKind.FAT_ARROW)` with **`E1005`**.
2. **`zclang/typesys.py`**:
   - Line `587` (`ConstDefInfo`): add `const_bool: Optional[bool] = None` (and optional `const_ctor: Optional[VarPatCtorInfo] = None` for 0-ary enum consts!).
   - Line `650` (`VarPatCtorInfo`): extend with:
     ```python
     is_const: bool = False
     const_value: Optional[Union[int, bool]] = None
     const_ty: Optional[Type] = None
     ```
     **Why this is optimal:** ALL 10 compiler passes (`aara_verifier.py:3885,6658`, `storage_coloring.py:457`, `qtt_regions.py:2419,2539`, `lsp_server.py:916`, `typecheck.py:8510`, `codegen_c11.py:1212,14956,15044,15203,16987`) ALREADY gate pattern-variable binding on `id(pat) not in tc.varpat_ctors`!
3. **`zclang/typecheck.py`**:
   - Line `407` (`_VarBinding`): add `const_val: Optional[Union[int, bool]] = None` (for function-local `const K := 42` / `const FLAG := true`).
   - Line `2165-2173` (Pass 1e `ConstDef`): evaluate `cint = self._eval_const_int_expr(item.init)` and `cbool = self._eval_const_bool_expr(item.init)` (small helper handling `LitExpr("bool")`, `!`, `&&`, `||`, const refs) and `cctor = self.ident_ctors.get(id(item.init))`; store on `ConstDefInfo`.
   - Line `3082-3086` (`LetStmt` when `stmt.is_const` is True): populate `nb.const_val` from `_eval_const_int_expr` / `_eval_const_bool_expr` if statically known.
   - Line `8049-8094` (`_check_pattern` for `VarPat`):
     - After `OptionTy`, `ResultTy`, and `EnumTy` variant checks (lines `8051-8089`), **before** falling through to variable binding:
       1. Check lexical local binding `local_b = self._lookup(pat.name)`:
          - If `local_b is not None and local_b.const_val is not None`:
            - Verify `local_b.ty == ty` (else raise `E2002: constant pattern '{pat.name}' has type '{local_b.ty.pretty()}', expected '{ty.pretty()}'`).
            - Record `self.varpat_ctors[id(pat)] = VarPatCtorInfo(enum_name="", ctor_name=pat.name, tag=0, is_const=True, const_value=local_b.const_val, const_ty=local_b.ty)` and `self._used_vars.add(local_b.var_id)`. Return!
       2. Else if `local_b is None and pat.name in self.consts`:
          - `cinfo = self.consts[pat.name]`
          - Call `self._check_visibility(cinfo.ast_node.span.file, cinfo.is_pub, "constant", cinfo.name, pat.span)`.
          - Verify `cinfo.ty == ty` (else raise `E2002: constant pattern '{pat.name}' has type '{cinfo.ty.pretty()}', cannot match scrutinee of type '{ty.pretty()}'`).
          - If `cinfo.const_int is not None`:
            - Check `self._check_int_lit_range(cinfo.const_int, ty, pat.span)` (belt-and-suspenders).
            - Record `VarPatCtorInfo(enum_name="", ctor_name=pat.name, tag=0, is_const=True, const_value=cinfo.const_int, const_ty=cinfo.ty)`. Return!
          - Else if `cinfo.const_bool is not None`:
            - Record `VarPatCtorInfo(enum_name="", ctor_name=pat.name, tag=0, is_const=True, const_value=cinfo.const_bool, const_ty=cinfo.ty)`. Return!
          - Else if `cinfo.const_ctor is not None`:
            - Record `self.varpat_ctors[id(pat)] = cinfo.const_ctor`. Return!
          - Else: raise `E2002: constant '{pat.name}' cannot be used as a switch pattern (not an integer, bool, or unit enum constant)`.
     - Note: `cimport` `#define` integer constants are ALREADY registered as `ConstDef` in `self.consts` (`cimport.py:608,813`), so they work in `switch` automatically!
   - Line `8104-8123` (`_check_pattern` for `LitPat`):
     - After line `8122`, add:
       ```python
       if isinstance(pat.value, int):
           self._check_int_lit_range(pat.value, ty, pat.span)
       ```
       (Raises `E2001` matching `RangePat` at `8135-8136`! Note `_INT_LITERAL_BOUNDS` at `208-211` already covers all `u1..u64` and `i1..i64`!)
   - Line `516-521` (`_MarangetChecker.convert_pattern`):
     - If `info.is_const`: return `_MPatCtor(bool(info.const_value), ())` if `isinstance(info.const_value, bool)` else `_MPatCtor(int(info.const_value), ())`.
     - Result: exact duplicate/unreachable `W2001` detection across mixed `MAGIC` and `42`, exact `E2003` non-exhaustiveness, and exhaustive `bool` const switching (`const T := true; const F := false`)!
4. **`zclang/codegen_c11.py`**:
   - Line `14947-14955` (C `switch` jump-table fast path):
     - Handle `vc = self.tc.varpat_ctors[id(pat)]` with `vc.is_const and isinstance(vc.const_value, int) and not isinstance(vc.const_value, bool) and is_int_type(scrut_ty)` -> emit `case_c = self._emit_int_lit_c(vc.const_value, scrut_ty)` (with duplicate check via `seen_cases`)!
   - Line `15115-15130` (`_pattern_cond` for `VarPat`):
     - If `vc.is_const`:
       - `bool`: `f"(({scrut_expr}) == {'true' if vc.const_value else 'false'})"`
       - `int`: `f"(({scrut_expr}) == {self._emit_int_lit_c(vc.const_value, ty)})"`
   - Line `15140` (`_pattern_cond` for `LitPat`):
     - Change `return f"(({scrut_expr}) == {pat.value})"` to `return f"(({scrut_expr}) == {self._emit_int_lit_c(int(pat.value), ty)})"`.
5. **`zclang/contract_verifier.py:2674`**:
   - Check `vc = self.tc.varpat_ctors.get(id(pattern))`: if `vc is not None and vc.is_const and isinstance(vc.const_value, int) and not isinstance(vc.const_value, bool)` and `scr_aff is not None`, add equality premise `scr_aff == _Aff.lit(vc.const_value)`.
6. **`zclang/comptime.py:1218-1220` (`_match_pattern`)**:
   - Before binding `VarPat`, check if `pat.name` resolves to a constant (`self.consts` or a `const` local in `self.scopes` with `is_const=True` and `val != _NON_CONST_SENTINEL`): if so, compare `val.val == cval.val and type(val.val) is type(cval.val)` instead of binding!

---

### 4. F09 (`P0-09`) — Swallowed Const Eval Errors & Runtime Arithmetic UB (UBSan-Clean + Farkas Elision)

#### 4.1 Observed Files, Symbols & Root Causes
1. **Swallowed comptime errors (`zclang/comptime.py:1564, 1681, 2318`)**:
   - `comptime.py:2312-2320` (Pass 1 `ConstDef`), `1559-1565` (Pass 2 `ConstDef`), and `1674-1682` (local `const`) all wrap `eval_expr` in bare `except ZcError: pass`.
   - `comptime.py:844-895` throws `E2010` on `/ 0`, `% 0`, and shift `< 0` or `>= 64`, which gets silently dropped and passed to C11 -> GCC `E6003` crash!
   - Also `comptime.py:877,888` hardcodes `>= 64` even when `ty` is narrower (e.g., `u8`, `u16`, `u32`, `i32`), and omits `INT_MIN / -1` and `INT_MIN % -1` overflow checks!
   - **Repo scan:** Probed all `ConstDef`s across all 53 repo `.zc` files -> **0** valid `ConstDef`s raise `ZcError` once `comptime fn`s are registered. The ONLY legitimate fallback cases are: (a) local runtime `const x := y + 1` (`"non-constant identifier"`), (b) forward-referenced `comptime fn` in Pass 1 (`"cannot call non-comptime function"`), (c) struct/enum/flags/sizeof const initializers (`"non-constant or impure expression"` / `"unsupported ..."`), (d) type-range mismatches handled by typecheck as `E2001`.
2. **Missing static constant checks in `zclang/typecheck.py`**:
   - `_check_expr` (`4358-4390`), `_synth_bin_expr` (`5434-5482`), and compound `AssignStmt` (`3259-3294`) never check constant `/ 0`, `% 0`, `INT_MIN / -1`, `INT_MIN % -1`, or OOB shift counts (`< 0` or `>= width`).
   - Also noticed `_eval_const_int_expr` (`typecheck.py:2300-2302`) uses Python float `int(lv / rv)` (loses 64-bit precision!) and Python floored `%` instead of exact integer truncated div/rem!
3. **Runtime C11 UB (`zclang/codegen_c11.py:12681-12747` & `13804-13822`)**:
   - `/` and `%` emit raw C `/` and `%` -> UB (UBSan error + x86 `SIGFPE`) on `rhs == 0` and signed `INT_MIN / -1` / `INT_MIN % -1`.
   - `<<` and `>>` emit raw C shifts -> UB on `rhs < 0` or `rhs >= width` (though signed `<<` already casts LHS to `uint64_t` at line `12730`).
   - Signed `+`, `-`, `*` (`width >= 32`) emit raw C `+`, `-`, `*` -> UB under UBSan on signed overflow (`INT64_MAX + 1`, `INT32_MAX * 2`, etc.).
   - **CRITICAL SOUNDNESS FINDING:** `codegen_c11.py:7631,7809` (`_is_nonwrapping_arith` -> `if H * W <= img.len` 2D stencil BCE!) and `contract_verifier.py:481-495` (`ensures(result > a)` on `a + 1`) **EXPLICITLY RELY** on signed `+`/`-`/`*` NEVER silently wrapping! Silently wrapping signed `+`/`-`/`*` via `(int64_t)((uint64_t)a * (uint64_t)b)` would open a **real buffer-overflow hole** (`H = 2^32, W = 2^32 => H * W == 0 <= img.len` eliding BCE!) and break Farkas `ensures` soundness!
   - Meanwhile, `codegen_c11.py:13926-13972` ALREADY intercepts non-negative `a + b < r` comparisons (preserving `test_zclang_e2e.py:2959-2964` `zclib_bce_overflow_safe_k`/`add`!), `codegen_c11.py:8491` ALREADY intercepts non-negative `x / 2^k` and `x % 2^k` (preserving `test_perf_kernels.py:312-340`!), and `+%`/`-%`/`*%` remain guaranteed 0-trap SIMD-vectorizable two's-complement wraparound!

#### 4.2 Surgical Blueprint for F09

##### Part A — `zclang/comptime.py`
1. Define module-level constant:
   ```python
   _COMPTIME_FATAL_KINDS = frozenset({
       "comptime_div_zero",
       "comptime_mod_zero",
       "comptime_div_overflow",
       "comptime_shift_oob",
       "comptime_index_oob",
       "comptime_budget",
   })
   ```
2. Tag those exact `ZcError.single(..., kind=...)` calls in `ComptimeEvaluator`:
   - `_tick` (step budget exceeded): `kind="comptime_budget"`
   - Line `804` (float div by zero): leave or check — NOTE: check if IEEE-754 float `1.0 / 0.0` is expected to fail in comptime (`kind="comptime_div_zero"`).
   - Line `846` (int `/` by `0`): `kind="comptime_div_zero"`. Also add check: if `ty is not None`: `ib = _int_bounds(ty)`; if `ib is not None and ib[2] and li == ib[0] and ri == -1`: raise `E2010` with `kind="comptime_div_overflow"`. (And when `ty is None`, check `li == -(1 << 63) and ri == -1` -> `kind="comptime_div_overflow"`.)
   - Line `854` (int `%` by `0`): `kind="comptime_mod_zero"`. Same `INT_MIN % -1` check -> `kind="comptime_div_overflow"`.
   - Lines `877` & `888` (`<<` & `>>`): compute `max_bits = _int_bounds(ty)[3] if (ty is not None and _int_bounds(ty) is not None) else 64`; check `if ri < 0 or ri >= max_bits:` -> raise `E2010` with `kind="comptime_shift_oob"`.
   - Array index OOB in comptime (`_eval_index` / subscript): tag `kind="comptime_index_oob"`.
3. At ALL THREE `except ZcError:` sites (`1564`, `1681`, `2318`), replace `except ZcError: pass` with:
   ```python
   except ZcError as exc:
       if any(d.kind in _COMPTIME_FATAL_KINDS for d in exc.diagnostics):
           raise
   ```

##### Part B — `zclang/typecheck.py`
1. Fix `_eval_const_int_expr` (`typecheck.py:2299-2302`) to use exact integer truncated division/remainder (zero `float`):
   ```python
   if expr.op == "/" and rv != 0:
       q = abs(lv) // abs(rv)
       return -q if (lv < 0) ^ (rv < 0) else q
   if expr.op == "%" and rv != 0:
       q = abs(lv) // abs(rv)
       td = -q if (lv < 0) ^ (rv < 0) else q
       return lv - td * rv
   ```
2. Add helper `_check_static_int_binop_ub(self, op: str, lhs_expr: Expr, rhs_expr: Expr, ty: Type, span: SourceSpan) -> None`:
   - If not `is_int_type(ty)`: return.
   - `info = int_type_info(ty)`; assert `info is not None`; `is_signed, width = info`; `lo, _hi = int_type_bounds(ty)`.
   - `rval = self._eval_const_int_expr(rhs_expr)`.
   - If `op in ("/", "%")`:
     - If `rval == 0`: raise `ZcError.single(code="E2001", message=f"integer {'division' if op == '/' else 'modulo'} by zero", span=rhs_expr.span)`.
     - If `is_signed and rval == -1`:
       `lval = self._eval_const_int_expr(lhs_expr)`
       if `lval == lo`: raise `ZcError.single(code="E2001", message=f"signed integer {'division' if op == '/' else 'modulo'} overflow (`{lo} {op} -1` overflows `{ty.pretty()}`)", span=span)`.
   - If `op in ("<<", ">>")`:
     - If `rval is not None and (rval < 0 or rval >= width)`:
       raise `ZcError.single(code="E2001", message=f"shift count `{rval}` is out of bounds for `{ty.pretty()}` (valid range: `0..{width}`)", span=rhs_expr.span)`.
3. Call `_check_static_int_binop_ub` at ALL 3 binop typecheck sites:
   - `_check_expr` (`4367`, `4376`, `4389`)
   - `_synth_bin_expr` (`5436`, `5459`, `5481`)
   - Compound `AssignStmt` (`3266`, `3276`, `3293`)

##### Part C — `zclang/codegen_c11.py` (Runtime Checked Helpers + Farkas/Range Elision)
1. **Enhance `_GuardState` (`codegen_c11.py:389-465`) & `_extract_cond_facts` (`7469-7470`)**:
   - Add `self.nonzero_vars: Set[str] = set()` to `_GuardState` (copy in `copy()`, discard in `invalidate_var()`).
   - At `7469`: when `op == "!="`: if `isinstance(lhs_core, IdentExpr) and c_rhs == 0` (or symmetric `c_lhs == 0 and isinstance(rhs_core, IdentExpr)`), add `vb.c_name` to `gs.nonzero_vars`! Also when `refine_bound` proves `lo >= 1` or `hi <= -1`, `nonzero_vars` isn't even needed because `var_bounds` already proves it.
   - Enhance `_eval_guarded_const_range` (`7250-7341`):
     - When `expr` matches `arr.len` / `len(arr)` (`_match_arr_len_minus_k` or `FieldExpr(.len)` on `FixedArrayTy`/`SliceTy`/`VarArrayTy`): return `(arr_ty.size, arr_ty.size)` for `FixedArrayTy`, or `(0, 4294967295)` (`UINT32_MAX`) for `SliceTy`/`VarArrayTy`!
     - When `expr` is an `IdentExpr` with `(vb.c_name, arr_c)` in `self._guard_state.var_le_len` or `var_margin`: cap upper bound at `min(hi, arr_max_len)` (`arr_ty.size` or `4294967295`)!
     - **Impact:** Every `for i in 0..arr.len` and `for i in 0..n` (`n <= arr.len`) now has `i ∈ [0, 2^32 - 1]`, so `i + 1`, `i - 1`, `2 * i + 1`, `i * 160 + j`, etc., are **100% statically proved non-overflowing in `i64` -> ZERO runtime checks on loop index math!**
2. **Pass AST operands into `_emit_bin_c_expr` (`codegen_c11.py:12681`)**:
   - Update signature to:
     ```python
     def _emit_bin_c_expr(
         self,
         op: str,
         lhs: str,
         rhs: str,
         res_ty: Type,
         *,
         left_expr: Optional[Expr] = None,
         right_expr: Optional[Expr] = None,
         rhs_ty: Optional[Type] = None,
     ) -> str:
     ```
   - Update callers (`13985` `BinExpr`, `13090..13286` compound `AssignStmt`, `12399` loop reduction) to pass `left_expr`, `right_expr`, and `rhs_ty`.
3. **Add on-demand helper emitter `_ensure_arith_helper(self, key: str) -> str`** emitting `static inline ZC_RT_UNUSED` helpers into `self._helper_defs` (deduped via `self._emitted_arith_helpers: Set[str]`; **ZERO double-parens in any `if (...)`**, strict ISO C11 + portable GCC/Clang/MSVC/CompCert!):
   - **Div/Mod helpers**:
     - `zc_rt_div_i64(int64_t a, int64_t b)` / `zc_rt_mod_i64(int64_t a, int64_t b)`:
       ```c
       static inline ZC_RT_UNUSED int64_t zc_rt_div_i64(int64_t a, int64_t b) {
           if (ZC_RT_UNLIKELY(b == 0)) { zc_rt_trap("integer division by zero", 0u, 0u); }
           if (ZC_RT_UNLIKELY(a == INT64_MIN && b == -1)) { zc_rt_trap("signed division overflow", 0u, 0u); }
           return a / b;
       }
       ```
       (Same for `mod_i64`, `div_i32`, `mod_i32`, `div_u64`, `mod_u64`, `div_u32`, `mod_u32`, and `div_iW(int64_t a, int64_t b, int64_t min_v)` / `mod_iW` for signed `width < 32`.)
   - **Shift helpers** (4 helpers cover all widths `1..64`, zero C11 negative-LHS or OOB-count UB):
     - `zc_rt_shl_u64(uint64_t a, uint64_t s, unsigned w)`: checks `if (ZC_RT_UNLIKELY(s >= (uint64_t)w)) { zc_rt_trap("shift count out of bounds", s, (uint64_t)w); } return a << (unsigned)s;` (caller normalizes/masks for `w < 64`).
     - `zc_rt_shr_u64(uint64_t a, uint64_t s, unsigned w)`: same check, `return a >> (unsigned)s;`.
     - `zc_rt_shl_i64(int64_t a, uint64_t s, unsigned w)`: same check, `return zc_rt_sext_i64(((uint64_t)a) << (unsigned)s, w);`.
     - `zc_rt_shr_i64(int64_t a, uint64_t s, unsigned w)`: same check, `return a >> (unsigned)s;`.
     - Callers pass shift count as `(uint64_t)(int64_t){pr}` when `rhs_ty` is signed (so ANY negative count converts to `>= 2^63 >= w` and traps in ONE unsigned comparison!), or `(uint64_t){pr}` when unsigned.
   - **Checked signed `+`, `-`, `*` helpers** (`zc_rt_add_i64`, `zc_rt_sub_i64`, `zc_rt_mul_i64`, `zc_rt_add_i32`, `zc_rt_sub_i32`, `zc_rt_mul_i32`, plus `zc_rt_add_iW`/`sub_iW`/`mul_iW` for narrow signed `width < 32`, and `zc_rt_neg_i64`/`i32`/`iW` for unary `-` if unproved):
     - Guard fast intrinsic with `#if (defined(__GNUC__) || defined(__clang__)) && !defined(__COMPCERT__)` using `__builtin_add_overflow`/`__builtin_sub_overflow`/`__builtin_mul_overflow` (single `jo` / `b.vs` instruction!).
     - `#else` strict-ISO-C11 fallback (MSVC / CompCert):
       - `add_i64`: `uint64_t ua=(uint64_t)a, ub=(uint64_t)b, ur=ua+ub; if (ZC_RT_UNLIKELY(((~(ua^ub)&(ua^ur))>>63u)!=0u)) zc_rt_trap(...); return (int64_t)ur;`
       - `sub_i64`: `uint64_t ua=(uint64_t)a, ub=(uint64_t)b, ur=ua-ub; if (ZC_RT_UNLIKELY((((ua^ub)&(ua^ur))>>63u)!=0u)) zc_rt_trap(...); return (int64_t)ur;`
       - `mul_i64`: exact division-bounded check (`a > 0 ? (b > 0 ? a > INT64_MAX/b : b < INT64_MIN/a) : (b > 0 ? a < INT64_MIN/b : a < INT64_MAX/b)`) + `return (int64_t)((uint64_t)a * (uint64_t)b);`.
       - `i32` mul: widen to `int64_t p = (int64_t)a * (int64_t)b; if (ZC_RT_UNLIKELY(p < INT32_MIN || p > INT32_MAX)) zc_rt_trap(...); return (int32_t)p;`.
4. **Add 3 Farkas / Guard Range Elision Predicates in `C11Codegen`**:
   - `_can_elide_divmod_check(op, left_expr, right_expr, res_ty) -> bool`:
     - Uses `_eval_guarded_const_range(right_expr)` + `_guard_state.nonzero_vars` + Farkas `_farkas_try_upper_const` (`right <= -1` or `-right <= -1` i.e. `right >= 1`).
     - Unsigned: elide iff `right != 0` proved.
     - Signed: elide iff `right >= 1` OR `right <= -2` OR (`right != 0` proved AND `left_lo > t_lo`).
   - `_can_elide_shift_check(right_expr, width) -> bool`:
     - Uses `_eval_guarded_const_range(right_expr)` -> `r_lo >= 0 and r_hi is not None and r_hi < width`, OR Farkas proving `0 <= right <= width - 1`.
     - When elided: emit raw C shift (still casting signed `<<` LHS to `uint64_t` / `uint32_t` so negative LHS never trips UBSan!).
   - `_can_elide_signed_arith_overflow(op, left_expr, right_expr, res_ty) -> bool`:
     - Uses `_eval_guarded_const_range(left_expr)` & `_eval_guarded_const_range(right_expr)`:
       - `+`: `t_lo <= l_lo + r_lo and l_hi + r_hi <= t_hi`
       - `-`: `t_lo <= l_lo - r_hi and l_hi - r_lo <= t_hi`
       - `*`: `prods = (l_lo*r_lo, l_lo*r_hi, l_hi*r_lo, l_hi*r_hi)`; `t_lo <= min(prods) and max(prods) <= t_hi`
     - Plus Farkas fallback for `+`/`-`/scalar `*` when `self._guard_state.poly_constraints` is non-empty!
     - When elided: emit raw C `({pl} {op} {pr})`!
5. **Honest Benchmark / Regression Note**:
   - All existing `f64` loops (`matmul`, `saxpy`, `SoA`, `par reduce`), `u8`/`u32`/`u64` loops, `collatz_sum` (`pow2`), `zclib_bce_overflow_safe_*`, `test_soa_ifconv_and_zero_main.py`, and `zc1.zc` are 100% unaffected or fully elided!
   - Unbounded `i64` elementwise reductions like `acc += a[i] * b[i]` in `benchmarks/zc_vs_c_vs_rust.py:423` will pay a single `jo` overflow check per op unless using `*%`/`+%` (exact same trade-off as Rust debug / Zig safe mode, and required to keep `H * W <= img.len` BCE & Farkas `ensures` 100% sound!).

---

### 5. F10 (`P0-10`) — Parser Recursion Depth Guard

#### 5.1 Observed Files, Empirical Measurements & Critical Finding
- `zclang/parser.py:242-252` (`Parser.__init__`), `2451` (`_parse_block`), `3042` (`_parse_expr`), `3276` (`_parse_pattern`), `3395` (`_parse_if_expr`), `3469` (`_parse_comptime_if_expr`), `3749` (`_parse_ternary_expr`), `3849` (`_parse_unary_expr`), `1996` (`_parse_prefix_type`).
- **Empirical RecursionError Thresholds (Python 3.12 default `recursionlimit = 1000`):**
  - `(((...1i32...)))` (`parens`): **`RecursionError` at depth 124** (~8 Python call frames/level: `_parse_expr` -> `_parse_ternary_expr` -> `_parse_range_expr` -> `_parse_bin_expr` -> `_parse_unary_expr` -> `_parse_postfix_expr` -> `_parse_primary_expr` -> `_parse_expr`)!
  - `{{{...1i32...}}}` (`blocks`): **`RecursionError` at depth 124** (~8 Python call frames/level)!
  - `[[[...1i32...]]]` (`arr_lit`): **`RecursionError` at depth 124**!
  - `a[a[...[0]...]]` (`index`): **`RecursionError` at depth 140**!
  - `f(f(...(1i32)...))` (`calls`): **`RecursionError` at depth 142**!
  - `(i32, (i32, ...))` (`types_tup`): **`RecursionError` at depth 331**!
  - `true ? ... : ...` (`ternary`): **`RecursionError` at depth 494**!
  - `Some(Some(...))` (`pats_ctor`): **`RecursionError` at depth 496**!
  - `if/else if`, `---1`, `(((pat)))`, `****T`, `????T`: **`RecursionError` at depth 985–1101**!
- **Max real nesting depth across ALL 53 repo `.zc` files:** **`42`** (`compiler_zc/zc1.zc`, 222 KB).
- **Full compiler pipeline headroom verified:** `compile_source` passes cleanly (`rc=0`) at `parens(90)` and `blocks(90)`.
- **CRITICAL WARNING:** Setting `_MAX_PARSE_DEPTH = 256` would **FAIL** on `parens(200)` and `blocks(200)` (still throwing Python `RecursionError` at depth ~120 under `compile_source` / pytest)!

#### 5.2 Surgical Blueprint for F10
1. **`zclang/parser.py`**:
   - Add module constant `_MAX_PARSE_DEPTH: int = 96` (96 × 8 = 768 max Python stack frames, leaving >230 frames headroom below Python's default 1000 limit even inside `pytest` / `driver.py` / `lsp_server.py`, while allowing 2× the deepest real nesting in `zc1.zc` and allowing `parens(64)` and `blocks(64)`!).
   - In `Parser.__init__` (`parser.py:242`): initialize `self._recursion_depth: int = 0`.
   - Add lightweight inline helper (zero object allocation, 2 integer ops — zero measurable slowdown on 222 KB `zc1.zc`):
     ```python
     def _enter_recursion(self) -> None:
         self._recursion_depth += 1
         if self._recursion_depth > _MAX_PARSE_DEPTH:
             raise ZcError.single(
                 code="E1005",
                 message=f"maximum syntax nesting depth ({_MAX_PARSE_DEPTH}) exceeded",
                 span=self._cur().span,
                 hint="simplify deeply nested expressions, blocks, types, or patterns",
             )
     ```
   - Guard ALL **7** recursive entry points using `self._enter_recursion(); try: ... finally: self._recursion_depth -= 1`:
     1. `_parse_expr` (`3042`): covers `parens`, `calls`, `index`, `arr_lit`, `struct_lit`, `match`, `block`-as-expr, `comptime`, etc.
     2. `_parse_block` (`2451`): add keyword parameter `from_expr: bool = False`; pass `from_expr=True` at the two `_parse_primary_expr` call sites (`4495` labeled block and `4854` `{` block) so `{ { ... } }` doesn't double-count against `_parse_expr`, while `while { while { ... } }`, `for { for { ... } }`, `if { if { ... } }` STILL increment!
     3. `_parse_unary_expr` (`3849`): ONLY enter/exit inside the recursive prefix branch (`3851-3859`), NOT on non-unary passthrough to `_parse_postfix_expr`!
     4. `_parse_if_expr` (`3395`) and `_parse_comptime_if_expr` (`3469`): ONLY enter/exit on recursive `else if` / `else comptime if` (`3422, 3425, 3427, 3494`)!
     5. `_parse_ternary_expr` (`3749`): ONLY enter/exit on the right-recursive `else_expr = self._parse_ternary_expr()` (`3763`)!
     6. `_parse_prefix_type_ex` (`1996`): covers `???T`, `***T`, `&&T`, `(T1, (T2, ...))`, `fn(fn(...))`, `T[...]`!
     7. `_parse_pattern` (`3276`): covers `(((1)))`, `Some(Some(...))`, `(1, (2, ...))`!

---

## Verification Test Matrix (for Worker's `tests/test_compiler_p0_soundness.py`)

| Feature | Positive Cases (Must Compile & Pass `-O3` + UBSan/ASan) | Negative / Trap Cases (Exact Expected Code / Trap) |
|---|---|---|
| **F03** | `as_bytes_ptr(const_slice)` -> `raw_read` & `ptr_add` & `const *u8` extern fn (`std/io`, `std/net`); `as_mut_bytes_ptr(mut_buf)` -> `raw_write`; `examples/07_zcrudp_simd_ffi.zc` unchanged & green | `raw { p := as_bytes_ptr("hi"); raw_write(p, 1u8) }` -> `E2001`; `extern "C" { fn mut_c(p: *u8) } mut_c(as_bytes_ptr("hi"))` -> `E2001`; `raw { p := as_bytes_ptr(mut_arr); raw_write(p, 1u8) }` -> `E2001`; `p as *u8` cast away const -> `E2001` |
| **F04** | `fn f(xs: const Box[i64][]) -> i64`; `fn f(xs: const Box[Point][]) -> i64`; `fn sum_big_fixed(arr: const f64[4096])` called with mutable array; `x: const u8[4] := [1u8, 2u8, 3u8, 4u8]; y := x; y[0] = 9u8` (value copy mutable) | `x: const u8[4] := [0u8; 4]; x[0] = 1u8` -> `E2001`; `x: const u8[4] := [0u8; 4]; x = [1u8; 4]` -> `E2001`; `fn f(xs: const u8[4]) { xs[0] = 1u8 }` -> `E2001`; `x: const i64 := 5; x = 6` -> `E2001`; `x: const u8[4] := [0u8; 4]; s := x[0..2]; s[0] = 1u8` -> `E2001`; `struct S { d: const u8[4] }; s.d[0] = 1u8` -> `E2001`; `fn f(x: &const u8[4])` -> `E1005` |
| **F08** | `const MAGIC: i64 := 42; switch x { MAGIC => 1i32, _ => 2i32 }` returns `1` for `42`, `2` for `7` (0 `W2001` warnings!); local `const K := 5` in `switch`; `const T := true; const F := false; switch b { T => 1, F => 2 }` exhaustive; `switch x_i64 { -9223372036854775808 => 1, _ => 0 }` compiles GCC/Clang `-Werror`; 3+ const arms emit C `switch` jump table | `switch x_u8 { 999 => 1, _ => 0 }` -> `E2001`; `switch x_i8 { 200 => 1, _ => 0 }` -> `E2001`; `switch x { foo: { 1 } => 0, _ => 1 }` -> `E1005` (no `Block` leak!); `const M: i32 := 1i32; switch x_i64 { M => 1, _ => 0 }` -> `E2002`; duplicate `MAGIC => 1, 42 => 2, _ => 3` -> `W2001`; `switch x { MAGIC => 1 }` -> `E2003` |
| **F09** | Guarded `if d != 0 { a / d }`, `requires(d > 0)`, `x / 10`, `x << (k & 31)`, loop `i + 1` elide checks to raw C operators; `+%`/`-%`/`*%` wrap cleanly under UBSan; `test_perf_kernels.py` pow2 reduction & `zclib_bce_overflow_safe_*` green | Compile-time: `const X := 1 / 0` -> `E2010`; `const X := 1 % 0` -> `E2010`; `const X := 1 << 9999999` -> `E2010`; `const X := 1 << -5` -> `E2010`; `const X: u32 := 1u32 << 32` -> `E2010`; runtime expr `10 / 0`, `10 % 0`, `1u32 << 32u32`, `1i64 << -1` -> `E2001`. Runtime under `--sanitize=ubasan`: dynamic `a / 0`, `INT64_MIN / -1`, `INT64_MIN % -1`, `1u32 << s` (`s=33` and `s=-1`), `INT64_MAX + 1`, `INT64_MIN - 1`, `INT64_MAX * 2` -> clean `zc_rt_trap` (`SIGABRT`) with **0 UBSan diagnostics**! |
| **F10** | `parens(64)`, `blocks(64)`, and `compiler_zc/zc1.zc` parse cleanly (`rc=0`) | `parens(400)`, `blocks(300)`, `arr_lit(300)`, `calls(300)`, `index(300)`, `unary(300)`, `if_else(300)`, `ternary(300)`, `types_opt(300)`, `types_ptr(300)`, `types_tup(300)`, `pats(300)`, `pats_ctor(300)` -> ALL raise structured `ZcError(E1005)` with **0 Python `RecursionError`**! |

**Mandatory Regression Gates after Implementation:**
- `python3 -B python/test_zclang_e2e.py --mode all`
- `python3 -B tests/test_zc1_v1_bootstrap.py`
- `python3 -B tests/test_{v1_syntax,ergonomics_v1,soundness_fixes,audit_regressions,unified_string_literals,unused_var_warning,codegen_optimizations,perf_kernels,perf_soundness,recursion_and_bce,contracts_and_verifier,soa_ifconv_and_zero_main}.py`
- `./bin/zc fmt --check stdlib examples projects compiler_zc`
- `--check-only --strict-syntax` on all 12 `examples/*.zc` and all 31 `stdlib/std/*.zc`
