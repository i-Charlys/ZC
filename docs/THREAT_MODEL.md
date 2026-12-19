# ZC Threat Model

This document states honestly **what ZC guarantees**, **what is in the trusted base**, and **what is not proved**.

## What a checked ZC build guarantees

Assuming the trusted base below is sound:

- **Zero dynamic heap** in generated C11 and the core C11 runtime headers (`0` calls to `malloc`/`calloc`/`realloc`/`free`, audited statically in CI across all `csrc/*.h` headers and core shims, plus Linux `-Wl,--wrap` abort traps).
- **Static memory & bounds checks**: `E2050` static OOB, `E2012` exclusivity, QTT/region checks (`E3007`), Farkas `par for` data-race freedom (`E5101`), associative monoid checks for `par reduce` (`E5102`), and AARA/RAM budget enforcement (`E5601`).
- **Contract & proof-carrying checks**: `requires(...)`/`ensures(...)` verified via decoupled Farkas and exact rational `LDL^T` SOS checkers; EqSat rewrite traces verified linearly in `O(k)` (`verify_eqsat_proof`).
- **Pure oracle & decision heuristic isolation**: `zclang/oracle.py`, `zclang/arxiv_engines.py`, and `zclang/nnue_q20.py` are pure stdlib Python with **zero floats** and **zero side effects**. The ternary 1.58-bit `zc_nnue_q20.h` runtime is zero-float, zero-malloc, and cannot affect soundness (guarded by the deterministic verifier, Fallback Valve, and strict MDL Gate).

## What is trusted (TCB)

- **Python compiler frontend (`zclang/`)**: rigorously tested end-to-end, **not formally verified** end-to-end.
- **C11 compiler & linker**: GCC, Clang, or `zig cc` are trusted unless you build with `--backend compcert` (CompCert C-to-assembly).
- **C11 runtime headers (`csrc/*.h`)**: tested with `-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG` and ASan/UBSan; Lean 4.36.0 models prove abstract mathematical properties and do **not** establish mechanized equivalence to handwritten C11 code (except the SHA-256 byte-checked generated headers).
- **Lean 4.36.0 Core kernel & standard axioms**: `{propext, Classical.choice, Quot.sound}` only (zero `sorry`/`sorryAx`).

## Foreign code & `raw{}` (trusted axiom boundaries)

Every `extern` declaration and every `raw{}` block is a **trusted boundary**. A false contract on an `extern` function or UB inside `raw{}` voids guarantees for callers.

Audit every boundary in a file with:

```bash
zc query <file.zc> axioms
zc query <file.zc> effects
```

## Known limits

- ZC does **not** prove constant-time execution or resistance to hardware side channels.
- ZC does **not** defend against hostile build scripts, compromised toolchains, or untrusted C libraries.
- `compiler_zc/zc1.zc` is an experimental Stage-1 self-hosting subset (no full safety passes).
- The 1.58-bit Δ-NNUE Q20 rule ranker is strictly an **advisory ordering heuristic** — never a proof oracle.
