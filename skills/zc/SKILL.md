---
name: zc
description: Write, check, query, and verify canonical zero-heap ZC programs (.zc files). Use for ZC code, contracts, SIMD/swizzle kernels, C11 bridges, and ZC diagnostics.
license: MIT
---

# ZC Agent Skill

ZC is an **anti-OOP, data-oriented, zero-heap, deterministic** systems language that compiles to strict ISO C11 (GCC, Clang, `zig cc`, CompCert).

## Golden Rule (Non-Negotiable)

Never get a pass by weakening a contract (`ensures`), strengthening a precondition (`requires`), wrapping code in `raw{}`, or adding `extern` axioms unless explicitly asked. If a check or proof fails, state which obligation is open and why.

## Read Before You Edit

Use ZC's deterministic oracle instead of guessing or grep loops:

```bash
zc query <file.zc> symbols               # All declarations & line spans
zc query <file.zc> similar:<name>        # Reuse local + stdlib before writing helpers
zc query <file.zc> callers:<fn>          # Find every caller before changing signatures
zc query <file.zc> layout:<Struct>       # Exact layout, byte size, align, bit offsets
zc query <file.zc> effects               # env-elided, raw{}, #[deterministic]
zc query <file.zc> axioms                # Every raw{}, extern, and untriggered shortcut
zc query <file.zc> debt                  # All // shortcut: <limit>, <when to upgrade>
zc inspect-fn <file.zc> <fn> --json      # Exact C11 ABI prototype, AARA bounds, contracts
zc arxiv <file.zc> [--json]              # Super-Analysis facts & constrained grammar
```

## Canonical ZC Syntax (Habits to Drop)

| Do NOT write | Write instead |
|---|---|
| `r.is_ok` / `r.is_err` | `switch r { Ok(v) => ..., Err(e) => ... }` or `r?` |
| `o.is_some` / `o.is_none` | `switch o { Some(v) => ..., none => ... }` or `o ?? default` |
| uppercase None value | `none` (lowercase value; `None =>` is also accepted in `switch` patterns) |
| `malloc` / heap containers | stack slices, arenas, storage coloring, `VmemVec` |
| implicit lossy casts | `sat_u8` / `wrap_u8` / `try_u8` (UFCS or free call) |
| deep nested `if` exits | `guard cond else { return ... }` |
| manual field copy updates | `expr with { f: v, y }` |
| unguarded `// shortcut: x` | `// shortcut: <limit>, <when to upgrade>` |

## Verification Loop

```bash
zc --check-only --lean=full <file.zc>    # Typecheck + contracts + AARA + Ponytail audit
zc query <file.zc> axioms                # Inspect trusted boundaries
python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --check-docs-truth
```

See [docs/THREAT_MODEL.md](../../docs/THREAT_MODEL.md) for what ZC verifies and what stays in the trusted base.
