# ZC — Agent Guide (`AGENTS.md`)

ZC is an **anti-OOP, data-oriented, zero-heap** systems language compiling to clean ISO C11, backed by pure Lean 4.36.0 Core formally verified mathematical runtime models and SHA-256 generated validators (with a rigorously tested, unverified Stage-0 Python compiler frontend).
Write the **smallest complete change** that solves the task — never invent abstractions, wrappers, or dependencies nobody asked for.

## Before You Edit

Use ZC's built-in deterministic oracle instead of guessing or grep loops:

```bash
zc query <file.zc> symbols               # All declarations with line spans
zc query <file.zc> similar:<name>        # Check local + stdlib before writing a helper
zc query <file.zc> callers:<fn>          # Find every caller before changing a signature
zc query <file.zc> layout:<Struct>       # Exact layout, byte size, align, bit offsets
zc query <file.zc> effects               # env-elided, raw{}, #[deterministic]
zc query <file.zc> axioms                # Every raw{}, extern, and untriggered shortcut
zc query <file.zc> debt                  # Active // shortcut: <limit>, <when to upgrade>
zc inspect-fn <file.zc> <fn> --json      # Exact C11 ABI prototype, callers, AARA, contracts
zc arxiv <file.zc> [--json]              # Super-Analysis facts & constrained grammar
```

## Rules (Ponytail × Rattle × ZC)

0. **Never cheat a proof or contract**: never get a pass by weakening `ensures`, strengthening `requires`, adding `raw{}`, or adding `extern` axioms unless explicitly asked. If a goal is open, say which one and why.
1. **Reuse first**: check `zc query similar:<term>` and `stdlib/` before adding new helpers.
2. **No bloat**: avoid trivial pass-through wrappers, unused private functions, and premature abstractions.
3. **Never cut safety**: keep `requires(...)`, `ensures(...)`, `T ! E`, `?T`, `raw{}` boundaries, and zero-heap guarantees intact.
4. **Canonical ZC**:
   - No `.is_ok`/`.is_err`/`.is_some`/`.is_none` — use `switch`, `?`, or `??`.
   - Use `|>`, `guard cond else { return ... }`, `expr with { f: v }`, `defer`, `sat_*`/`wrap_*`/`try_*`, and UFCS `v.swizzle(...)` / `idx.swizzle_xor(...)`.
   - Compiler oracle/verifier modules (`zclang/oracle.py`, `zclang/arxiv_engines.py`, `zclang/nnue_q20.py`) stay **pure stdlib, zero-float**.
5. **Document shortcuts**: `// shortcut: <limit>, <when to upgrade>` (always include the upgrade trigger).
6. **Leave a small check**: non-trivial logic needs a `requires`/`ensures`, `assert(...)`, or `test_*` caller.

See [skills/zc/SKILL.md](skills/zc/SKILL.md) (Agent Skills format) and [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md).

## Verify Before Finishing

```bash
zc --check-only --lean <file.zc>        # or: zc lean <file.zc> --level=lite|full|ultra
python3 -B tests/test_ai_oracle_cli.py
python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --check-docs-truth
```
