# ZC Documentation Index

Start with [syntax.md](syntax.md) if you are new to ZC. The rest of the docs cover interoperability and specialized runtime/compiler engines.

## Where to Start

| Guide | Audience | What It Covers |
| :--- | :--- | :--- |
| **[syntax.md](syntax.md)** | Everyone | Complete language reference: core types, zero-`malloc` memory model, `|>` / `guard` / `with` / `defer` / `errdefer` / `ghost`, contracts, `par for`, relational `table` / `view` / `phase`, and the `zc` CLI. |
| **[bridge.md](bridge.md)** | FFI / Polyglot users | `zc bridge` verified C ↔ Rust ↔ ZC ABI bus, hardened `shm-untrusted` channels (Dual-RNS PolyMAC, anti-TOCTOU), `--auto-plan`, and Java / C# / Go / Python bindings. |
| **[THREAT_MODEL.md](THREAT_MODEL.md)** | Auditors / Security | Honest summary of what ZC guarantees, what stays in the TCB, and `raw{}`/`extern` axiom boundaries (`zc query axioms`). |
| **[../skills/zc/SKILL.md](../skills/zc/SKILL.md)** | AI Coding Agents | Portable Agent Skills file for writing canonical, verified, zero-heap ZC code. |
| **[../README.md](../README.md)** | New visitors | 30-second quickstart, verification matrix (honest trust boundaries), repository layout, and CI commands. |

## Specialized Engines & R&D

| Guide | What It Covers |
| :--- | :--- |
| **[ultra_memory.md](ultra_memory.md)** | Fitting full workloads into `< 64 KiB` RAM (`borrow_dirty` catalytic scratchpad, LOUDS trees, `bitpacked struct`, `zc mem-plan`, `zc pack`, `--tiny`). |
| **[cldms.md](cldms.md)** | The CLDSM mathematical model (tropical-ring DBSP, adelic arithmetic, sub-1-bit codecs, linear resource conservation, Dual-RNS PolyMAC). |
| **[../compiler_zc/README.md](../compiler_zc/README.md)** | Experimental Stage-1 native self-hosted subset compiler (`compiler_zc/zc1.zc`). *(Not the canonical compiler — use `zclang/` / `bin/zc` for production.)* |

## Reading Note: Version Labels in the Repo

You may see labels like `ZC 1.0`, `ZC 2.0`, or `Bridge v2`/`v3` in older notes and CLI flags. They are **feature-generation names**, not separate incompatible languages:

- **Core ZC (`1.0`):** Zero-heap ISO C11 language, canonical `:=` syntax, `&T` references, `T[]` slices, `T ! E`, `comptime`, `cimport`, `fmt`, `lsp`.
- **Relational / Data-Oriented extensions (`2.0`):** Contextual `table`, `state`, `incremental view` (DBSP), and `phase` declarations built directly into the same compiler.
- **Bridge `v2` / `v3`:** `v2` added hardened `shm-untrusted` framing + Dual-RNS PolyMAC + anti-TOCTOU proofs; `v3` added `--auto-plan` and polyglot Java FFM / .NET / Go / Python Arrow PyCapsule emitters.

## Common Gotchas for C / Rust / Python Developers

1. **No OOP, no GC, no Rust `'a` lifetimes:** Memory safety comes from non-null single-level `&T` references, Law of Exclusivity (`E2012`), non-escaping slices (`E3007`), and static bounds proofs — not classes or borrow-checker annotations.
2. **Unpack `T ! E` and `?T` with `switch`, `?`, or `??`:** There is **no** `.is_ok` or `.is_some` field in ZC source code (those exist only in the generated C11 struct).
3. **`&T` auto-dereferences with `.`:** Write `acc.v += 1`, not `*acc = ...`. Explicit dereference (`raw_read` / `raw_write`) is only for raw `*T` pointers inside `raw { ... }`.
4. **Canonical syntax only:** Use `:=`, `const T[]` / `T[]`, `T ! E`, `?T`, `*T`, `switch`, `stop`, `next`, and `.` — never legacy `let`, `mut`, `Slice<T>`, `Result<T, E>`, `match`, `break`, `continue`, or `::`.
