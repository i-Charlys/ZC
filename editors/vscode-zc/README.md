# ZC Language Extension for VS Code (`editors/vscode-zc`)

Zero-dependency VS Code extension for the **ZC** systems language with live **X-Ray** static analysis powered by `zclang.lsp_server` (pure Python 3 stdlib JSON-RPC 2.0) and canonical formatting powered by `zclang.formatter`.

## Features

- **Full ZC 1.0 / 2.0 Syntax Highlighting**: `packed struct`, `soa struct`, `extern struct`, `cold if`, `hot if`, `switch`, `comptime`, `cimport`, `csource`, `link`, `pipe`, `raw`, arbitrary-width integers `u1..u64` / `i1..i64`, SIMD vectors (`u8x16`, `u8x32`, `f32x8`, ...), wrapping/saturating operators (`+%`, `-%`, `*%`, `+|`, `-|`), `:=`, `=>`, `??`.
- **Live Diagnostics**: Real-time syntax, type, QTT/region (`E3006`/`E3007`), storage fallback (`W4001` `PackedCompact`), and AARA stack-bound (`E5001`/`E5002`/`E5003`) diagnostics with fix hints.
- **Live "X-Ray" Inlay Hints**:
  - Every `fn` displays its static AARA optimality, exact byte bound, and BCE/Farkas bounds-check count (e.g. `// AARA: OPTIMAL (<= 160 B) | BCE: 0 checks`).
  - Every `VarArray` (`u8[..N]` / `vararray`) displays its inferred `O(I)` storage class (`storage: LIFO`, `storage: Bipolar[L]`, `storage: BipolarLane[0:L]`, `storage: Ring`, `storage: PackedCompact [W4001]`).
- **Layout & X-Ray Hover**:
  - Hovering any `struct` / `packed struct` / `extern struct` / `soa struct` displays its layout kind, exact `sizeof` in bytes, bit-widths, alignment order, or conflict-free odd-128B SoA stride.
  - Hovering functions and local variables displays signatures, AARA bounds, inferred types, and storage classes.
- **UFCS-Aware Dot Completion**: Typing `ring.` suggests all struct fields of `RingArq` **plus** all in-scope functions whose first parameter matches `RingArq` labeled `(UFCS fn)`.
- **Go-to-Definition**: Jumps to `fn`, `struct`, `enum`, `const`, `opaque`, fields, enum variants, and local bindings—including across `import`ed files.
- **Canonical Formatting (`zc fmt`)**: Format any `.zc` file on save or via `Format Document`, preserving all `//` and nested `/* ... */` comments.

## Quick Setup (Zero `npm install` Required)

Because `extension.js` speaks JSON-RPC 2.0 directly using Node's built-in `child_process`, no `node_modules` or build step is needed:

1. Symlink or copy `editors/vscode-zc` into your VS Code extensions directory:
   ```bash
   ln -s /path/to/zcmath/editors/vscode-zc ~/.vscode/extensions/zcmath.zc-lang-1.0.0
   ```
   Or open `/path/to/zcmath/editors/vscode-zc` in VS Code and press **F5** to launch an Extension Development Host.
2. Open any `.zc` file inside the `zcmath` workspace.

## Settings

| Setting | Default | Description |
| --- | --- | --- |
| `zc.serverPath` | `""` | Optional path to a `zc` executable (runs `zc lsp`) or `zcmath` repo root. Leave empty to auto-detect. |
| `zc.pythonPath` | `"python3"` | Python 3 interpreter used to run `python3 -B -m zclang.lsp_server`. |
| `zc.inlayHints.enable` | `true` | Toggle live AARA / Storage / BCE X-Ray inlay hints. |

## Running the Server / Formatter Manually

```bash
# Start JSON-RPC 2.0 LSP server on stdio
python3 -B -m zclang.lsp_server

# Format ZC source files (or verify formatting with --check)
python3 -B -m zclang.formatter --check examples/*.zc
```
