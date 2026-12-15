# Dispatch Record — Sub-Orchestrator M1 (`sub_orch_m1_runtime_ram`)

- **Timestamp**: 2026-12-15T20:03:17Z
- **Role**: Sub-Orchestrator M1 — C11 Runtime, Peak-RAM Optimizations, Shim Primitives & Benchmarks
- **Parent Orchestrator**: `3ad5dec40e06d6752b1688e361fbf572`
- **Project Root**: `/home/antigravity/i-Charlys/ZC`
- **State Folder**: `/home/antigravity/i-Charlys/ZC/.agents/teamwork/sub_orch_m1_runtime_ram`
- **Original Request**: `/home/antigravity/i-Charlys/ZC/.agents/teamwork/ORIGINAL_REQUEST.md`
- **Master Plan**: `/home/antigravity/i-Charlys/ZC/PROJECT.md`
- **Guardrails**: `/home/antigravity/i-Charlys/ZC/GEMINI.md`

## Assigned Scope
1. **F15 (P0-15)**: Baseline CI & Build Fixes (`csrc/zc_ai_infer.h:314`, `csrc/test_supercore.c:231`, `tests/test_compiler_core.py:735`).
2. **F27 (Peak-RAM P0)**: Zero-malloc stack-formatted `fwrite` in `zc_std_print_i64` (`csrc/zclang_std_shim.c:250-252`).
3. **F28 (csrc half)**: Selective modular subsystem gating (`-DZC_STD_SELECTIVE` / `-DZC_STD_NEED_*`) in `csrc/zclang_std_shim.c` + top-of-file & handoff mapping table for M3.
4. **F29 (Peak-RAM P1)**: Single-region `ZcSwissMap` + inline lockless fast-path (`csrc/zc_vmem.h`, `csrc/zclang_std_shim_inline.h`), remove eager 96 KiB `memset` in `zc_fbip_slab_init` (`csrc/zc_inplace_mutation.h`), lazy-init `ZcPackBuffer` (`csrc/zc_packed_compact.h`), `zc_boot_arena_carve_aligned` (`csrc/zc_boot_arena.h`).
5. **F23 (Everyday Stdlib C11 Shim Primitives)**: Full ABI in `PROJECT.md § Interface Contracts #2` (`stderr_write`, `stdin_read`, `stdin_read_line`, `env_get`, `cwd`, `exit`, `fs_write_file_bytes` 0-byte, `fs_append_file_bytes`, `fs_remove`, `fs_rename`, `fs_mkdir`, `fs_exists`, `file_{open,read,write,close}`, `sleep_ns`, `wall_clock_ns`, `udp_{bind,send_to,recv_from}_ipv4`, `tcp_{listen_ipv4,accept,connect_ipv4,read,write,close}`) + C11 unit tests.
6. **F30 (Peak-RAM P2)**: Honest Memory Benchmarks (`benchmarks/zc_vs_c_vs_rust.py` with C `wait4`/procfs helper, `C1` fix, dynamic `SwissMap` vs C vs Rust `HashMap`, geometric means & verified empirical data).

## Exclusive Write Ownership
- **ALLOWED**: `csrc/zc_*.h`, `csrc/zclang_std_shim.c`, `csrc/zclang_std_shim_inline.h`, `csrc/test_*.c`, `CMakeLists.txt`, `benchmarks/zc_vs_c_vs_rust.py`, `tests/test_compiler_core.py`
- **FORBIDDEN**: `zclang/*`, `stdlib/*`, `docs/*`, `README.md`, `examples/*`, `tests/e2e_suite/*`, `TEST_INFRA.md`, `TEST_READY.md`, any other file in `tests/`.

## Note on Heartbeat Cron
The `schedule` tool is not present in this subagent's toolset; reactive system notifications handle all subagent completions automatically without polling.
