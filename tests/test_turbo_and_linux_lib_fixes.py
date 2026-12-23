#!/usr/bin/env python3
"""Regression tests for ZC turbo intrinsics/BCE and Linux v6.12 `lib/` lifter fixes.

Covers:
  1. `ctz_u64`, `clz_u64`, and `mulhi_u64` builtins: exact edge cases (0, 1, 1<<63,
     full 128-bit high product) compiled with `--strict-syntax` + GCC `-Wpedantic -Werror`
     and executed.
  2. Static bounds-check elision: `0` occurrences of `zc_rt_check_idx` in emitted C11
     for `zc_sched_o1.zc`, `zc_slab_lockfree.zc`, and a standalone clamp pattern
     `if idx >= 40u32 { idx = 20u32 }`.
  3. `CBuiltinTypesCompatible` + `CBuiltinChooseExpr` (including an intentionally
     incompatible untaken branch mimicking Linux `lib/{bsearch,kfifo,rbtree,crc32}.c`)
     lifted in `extern_mode="abi"`, formatted, compiled with `--strict-syntax --emit-lib`,
     and executed under GCC `-std=c11 -O2 -Wall -Wextra -Werror`.
  4. `void`-typed local/extern dummy variables (`BUILD_BUG_ON` / `__compiletime_assert_*`
     mimicking `lib/{hexdump,string}.c`) never emit `: void := 0i64` (`E2001`).
  5. Freestanding `-std=c11 -O3 -ffreestanding -DZC_MMU_FREESTANDING -Wall -Wextra -Werror`
     compile of a lifted `lib/sort.c`-style unit against `csrc/zc_mmu_arena.h` and a
     minimal `-nostdinc`-safe `zclang_rt.h` shim.
"""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.c_lift_flat import lift_c_flat_source

ZC_BIN = REPO_ROOT / "bin" / "zc"
CSRC = REPO_ROOT / "csrc"
TURBO_DIR = REPO_ROOT / "projects" / "zc_linux_turbo"
CC = shutil.which("gcc") or shutil.which("cc") or "gcc"

FREESTANDING_RT_SHIM = """#ifndef ZCLANG_RT_FS_TEST_H
#define ZCLANG_RT_FS_TEST_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
extern void *memcpy(void *dst, const void *src, size_t n);
extern void *memset(void *dst, int c, size_t n);
typedef struct ZcRegionStack { uint8_t *base; size_t cap; size_t used; } ZcRegionStack;
typedef struct ZcRtIdxRange { int64_t lo; int64_t hi; bool ok; } ZcRtIdxRange;
#ifndef ZC_RT_LIKELY
#  define ZC_RT_LIKELY(x) __builtin_expect(!!(x), 1)
#endif
#ifndef ZC_RT_UNLIKELY
#  define ZC_RT_UNLIKELY(x) __builtin_expect(!!(x), 0)
#endif
static inline void zc_rt_trap(void) { __builtin_trap(); }
static inline uint64_t zc_rt_check_idx(uint64_t idx, uint64_t len, const char *msg) {
    (void)msg;
    if (ZC_RT_UNLIKELY(idx >= len)) zc_rt_trap();
    return idx;
}
static inline int32_t zc_rt_i32_add_chk(int32_t a, int32_t b) {
    int32_t r = 0;
    if (ZC_RT_UNLIKELY(__builtin_add_overflow(a, b, &r))) zc_rt_trap();
    return r;
}
static inline int32_t zc_rt_i32_sub_chk(int32_t a, int32_t b) {
    int32_t r = 0;
    if (ZC_RT_UNLIKELY(__builtin_sub_overflow(a, b, &r))) zc_rt_trap();
    return r;
}
static inline int32_t zc_rt_i32_mul_chk(int32_t a, int32_t b) {
    int32_t r = 0;
    if (ZC_RT_UNLIKELY(__builtin_mul_overflow(a, b, &r))) zc_rt_trap();
    return r;
}
#endif
"""


def _run(cmd: list[str], *, cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if proc.returncode != 0:
        raise AssertionError(
            f"Command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


class TestTurboAndLinuxLibFixes(unittest.TestCase):
    def test_bitscan_and_mulhi_intrinsics(self) -> None:
        a = 0x123456789ABCDEF1
        b = 0xFEDCBA9876543213
        want_hi = (a * b) >> 64
        zc_src = f"""
fn main() -> i32 {{
    if ctz_u64(0u64) != 64u32 {{
        return 1
    }}
    if ctz_u64(1u64) != 0u32 {{
        return 2
    }}
    if ctz_u64(1u64 << 63u64) != 63u32 {{
        return 3
    }}
    if ctz_u64((1u64 << 41u64) | (1u64 << 17u64)) != 17u32 {{
        return 4
    }}
    if clz_u64(0u64) != 64u32 {{
        return 5
    }}
    if clz_u64(1u64 << 63u64) != 0u32 {{
        return 6
    }}
    if clz_u64(1u64) != 63u32 {{
        return 7
    }}
    if clz_u64(0x000F000000000000u64) != 12u32 {{
        return 8
    }}
    if mulhi_u64(0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64) != 0xFFFFFFFFFFFFFFFEu64 {{
        return 9
    }}
    if mulhi_u64({a}u64, {b}u64) != {want_hi}u64 {{
        return 10
    }}
    return 0
}}
"""
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            zf = td_p / "intr.zc"
            cf = td_p / "intr.c"
            bf = td_p / "intr"
            zf.write_text(zc_src, encoding="utf-8")
            _run([sys.executable, str(ZC_BIN), "--strict-syntax", "--emit-c", str(cf), str(zf)])
            _run([
                CC, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                f"-I{CSRC}", str(cf), "-o", str(bf),
            ])
            _run([str(bf)])

    def test_zero_bounds_checks_on_turbo_and_clamp(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            for name in ("zc_sched_o1.zc", "zc_slab_lockfree.zc"):
                out_c = td_p / f"{Path(name).stem}.c"
                _run([
                    sys.executable, str(ZC_BIN), "--strict-syntax", "--emit-lib",
                    "--emit-c", str(out_c), str(TURBO_DIR / name),
                ])
                c_txt = out_c.read_text(encoding="utf-8")
                self.assertEqual(
                    c_txt.count("zc_rt_check_idx"),
                    0,
                    f"Expected 0 zc_rt_check_idx in {name}, found {c_txt.count('zc_rt_check_idx')}",
                )

            clamp_zc = td_p / "clamp.zc"
            clamp_c = td_p / "clamp.c"
            clamp_zc.write_text(
                """
const TBL: u32[40] := [0u32; 40]

fn lookup_clamped(idx_in: u32) -> u32 {
    idx: u32 := idx_in
    if idx >= 40u32 {
        idx = 20u32
    }
    return TBL[idx as usize]
}
""",
                encoding="utf-8",
            )
            _run([
                sys.executable, str(ZC_BIN), "--strict-syntax", "--emit-lib",
                "--emit-c", str(clamp_c), str(clamp_zc),
            ])
            self.assertEqual(clamp_c.read_text(encoding="utf-8").count("zc_rt_check_idx"), 0)

    def test_builtin_types_compatible_and_choose_expr_lift_and_run(self) -> None:
        c_src = """
typedef unsigned int u32_t;
struct Foo { int x; };

int check_builtins(int a) {
    int same_i = __builtin_types_compatible_p(int, const int);
    int same_u = __builtin_types_compatible_p(unsigned int, u32_t);
    int diff_s = __builtin_types_compatible_p(int, long long);
    int arr_eq = __builtin_types_compatible_p(int[], int[5]);
    /* Untaken branch intentionally calls an undefined/incompatible expression */
    int picked = __builtin_choose_expr(
        __builtin_types_compatible_p(unsigned int, u32_t),
        a + 10,
        ((struct Foo *)0)->x
    );
    int picked_false = __builtin_choose_expr(
        __builtin_types_compatible_p(int, long long),
        ((struct Foo *)0)->x,
        a + 3
    );
    return same_i * 1000 + same_u * 100 + diff_s * 10 + arr_eq + picked + picked_false;
}
"""
        zc_src = lift_c_flat_source(c_src, filename="builtins_probe.c", extern_mode="abi")
        self.assertNotIn("unsupported expression", zc_src)
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            zf = td_p / "builtins_probe.zc"
            cf = td_p / "builtins_probe.c"
            zf.write_text(zc_src, encoding="utf-8")
            _run([sys.executable, str(ZC_BIN), "fmt", "--check", str(zf)])
            _run([
                sys.executable, str(ZC_BIN), "--strict-syntax", "--emit-lib",
                "--emit-c", str(cf), str(zf),
            ])
            # Also verify runtime execution via small C driver
            drv = td_p / "drv.c"
            exe = td_p / "drv"
            drv.write_text(
                f'#include "{cf.name}"\n'
                'int main(void) {\n'
                '    zc_fn__zc_flat_init_globals();\n'
                '    int r = zc_fn_check_builtins(7);\n'
                '    /* 1000 + 100 + 0 + 1 + 17 + 10 = 1128 */\n'
                '    return (r == 1128) ? 0 : 1;\n'
                '}\n',
                encoding="utf-8",
            )
            # Some emitted libs omit _zc_flat_init_globals when there are no globals
            if "zc_fn__zc_flat_init_globals" not in cf.read_text(encoding="utf-8"):
                drv.write_text(
                    f'#include "{cf.name}"\n'
                    'int main(void) {\n'
                    '    int r = zc_fn_check_builtins(7);\n'
                    '    return (r == 1128) ? 0 : 1;\n'
                    '}\n',
                    encoding="utf-8",
                )
            _run([
                CC, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                f"-I{CSRC}", f"-I{td_p}", str(drv), "-o", str(exe),
            ])
            _run([str(exe)])

    def test_void_compiletime_assert_no_e2001(self) -> None:
        c_src = """
extern void __compiletime_assert_global(void);
int f_assert(int x) {
    int ok = ({
        extern void __compiletime_assert_42(void);
        if (0) {
            __compiletime_assert_42();
        }
        x + 1;
    });
    return ok;
}
"""
        zc_src = lift_c_flat_source(c_src, filename="hexdump_probe.c", extern_mode="abi")
        self.assertNotIn(": void :=", zc_src)
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            zf = td_p / "hexdump_probe.zc"
            cf = td_p / "hexdump_probe.c"
            zf.write_text(zc_src, encoding="utf-8")
            _run([sys.executable, str(ZC_BIN), "fmt", "--check", str(zf)])
            _run([
                sys.executable, str(ZC_BIN), "--strict-syntax", "--emit-lib",
                "--emit-c", str(cf), str(zf),
            ])

    def test_freestanding_mmu_arena_lifted_sort_like(self) -> None:
        c_src = """
static int g_swaps = 0;
void tiny_sort(int *arr, int n) {
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (arr[j] < arr[i]) {
                int tmp = arr[i];
                arr[i] = arr[j];
                arr[j] = tmp;
                g_swaps++;
            }
        }
    }
}
"""
        zc_src = lift_c_flat_source(c_src, filename="sort_fs.c", extern_mode="abi")
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            zf = td_p / "sort_fs.zc"
            cf = td_p / "sort_fs.c"
            obj = td_p / "sort_fs.o"
            shim_dir = td_p / "fs_shim"
            shim_dir.mkdir()
            (shim_dir / "zclang_rt.h").write_text(FREESTANDING_RT_SHIM, encoding="utf-8")
            zf.write_text(zc_src, encoding="utf-8")
            _run([sys.executable, str(ZC_BIN), "fmt", "--check", str(zf)])
            _run([
                sys.executable, str(ZC_BIN), "--strict-syntax", "--emit-lib",
                "--emit-c", str(cf), str(zf),
            ])
            _run([
                CC, "-std=c11", "-O3", "-ffreestanding", "-fno-stack-protector",
                "-DZC_MMU_FREESTANDING", "-Wall", "-Wextra", "-Werror",
                f"-I{shim_dir}", f"-I{CSRC}",
                "-c", str(cf), "-o", str(obj),
            ])
            self.assertTrue(obj.is_file() and obj.stat().st_size > 0)

    def test_crc32_turbo_zero_bounds_checks_and_driver_exit_constants(self) -> None:
        import ast
        from zclang import errors as zc_errors

        with tempfile.TemporaryDirectory() as td:
            out_c = Path(td) / "zc_crc32_turbo.c"
            _run([
                sys.executable, str(ZC_BIN), "--strict-syntax", "--emit-lib",
                "--emit-c", str(out_c), str(TURBO_DIR / "zc_crc32_turbo.zc"),
            ])
            c_txt = out_c.read_text(encoding="utf-8")
            self.assertEqual(
                c_txt.count("zc_rt_check_idx"),
                0,
                f"Expected 0 zc_rt_check_idx in zc_crc32_turbo.zc, found {c_txt.count('zc_rt_check_idx')}",
            )

        drv_src = (REPO_ROOT / "zclang" / "driver.py").read_text(encoding="utf-8")
        tree = ast.parse(drv_src)
        defined_exits = {nm for nm in dir(zc_errors) if nm.startswith("EXIT_")}
        # Also include module-level imported/assigned EXIT_* names
        for node in ast.walk(tree):
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load) and node.id.startswith("EXIT_"):
                self.assertIn(node.id, defined_exits, f"undefined EXIT_* constant in driver.py: {node.id}")
        self.assertNotIn("EXIT_PARSE_OR_SYNTAX", drv_src)
        self.assertNotIn("EXIT_CC_FAIL", drv_src)


if __name__ == "__main__":
    unittest.main()
