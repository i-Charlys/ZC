#!/usr/bin/env python3
"""ZC-OS 2.0 Reproducible Full Builder (Lifted 31kL Nuklear .zc + ZC Core -> x86-64 & ARM64)."""

from __future__ import annotations

import shutil
import subprocess
import sys
import time
from pathlib import Path

PROJ = Path(__file__).resolve().parent
ZC_ROOT = PROJ.parent.parent
BUILD = PROJ / "build"
SHIM = PROJ / "baremetal" / "shim_inc"
BM = PROJ / "baremetal"
TP = PROJ / "third_party"

sys.path.insert(0, str(ZC_ROOT))
from zclang.c_lift_flat import lift_c_flat_source


def run(cmd: list[str]) -> None:
    print("+", " ".join(cmd), flush=True)
    res = subprocess.run(cmd)
    if res.returncode != 0:
        raise SystemExit(res.returncode)


def generate_shared_zc_c11() -> tuple[Path, Path]:
    BUILD.mkdir(parents=True, exist_ok=True)
    nk_h = TP / "nuklear.h"
    if not nk_h.exists():
        raise SystemExit(f"Missing upstream {nk_h}")

    # 1. Preprocess & lift REAL upstream 31,773-line Nuklear + desktop wrapper -> .zc -> C11
    nk_pre = BUILD / "nuklear_desktop_pre.c"
    nk_zc = BUILD / "nuklear_desktop_lifted.zc"
    nk_c = BUILD / "nuklear_desktop_lifted.c"
    print("=== [1/4] Preprocessing & Lifting upstream Nuklear (31,773 lines) -> .zc ===", flush=True)
    run([
        "gcc", "-E", "-P",
        f"-I{TP}", f"-I{BM}",
        str(PROJ / "desktop_nk" / "zcos_nuklear_app.c"),
        "-o", str(nk_pre),
    ])
    t0 = time.perf_counter()
    zc_src = lift_c_flat_source(nk_pre.read_text(encoding="utf-8"), filename="zcos_nuklear_app.c")
    if "fn main(" not in zc_src:
        zc_src += "\nfn main() -> i32 { return 0 }\n"
    nk_zc.write_text(zc_src, encoding="utf-8")
    print(f"Lifted Nuklear -> {nk_zc.name}: {len(zc_src.splitlines())} .zc lines in {time.perf_counter()-t0:.2f}s", flush=True)

    run([sys.executable, str(ZC_ROOT / "bin" / "zc"), "--emit-c", str(nk_c), str(nk_zc)])

    # 2. Compile canonical --strict-syntax ZC OS Core -> C11
    core_zc = PROJ / "os_zc" / "zcos_core.zc"
    core_c = BUILD / "zcos_core_gen.c"
    print("=== [2/4] Compiling canonical --strict-syntax zcos_core.zc -> C11 ===", flush=True)
    run([sys.executable, str(ZC_ROOT / "bin" / "zc"), "fmt", "--check", str(core_zc)])
    run([sys.executable, str(ZC_ROOT / "bin" / "zc"), "--strict-syntax", "--emit-c", str(core_c), str(core_zc)])

    # Compute exact dynamic ZcFlatMem layout matching c_lift_flat.py inside the 4 MiB BSS arena
    import re
    sp_match = re.search(r"_m\.sp\s*=\s*(\d+)u32", zc_src)
    init_sp = int(sp_match.group(1)) if sp_match else 327680
    static_size = max(0, init_sp - 65536)
    stack_sz = 196608 if static_size <= 65536 else ((static_size + 196608 + 65535) // 65536) * 65536
    stack_limit = max(65536 + stack_sz, 2 * 1024 * 1024)
    heap_base = stack_limit + 65536
    assert init_sp < stack_limit and heap_base < 4 * 1024 * 1024, (init_sp, stack_limit, heap_base)

    # 3. ABI wrappers isolating duplicate static helpers cleanly
    nk_wrap = BUILD / "zcos_nk_wrap.c"
    nk_wrap.write_text(
        f"""/* Auto-generated wrapper exporting lifted Nuklear (.zc) entry points */
#define main zcos_nk_unused_main
#include "nuklear_desktop_lifted.c"
#undef main

static ZcStruct__ZcFlatMem g_bm_flat_m;

int32_t zcos2_nk_boot(void) {{
    memset(&g_bm_flat_m, 0, sizeof(g_bm_flat_m));
    g_bm_flat_m.sp          = {init_sp}u;
    g_bm_flat_m.stack_limit = {stack_limit}u;
    g_bm_flat_m.heap_base   = {heap_base}u;
    g_bm_flat_m.heap_ptr    = {heap_base}u;
    g_bm_flat_m.heap_end    = {heap_base}u;
    g_bm_flat_m.heap_max    = {heap_base}u;
    g_zc_mmu_heap_base      = {heap_base}u;
    zc_fn__zc_flat_init_globals(zc_mmu_arena_base_ptr, &g_bm_flat_m);
    return zc_fn_zcos_nk_init(zc_mmu_arena_base_ptr, &g_bm_flat_m);
}}

int32_t zcos2_nk_step(void) {{
    return zc_fn_zcos_nk_frame(zc_mmu_arena_base_ptr, &g_bm_flat_m);
}}

void *zcos2_nk_io_ptr(void) {{
    uint32_t off = zc_fn_zcos_nk_get_io_addr();
    if ((size_t)off >= ZC_BM_ARENA_BYTES) zc_mmu_trap();
    return (void *)(zc_mmu_arena_base_ptr + off);
}}
""",
        encoding="utf-8",
    )

    core_wrap = BUILD / "zcos_core_wrap.c"
    core_wrap.write_text(
        """/* Auto-generated wrapper exporting canonical zcos_core.zc functions */
#define main zcos_core_unused_main
#include "zcos_core_gen.c"
#undef main

uint32_t zcos2_bg_px(int32_t x, int32_t y) {{ return zc_fn_zcos2_desktop_bg_pixel(x, y); }}
int32_t  zcos2_clamp(int32_t v, int32_t lo, int32_t hi) {{ return zc_fn_zcos2_clamp_i32(v, lo, hi); }}
int64_t  zcos2_calc(int64_t a, int64_t b, int32_t op_char) {{ return zc_fn_zcos2_calc_eval(a, b, op_char); }}
int32_t  zcos2_next_tasks(int32_t cur, int32_t max_t) {{ return zc_fn_zcos2_sched_next_tasks(cur, max_t); }}
int32_t  zcos2_mem_kib(int32_t tasks, int32_t files) {{ return zc_fn_zcos2_mem_used_kib(tasks, files); }}
uint32_t zcos2_crc32_byte(uint32_t acc, uint8_t b) {{ return zc_fn_zcos2_hw_crc32_byte(acc, b); }}
uint32_t zcos2_mix_assoc(uint32_t a, uint32_t b) {{ return zc_fn_zcos2_hw_mix_assoc(a, b); }}
""",
        encoding="utf-8",
    )
    return nk_wrap, core_wrap


def build_x86_64(nk_wrap: Path, core_wrap: Path) -> None:
    print("=== [3/4] Building Bare-Metal x86-64 ELF (Multiboot1 -> Long Mode + Bochs VGA) ===", flush=True)
    xdir = PROJ / "arch_x86_64"
    cflags = [
        "zig", "cc", "-target", "x86_64-freestanding", "-std=c11", "-O2",
        "-ffreestanding", "-fno-stack-protector", "-fno-pic", "-mno-red-zone",
        f"-I{SHIM}", f"-I{BM}", f"-I{BUILD}", f"-I{ZC_ROOT / 'csrc'}",
    ]
    objs = []
    boot_o = BUILD / "x64_boot.o"
    run(["zig", "cc", "-target", "x86_64-freestanding", "-c", str(xdir / "boot_x86_64.S"), "-o", str(boot_o)])
    objs.append(boot_o)

    for src, name in [
        (xdir / "hal_x86_64.c", "x64_hal.o"),
        (BM / "zcos2_runtime.c", "x64_rt.o"),
        (core_wrap, "x64_core.o"),
        (nk_wrap, "x64_nk.o"),
    ]:
        o = BUILD / name
        run([*cflags, "-c", str(src), "-o", str(o)])
        objs.append(o)

    elf64 = BUILD / "zcos_x86_64_64.elf"
    elf32 = BUILD / "zcos_x86_64.elf"
    run(["zig", "ld.lld", "-T", str(xdir / "linker_x86_64.ld"), "-o", str(elf64), *[str(o) for o in objs]])
    objcopy = shutil.which("objcopy") or shutil.which("llvm-objcopy")
    if not objcopy:
        raise SystemExit("Missing objcopy/llvm-objcopy for elf32-i386 Multiboot1 wrap")
    run([objcopy, "-O", "elf32-i386", str(elf64), str(elf32)])
    print(f"OK: {elf32} ({elf32.stat().st_size} bytes)", flush=True)


def build_arm64(nk_wrap: Path, core_wrap: Path) -> None:
    print("=== [4/4] Building Bare-Metal ARM64 ELF (EL1 FP/NEON + ramfb + Virtio-Input) ===", flush=True)
    adir = PROJ / "arch_arm64"
    cc = shutil.which("aarch64-linux-gnu-gcc") or shutil.which("gcc")
    ld = shutil.which("aarch64-linux-gnu-ld") or shutil.which("ld")
    if not cc or not ld:
        raise SystemExit("Missing ARM64 gcc/ld")
    cflags = [
        cc, "-std=c11", "-O2",
        "-ffreestanding", "-fno-stack-protector", "-mstrict-align",
        f"-I{SHIM}", f"-I{BM}", f"-I{BUILD}", f"-I{ZC_ROOT / 'csrc'}",
    ]
    objs = []
    boot_o = BUILD / "a64_boot.o"
    run([cc, "-c", str(adir / "boot_arm64.S"), "-o", str(boot_o)])
    objs.append(boot_o)

    for src, name in [
        (adir / "hal_arm64.c", "a64_hal.o"),
        (BM / "zcos2_runtime.c", "a64_rt.o"),
        (core_wrap, "a64_core.o"),
        (nk_wrap, "a64_nk.o"),
    ]:
        o = BUILD / name
        run([*cflags, "-c", str(src), "-o", str(o)])
        objs.append(o)

    elf = BUILD / "zcos_arm64.elf"
    run([ld, "-T", str(adir / "linker_arm64.ld"), "-o", str(elf), *[str(o) for o in objs]])
    print(f"OK: {elf} ({elf.stat().st_size} bytes)", flush=True)


def main() -> int:
    nk_wrap, core_wrap = generate_shared_zc_c11()
    build_x86_64(nk_wrap, core_wrap)
    build_arm64(nk_wrap, core_wrap)
    print("=== ZC-OS 2.0 BUILD COMPLETE (x86-64 + ARM64) ===", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
