#!/usr/bin/env python3
"""Reproducible bare-metal ARM64 ELF builder for ZC-OS 1.0 (7/7 subsystems + EL1 MMU Dual-Map)."""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path


def run(cmd: list[str]) -> None:
    print("+", " ".join(cmd), flush=True)
    res = subprocess.run(cmd)
    if res.returncode != 0:
        raise SystemExit(res.returncode)


def main() -> int:
    proj_dir = Path(__file__).resolve().parent
    zc_root = proj_dir.parent.parent
    bm_dir = proj_dir / "baremetal"
    build_dir = proj_dir / "build"
    build_dir.mkdir(parents=True, exist_ok=True)

    cc = shutil.which("aarch64-linux-gnu-gcc") or shutil.which("gcc")
    cxx = shutil.which("aarch64-linux-gnu-g++") or shutil.which("g++")
    ld = shutil.which("aarch64-linux-gnu-ld") or shutil.which("ld")
    if not cc or not cxx or not ld:
        raise SystemExit("Missing ARM64 bare-metal toolchain (gcc/g++/ld)")

    common_c = [
        "-std=c11",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-ffreestanding",
        "-fno-stack-protector",
        "-mgeneral-regs-only",
        "-mstrict-align",
        "-DZCOS_BAREMETAL=1",
        f"-I{zc_root / 'csrc'}",
        f"-I{proj_dir / 'include'}",
    ]
    objs: list[Path] = []

    start_o = build_dir / "bm_start.o"
    run([cc, "-c", str(bm_dir / "start.S"), "-o", str(start_o)])
    objs.append(start_o)

    kmain_o = build_dir / "bm_kmain.o"
    run([cc, *common_c, "-c", str(bm_dir / "kmain.c"), "-o", str(kmain_o)])
    objs.append(kmain_o)

    for rel, name in [
        ("vendor_libs/zc_slab_c/slab.c", "bm_slab.o"),
        ("vendor_libs/zc_vfs_c/vfs.c", "bm_vfs.o"),
        ("vendor_libs/zc_lz4_c/lz4_block.c", "bm_lz4.o"),
        ("vendor_libs/zc_chacha_c/chacha.c", "bm_chacha.o"),
    ]:
        obj = build_dir / name
        run([cc, *common_c, "-c", str(proj_dir / rel), "-o", str(obj)])
        objs.append(obj)

    sched_wrap = build_dir / "bm_sched_wrap.cpp"
    sched_wrap.write_text('extern "C" {\n#include "../vendor_libs/zc_sched_cpp/sched.cpp"\n}\n', encoding="utf-8")
    sched_o = build_dir / "bm_sched.o"
    run(
        [
            cxx,
            "-std=c++17",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-ffreestanding",
            "-fno-stack-protector",
            "-fno-exceptions",
            "-fno-rtti",
            "-mgeneral-regs-only",
            "-mstrict-align",
            "-c",
            str(sched_wrap),
            "-o",
            str(sched_o),
        ]
    )
    objs.append(sched_o)

    elf_out = build_dir / "zcos_kernel.elf"
    run([ld, "-T", str(bm_dir / "linker.ld"), "-o", str(elf_out), *[str(o) for o in objs]])
    print(f"OK: {elf_out} ({elf_out.stat().st_size} bytes)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
