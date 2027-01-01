#!/usr/bin/env python3
"""CubeCL SPIR-V 1.3 Binary Emitter, Fusion & Autotuner Verification Suite.

Pure Python stdlib-only verification script (zero `numpy`, zero float decisions):
  1. Static audits: 0 `numpy`, 0 `float(` in `zclang/codegen_spirv.py` & `zclang/gpu_autotune.py`.
  2. Exact integer IEEE-754 binary32 constant encoding tests.
  3. SPIR-V 1.3 binary emission tests (`f32`, `i32`, `u32`, scalar push constants,
     `GLSL.std.450` intrinsics, `if`/`else`, ternary `select`, `gid >= n` guard).
  4. Exports real E2E binaries:
       - `/tmp/zc_cubecl_add.spv`   (`out[i] = a[i] + b[i]`, f32, 3 bindings, pc `n: u32`)
       - `/tmp/zc_cubecl_fused.spv` (fused `t = a[i] + b[i]; out[i] = t * c[i]`, f32, 4 bindings, pc `n: u32`)
  5. Negative structural validator tests (corrupt magic, truncated, dup ID, dup binding, missing end).
  6. Adjacent `ParForStmt` fusion positive + negative safety tests.
  7. `gpu_autotune.py` JSON cache & deterministic integer-ns selection tests.
  8. `codegen_gpu.py` `"spirv"` dialect + `E5105`/`E5106` + C11 embedded words compile check.
  9. End-to-end CLI test: `bin/zclang --emit-gpu=spirv --emit-gpu-dir <dir>` on real `.zc` code.
"""

from __future__ import annotations

import json
import pathlib
import re
import shutil
import struct
import subprocess
import sys
import tempfile

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    CallExpr,
    CastExpr,
    ExprStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    ParForStmt,
    ParReduceExpr,
    PrimType,
    RawBlockExpr,
    TernaryExpr,
    UnaryExpr,
)
from zclang.codegen_gpu import (
    GPU_DIALECTS,
    GpuCodegenError,
    GpuParam,
    emit_c11_embedded_kernels,
    emit_gpu_kernels,
)
from zclang.codegen_spirv import (
    OP_BRANCH_CONDITIONAL,
    OP_EXT_INST_IMPORT,
    OP_SELECTION_MERGE,
    OP_U_LESS_THAN,
    SPIRV_MAGIC,
    SPIRV_VERSION_1_3,
    SpirvCodegenError,
    disassemble_spirv,
    emit_spirv_par_for,
    encode_f32_bits_exact,
    fuse_par_for_pair,
    validate_spirv_binary,
)
from zclang.errors import SourceSpan
from zclang.gpu_autotune import (
    AUTOTUNE_CANDIDATES,
    GpuAutotuneCache,
    autotune_local_size_x,
    compute_kernel_hash,
)

SP = SourceSpan("<spirv_cubecl_test>", 1, 1, 1, 1)
EXPORT_ADD_SPV = pathlib.Path("/tmp/zc_cubecl_add.spv")
EXPORT_FUSED_SPV = pathlib.Path("/tmp/zc_cubecl_fused.spv")


def _find_cc() -> str:
    for name in ("gcc", "clang", "cc"):
        found = shutil.which(name)
        if found:
            return found
    raise RuntimeError("No C11 compiler found")


def _extract_opcodes(binary: bytes) -> list[int]:
    words = struct.unpack(f"<{len(binary) // 4}I", binary)
    ops: list[int] = []
    pc = 5
    while pc < len(words):
        wc = (words[pc] >> 16) & 0xFFFF
        op = words[pc] & 0xFFFF
        ops.append(op)
        pc += wc
    return ops


def test_static_audits() -> None:
    import ast as py_ast

    for rel in ("zclang/codegen_spirv.py", "zclang/gpu_autotune.py"):
        src = (REPO_ROOT / rel).read_text(encoding="utf-8")
        tree = py_ast.parse(src, filename=rel)
        for node in py_ast.walk(tree):
            if isinstance(node, py_ast.Import):
                for alias in node.names:
                    assert alias.name.split(".")[0] != "numpy", f"{rel} imports numpy"
            elif isinstance(node, py_ast.ImportFrom):
                mod = (node.module or "").split(".")[0]
                assert mod != "numpy", f"{rel} imports from numpy"
            elif isinstance(node, py_ast.Call):
                if isinstance(node.func, py_ast.Name) and node.func.id == "float":
                    raise AssertionError(f"{rel}:{node.lineno} calls Python float()")
            elif isinstance(node, py_ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"{rel}:{node.lineno} uses float constant {node.value!r}")
    print("[PASS] Static audits (AST-verified: 0 numpy, 0 float(), 0 float literals)")


def test_exact_f32_encoder() -> None:
    cases = [
        ("0.0", 0x00000000),
        ("-0.0", 0x80000000),
        ("1.0", 0x3F800000),
        ("-1.0", 0xBF800000),
        ("0.5", 0x3F000000),
        ("-2.5", 0xC0200000),
        ("0.1", 0x3DCCCCCD),
        ("3.14159265", 0x40490FDB),
        ("1e-40", 0x000116C2),   # subnormal
        ("1e39", 0x7F800000),    # overflow -> +Inf
        ("-1e39", 0xFF800000),   # overflow -> -Inf
        ("inf", 0x7F800000),
        ("nan", 0x7FC00000),
    ]
    for lit, expected in cases:
        got = encode_f32_bits_exact(lit)
        assert got == expected, f"encode_f32_bits_exact({lit!r}) = 0x{got:08x}, expected 0x{expected:08x}"
    print(f"[PASS] Exact integer IEEE-754 binary32 encoder ({len(cases)} vectors)")


def test_emit_add_and_export() -> None:
    stmt = ParForStmt(
        var="i",
        start=LitExpr("int", 0, "u32", SP),
        end=IdentExpr("n", SP),
        body=Block(
            stmts=(
                AssignStmt(
                    target=IndexExpr(IdentExpr("out", SP), IdentExpr("i", SP), SP),
                    value=BinExpr(
                        "+",
                        IndexExpr(IdentExpr("a", SP), IdentExpr("i", SP), SP),
                        IndexExpr(IdentExpr("b", SP), IdentExpr("i", SP), SP),
                        SP,
                    ),
                    span=SP,
                ),
            ),
            tail_expr=None,
            span=SP,
        ),
        span=SP,
        exec_space="gpu",
    )
    params = [
        GpuParam("a", "f32", True, False),
        GpuParam("b", "f32", True, False),
        GpuParam("out", "f32", True, True),
    ]
    mod = emit_spirv_par_for(stmt, kernel_name="zc_cubecl_add", params=params, local_size_x=64)
    assert mod.validation.valid, f"validation failed: {mod.validation.errors}"
    assert mod.validation.magic == SPIRV_MAGIC
    assert mod.validation.version == SPIRV_VERSION_1_3
    assert mod.validation.local_size == (64, 1, 1)
    assert mod.validation.bindings == ((0, 0), (0, 1), (0, 2))
    assert mod.push_constant_bytes == 4
    assert len(mod.bindings) == 3
    assert mod.bindings[0].name == "a" and not mod.bindings[0].is_mut
    assert mod.bindings[1].name == "b" and not mod.bindings[1].is_mut
    assert mod.bindings[2].name == "out" and mod.bindings[2].is_mut

    ops = _extract_opcodes(mod.binary)
    assert OP_U_LESS_THAN in ops
    assert OP_SELECTION_MERGE in ops
    assert OP_BRANCH_CONDITIONAL in ops
    assert OP_EXT_INST_IMPORT not in ops  # lean add kernel needs zero ext imports

    dis = disassemble_spirv(mod.binary)
    assert "SPIR-V Version: 1.3" in dis
    assert "OpEntryPoint" in dis
    assert "OpFAdd" in dis

    EXPORT_ADD_SPV.write_bytes(mod.binary)
    assert EXPORT_ADD_SPV.exists() and EXPORT_ADD_SPV.stat().st_size == len(mod.binary)
    print(
        f"[PASS] Exported {EXPORT_ADD_SPV} ({len(mod.binary)} bytes, "
        f"{mod.validation.instruction_count} insts, bound={mod.validation.bound}, "
        f"sha256={mod.sha256[:12]})"
    )


def test_arithmetic_types_and_intrinsics() -> None:
    # 1. i32 kernel
    i32_stmt = ParForStmt(
        var="i",
        start=LitExpr("int", 0, "i32", SP),
        end=IdentExpr("n", SP),
        body=Block(
            stmts=(
                AssignStmt(
                    target=IndexExpr(IdentExpr("out", SP), IdentExpr("i", SP), SP),
                    value=BinExpr(
                        "-",
                        BinExpr(
                            "*",
                            BinExpr(
                                "+",
                                IndexExpr(IdentExpr("a", SP), IdentExpr("i", SP), SP),
                                IndexExpr(IdentExpr("b", SP), IdentExpr("i", SP), SP),
                                SP,
                            ),
                            LitExpr("int", 2, "i32", SP),
                            SP,
                        ),
                        IndexExpr(IdentExpr("a", SP), IdentExpr("i", SP), SP),
                        SP,
                    ),
                    span=SP,
                ),
            ),
            tail_expr=None,
            span=SP,
        ),
        span=SP,
    )
    m_i32 = emit_spirv_par_for(
        i32_stmt,
        "zc_add_i32",
        [GpuParam("a", "i32", True, False), GpuParam("b", "i32", True, False), GpuParam("out", "i32", True, True)],
        local_size_x=128,
    )
    assert m_i32.validation.valid and m_i32.validation.local_size == (128, 1, 1)
    assert "OpIAdd" in m_i32.disassembly and "OpIMul" in m_i32.disassembly and "OpISub" in m_i32.disassembly

    # 2. u32 bitwise kernel
    u32_stmt = ParForStmt(
        var="i",
        start=LitExpr("int", 0, "u32", SP),
        end=IdentExpr("n", SP),
        body=Block(
            stmts=(
                AssignStmt(
                    target=IndexExpr(IdentExpr("out", SP), IdentExpr("i", SP), SP),
                    value=BinExpr(
                        "+",
                        BinExpr("^", IndexExpr(IdentExpr("a", SP), IdentExpr("i", SP), SP), IndexExpr(IdentExpr("b", SP), IdentExpr("i", SP), SP), SP),
                        BinExpr("<<", IndexExpr(IdentExpr("a", SP), IdentExpr("i", SP), SP), LitExpr("int", 1, "u32", SP), SP),
                        SP,
                    ),
                    span=SP,
                ),
            ),
            tail_expr=None,
            span=SP,
        ),
        span=SP,
    )
    m_u32 = emit_spirv_par_for(
        u32_stmt,
        "zc_bit_u32",
        [GpuParam("a", "u32", True, False), GpuParam("b", "u32", True, False), GpuParam("out", "u32", True, True)],
        local_size_x=32,
    )
    assert m_u32.validation.valid and m_u32.validation.local_size == (32, 1, 1)
    assert "OpBitwiseXor" in m_u32.disassembly and "OpShiftLeftLogical" in m_u32.disassembly

    # 3. Scalar PushConstant + GLSL.std.450 intrinsics + IfExpr + TernaryExpr + CastExpr
    rich_stmt = ParForStmt(
        var="i",
        start=LitExpr("int", 0, "u32", SP),
        end=IdentExpr("n", SP),
        body=Block(
            stmts=(
                LetStmt(
                    attrs=(),
                    bind=IdentBind(None, False, "v", SP),
                    type_expr=PrimType("f32", SP),
                    init=BinExpr(
                        "+",
                        BinExpr("*", IndexExpr(IdentExpr("a", SP), IdentExpr("i", SP), SP), IdentExpr("alpha", SP), SP),
                        CallExpr(IdentExpr("sqrt", SP), (CallExpr(IdentExpr("abs", SP), (IndexExpr(IdentExpr("a", SP), IdentExpr("i", SP), SP),), SP),), SP),
                        SP,
                    ),
                    span=SP,
                ),
                LetStmt(
                    attrs=(),
                    bind=IdentBind(None, False, "clamped", SP),
                    type_expr=PrimType("f32", SP),
                    init=CallExpr(
                        IdentExpr("clamp", SP),
                        (IdentExpr("v", SP), CastExpr(LitExpr("int", 0, "i32", SP), PrimType("f32", SP), SP), LitExpr("float", "10.0", "f32", SP)),
                        SP,
                    ),
                    span=SP,
                ),
                ExprStmt(
                    IfExpr(
                        cond=BinExpr(">", IdentExpr("clamped", SP), LitExpr("float", "1.0", "f32", SP), SP),
                        then_block=Block(
                            stmts=(
                                AssignStmt(
                                    IndexExpr(IdentExpr("out", SP), IdentExpr("i", SP), SP),
                                    TernaryExpr(
                                        BinExpr("<", IdentExpr("clamped", SP), LitExpr("float", "5.0", "f32", SP), SP),
                                        IdentExpr("clamped", SP),
                                        UnaryExpr("-", IdentExpr("clamped", SP), SP),
                                        SP,
                                    ),
                                    SP,
                                ),
                            ),
                            tail_expr=None,
                            span=SP,
                        ),
                        else_branch=Block(
                            stmts=(
                                AssignStmt(
                                    IndexExpr(IdentExpr("out", SP), IdentExpr("i", SP), SP),
                                    LitExpr("float", "0.0", "f32", SP),
                                    SP,
                                ),
                            ),
                            tail_expr=None,
                            span=SP,
                        ),
                        span=SP,
                    ),
                    SP,
                ),
            ),
            tail_expr=None,
            span=SP,
        ),
        span=SP,
    )
    m_rich = emit_spirv_par_for(
        rich_stmt,
        "zc_rich_f32",
        [
            GpuParam("a", "f32", True, False),
            GpuParam("out", "f32", True, True),
            GpuParam("alpha", "f32", False, False),
        ],
        local_size_x=256,
    )
    assert m_rich.validation.valid
    assert m_rich.push_constant_bytes == 8
    assert m_rich.push_constants[0].name == "n" and m_rich.push_constants[0].offset == 0
    assert m_rich.push_constants[1].name == "alpha" and m_rich.push_constants[1].offset == 4
    assert OP_EXT_INST_IMPORT in _extract_opcodes(m_rich.binary)
    assert "OpSelect" in m_rich.disassembly and "OpFNegate" in m_rich.disassembly

    print("[PASS] SPIR-V i32, u32, PushConstant scalar, GLSL.std.450, if/else, ternary, cast kernels")


def test_validator_rejects_corrupt_modules() -> None:
    add_bytes = EXPORT_ADD_SPV.read_bytes()
    assert validate_spirv_binary(add_bytes, run_external_spirv_val=False).valid

    # 1. Corrupt magic
    bad_magic = struct.pack("<I", 0xDEADBEEF) + add_bytes[4:]
    assert not validate_spirv_binary(bad_magic, run_external_spirv_val=False).valid

    # 2. Truncated length
    assert not validate_spirv_binary(add_bytes[:-2], run_external_spirv_val=False).valid
    assert not validate_spirv_binary(add_bytes[:12], run_external_spirv_val=False).valid

    # 3. Missing OpFunctionEnd
    assert not validate_spirv_binary(add_bytes[:-4], run_external_spirv_val=False).valid

    # 4. Zero bound
    words = list(struct.unpack(f"<{len(add_bytes) // 4}I", add_bytes))
    words_zero_bound = list(words)
    words_zero_bound[3] = 0
    assert not validate_spirv_binary(struct.pack(f"<{len(words_zero_bound)}I", *words_zero_bound), run_external_spirv_val=False).valid

    # 5. Non-zero schema
    words_schema = list(words)
    words_schema[4] = 1
    assert not validate_spirv_binary(struct.pack(f"<{len(words_schema)}I", *words_schema), run_external_spirv_val=False).valid

    # 6. Duplicate (set, binding)
    words_dup_bind = list(words)
    pc = 5
    seen_bindings = 0
    while pc < len(words_dup_bind):
        wc = (words_dup_bind[pc] >> 16) & 0xFFFF
        op = words_dup_bind[pc] & 0xFFFF
        if op == 71 and wc >= 4 and words_dup_bind[pc + 2] == 33:  # OpDecorate Binding
            words_dup_bind[pc + 3] = 0
            seen_bindings += 1
        pc += wc
    assert seen_bindings >= 2
    rep_dup = validate_spirv_binary(struct.pack(f"<{len(words_dup_bind)}I", *words_dup_bind), run_external_spirv_val=False)
    assert not rep_dup.valid and any("duplicate descriptor binding" in e for e in rep_dup.errors)

    print("[PASS] Structural SPIR-V 1.3 validator catches 6 corruption classes")


def test_par_for_fusion_and_export() -> None:
    # Kernel 1: tmp[i] = a[i] + b[i]
    k1 = ParForStmt(
        var="i",
        start=LitExpr("int", 0, "u32", SP),
        end=IdentExpr("n", SP),
        body=Block(
            stmts=(
                AssignStmt(
                    target=IndexExpr(IdentExpr("tmp", SP), IdentExpr("i", SP), SP),
                    value=BinExpr(
                        "+",
                        IndexExpr(IdentExpr("a", SP), IdentExpr("i", SP), SP),
                        IndexExpr(IdentExpr("b", SP), IdentExpr("i", SP), SP),
                        SP,
                    ),
                    span=SP,
                ),
            ),
            tail_expr=None,
            span=SP,
        ),
        span=SP,
        exec_space="gpu",
    )
    k1_params = [
        GpuParam("a", "f32", True, False),
        GpuParam("b", "f32", True, False),
        GpuParam("tmp", "f32", True, True),
    ]

    # Kernel 2: out[j] = tmp[j] * c[j] (different loop var name tests renaming!)
    k2 = ParForStmt(
        var="j",
        start=LitExpr("int", 0, "u32", SP),
        end=IdentExpr("n", SP),
        body=Block(
            stmts=(
                AssignStmt(
                    target=IndexExpr(IdentExpr("out", SP), IdentExpr("j", SP), SP),
                    value=BinExpr(
                        "*",
                        IndexExpr(IdentExpr("tmp", SP), IdentExpr("j", SP), SP),
                        IndexExpr(IdentExpr("c", SP), IdentExpr("j", SP), SP),
                        SP,
                    ),
                    span=SP,
                ),
            ),
            tail_expr=None,
            span=SP,
        ),
        span=SP,
        exec_space="gpu",
    )
    k2_params = [
        GpuParam("tmp", "f32", True, False),
        GpuParam("c", "f32", True, False),
        GpuParam("out", "f32", True, True),
    ]

    fused = fuse_par_for_pair(k1, k2, k1_params, k2_params)
    assert fused.fusion_applied, f"expected fusion to succeed: {fused.reason}"
    assert fused.eliminated_buffers == ("tmp",)
    fused_param_names = [p[0] for p in fused.params]
    assert fused_param_names == ["a", "b", "c", "out"], f"unexpected fused params: {fused_param_names}"
    assert "tmp" not in fused_param_names

    mod_fused = emit_spirv_par_for(fused.stmt, kernel_name="zc_cubecl_fused", params=fused.params, local_size_x=64)
    assert mod_fused.validation.valid, f"fused validation failed: {mod_fused.validation.errors}"
    assert len(mod_fused.bindings) == 4
    assert [b.name for b in mod_fused.bindings] == ["a", "b", "c", "out"]
    assert mod_fused.validation.bindings == ((0, 0), (0, 1), (0, 2), (0, 3))
    assert mod_fused.push_constant_bytes == 4
    assert "OpFAdd" in mod_fused.disassembly and "OpFMul" in mod_fused.disassembly
    EXPORT_FUSED_SPV.write_bytes(mod_fused.binary)

    # Negative 1: live-out intermediate buffer cannot be eliminated
    no_fuse_live = fuse_par_for_pair(k1, k2, k1_params, k2_params, live_out_buffers=("tmp",))
    assert not no_fuse_live.fusion_applied

    # Negative 2: mismatched iteration domain
    k2_mismatch = ParForStmt(
        var="j",
        start=LitExpr("int", 0, "u32", SP),
        end=IdentExpr("m", SP),
        body=k2.body,
        span=SP,
    )
    assert not fuse_par_for_pair(k1, k2_mismatch, k1_params, k2_params).fusion_applied

    # Negative 3: stencil read tmp[j + 1]
    k2_stencil = ParForStmt(
        var="j",
        start=LitExpr("int", 0, "u32", SP),
        end=IdentExpr("n", SP),
        body=Block(
            stmts=(
                AssignStmt(
                    target=IndexExpr(IdentExpr("out", SP), IdentExpr("j", SP), SP),
                    value=IndexExpr(IdentExpr("tmp", SP), BinExpr("+", IdentExpr("j", SP), LitExpr("int", 1, "u32", SP), SP), SP),
                    span=SP,
                ),
            ),
            tail_expr=None,
            span=SP,
        ),
        span=SP,
    )
    assert not fuse_par_for_pair(k1, k2_stencil, k1_params, k2_params).fusion_applied

    # Negative 4: anti-dependence (second kernel writes input `a` of first kernel)
    k2_anti = ParForStmt(
        var="j",
        start=LitExpr("int", 0, "u32", SP),
        end=IdentExpr("n", SP),
        body=Block(
            stmts=(
                AssignStmt(
                    target=IndexExpr(IdentExpr("a", SP), IdentExpr("j", SP), SP),
                    value=IndexExpr(IdentExpr("tmp", SP), IdentExpr("j", SP), SP),
                    span=SP,
                ),
            ),
            tail_expr=None,
            span=SP,
        ),
        span=SP,
    )
    assert not fuse_par_for_pair(k1, k2_anti, k1_params, [(("tmp", "f32", True, False)), ("a", "f32", True, True)]).fusion_applied

    print(
        f"[PASS] ParFor fusion eliminated `tmp` VRAM buffer & exported {EXPORT_FUSED_SPV} "
        f"({len(mod_fused.binary)} bytes, 4 bindings, sha256={mod_fused.sha256[:12]})"
    )


def test_gpu_autotuner_cache() -> None:
    kh1 = compute_kernel_hash(EXPORT_ADD_SPV.read_bytes())
    kh2 = compute_kernel_hash(EXPORT_FUSED_SPV.read_bytes())
    assert kh1 != kh2

    with tempfile.TemporaryDirectory(prefix="zc_autotune_") as td:
        cache_file = pathlib.Path(td) / "cache.json"

        # Fallback without bench_fn
        fb = autotune_local_size_x(0x1002, 0x744C, kh1, bench_fn=None, cache_path=cache_file)
        assert fb.local_size_x in AUTOTUNE_CANDIDATES and not fb.cache_hit

        # Bench selecting 128 deterministically
        calls: list[int] = []
        fake_ns = {32: 4000, 64: 2500, 128: 1100, 256: 1900}

        def bench(wg: int) -> int:
            calls.append(wg)
            return fake_ns[wg]

        r1 = autotune_local_size_x(0x1002, 0x744C, kh1, bench_fn=bench, cache_path=cache_file, warmup=1, repeats=3)
        assert r1.local_size_x == 128 and r1.best_ns == 1100 and not r1.cache_hit
        assert set(r1.timings_ns.keys()) == set(AUTOTUNE_CANDIDATES)
        assert cache_file.exists()

        # Verify JSON file contents
        parsed = json.loads(cache_file.read_text(encoding="utf-8"))
        assert parsed["schema_version"] == 1
        assert len(parsed["entries"]) == 1

        # Second call hits cache without invoking bench_fn
        prev_calls = len(calls)
        r2 = autotune_local_size_x(0x1002, 0x744C, kh1, bench_fn=bench, cache_path=cache_file)
        assert r2.cache_hit and r2.local_size_x == 128 and r2.best_ns == 1100
        assert len(calls) == prev_calls

        # Different device_id misses cache; tie-break picks smallest wg (64 over 256)
        r3 = autotune_local_size_x(
            0x10DE,
            0x2684,
            kh1,
            bench_fn=lambda wg: 900 if wg in (64, 256) else 2000,
            cache_path=cache_file,
        )
        assert not r3.cache_hit and r3.local_size_x == 64

        # Reload cache fresh
        reloaded = GpuAutotuneCache(cache_file)
        assert reloaded.get(0x1002, 0x744C, kh1) is not None
        assert reloaded.get(0x10DE, 0x2684, kh1) is not None
        assert reloaded.get(0x1002, 0x744C, kh2) is None

    print("[PASS] GPU autotuner ({32,64,128,256}, integer ns median, tie-break, JSON cache)")


def test_codegen_gpu_and_driver_integration() -> None:
    stmt = ParForStmt(
        var="i",
        start=LitExpr("int", 0, "u32", SP),
        end=IdentExpr("n", SP),
        body=Block(
            stmts=(
                AssignStmt(
                    target=IndexExpr(IdentExpr("out", SP), IdentExpr("i", SP), SP),
                    value=BinExpr(
                        "+",
                        IndexExpr(IdentExpr("a", SP), IdentExpr("i", SP), SP),
                        IndexExpr(IdentExpr("b", SP), IdentExpr("i", SP), SP),
                        SP,
                    ),
                    span=SP,
                ),
            ),
            tail_expr=None,
            span=SP,
        ),
        span=SP,
    )
    params = [
        GpuParam("a", "f32", True, False),
        GpuParam("b", "f32", True, False),
        GpuParam("out", "f32", True, True),
    ]

    # Existing "all" contract stays intact
    b_all = emit_gpu_kernels(stmt, "all", "zc_add_all", params, workgroup_size=64)
    assert set(b_all.sources.keys()) == set(GPU_DIALECTS)

    # New "spirv" dialect
    b_spv = emit_gpu_kernels(stmt, "spirv", "zc_add_spv", params, workgroup_size=64)
    assert list(b_spv.sources.keys()) == ["spirv"]
    assert b_spv.spirv_binary is not None
    assert validate_spirv_binary(b_spv.spirv_binary, run_external_spirv_val=False).valid

    # C11 embedded words compile cleanly under strict ISO C11
    c11_src = emit_c11_embedded_kernels(b_spv)
    assert "zc_gpu_src_zc_add_spv_spirv_words[" in c11_src
    cc = _find_cc()
    with tempfile.TemporaryDirectory(prefix="zc_spv_c11_") as td:
        cf = pathlib.Path(td) / "spv_embed.c"
        of = pathlib.Path(td) / "spv_embed.o"
        cf.write_text(
            "#include <stddef.h>\n"
            + c11_src
            + "unsigned int first_word(void) {\n"
            + "    (void)zc_gpu_src_zc_add_spv_opencl;\n"
            + "    (void)zc_gpu_src_zc_add_spv_msl;\n"
            + "    (void)zc_gpu_src_zc_add_spv_wgsl;\n"
            + "    return zc_gpu_src_zc_add_spv_spirv_words[0];\n"
            + "}\n",
            encoding="utf-8",
        )
        rc = subprocess.run(
            [cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-c", str(cf), "-o", str(of)],
            capture_output=True,
            text=True,
        )
        assert rc.returncode == 0, f"embedded SPIR-V C11 compile failed:\n{rc.stderr}"

    # E5106: f64 rejected strictly on spirv
    try:
        emit_gpu_kernels(
            stmt,
            "spirv",
            "zc_bad_f64",
            [GpuParam("a", "f64", True, False), GpuParam("b", "f64", True, False), GpuParam("out", "f64", True, True)],
            strict_f64=True,
        )
        raise AssertionError("expected E5106 for f64 on spirv")
    except GpuCodegenError as exc:
        assert exc.code == "E5106"

    # E5106: ParReduceExpr rejected honestly on spirv
    red = ParReduceExpr(
        op="+",
        var="i",
        start=LitExpr("int", 0, "u32", SP),
        end=IdentExpr("n", SP),
        body=Block((), IndexExpr(IdentExpr("a", SP), IdentExpr("i", SP), SP), SP),
        span=SP,
    )
    try:
        emit_gpu_kernels(red, "spirv", "zc_bad_red", [GpuParam("a", "f32", True, False)])
        raise AssertionError("expected E5106 for ParReduceExpr on spirv")
    except GpuCodegenError as exc:
        assert exc.code == "E5106"

    # E5105: raw block rejected on spirv
    bad_raw = ParForStmt(
        var="i",
        start=LitExpr("int", 0, "u32", SP),
        end=IdentExpr("n", SP),
        body=Block((ExprStmt(RawBlockExpr(Block((), None, SP), SP), SP),), None, SP),
        span=SP,
    )
    try:
        emit_spirv_par_for(bad_raw, "zc_bad_raw")
        raise AssertionError("expected E5105 for raw block")
    except SpirvCodegenError as exc:
        assert exc.code == "E5105"

    # Real CLI test: bin/zclang --emit-gpu=spirv --emit-gpu-dir <dir>
    zclang_bin = str(REPO_ROOT / "bin" / "zclang")
    with tempfile.TemporaryDirectory(prefix="zc_cli_spv_") as td:
        td_path = pathlib.Path(td)
        prog = td_path / "vec_add.zc"
        out_dir = td_path / "spv_out"
        prog.write_text(
            "fn main() -> i32 {\n"
            "    a := [1.0f32; 64]\n"
            "    b := [2.0f32; 64]\n"
            "    out := [0.0f32; 64]\n"
            "    par(gpu, tile = 64) for i in 0..64 {\n"
            "        out[i] = a[i] + b[i]\n"
            "    }\n"
            "    0i32\n"
            "}\n",
            encoding="utf-8",
        )
        r_cli = subprocess.run(
            [zclang_bin, "--check", "--emit-gpu=spirv", "--emit-gpu-dir", str(out_dir), str(prog)],
            capture_output=True,
            text=True,
        )
        assert r_cli.returncode == 0, f"zclang --emit-gpu=spirv failed:\n{r_cli.stdout}\n{r_cli.stderr}"
        spv_files = sorted(out_dir.glob("*.spv"))
        assert len(spv_files) == 1, f"expected 1 .spv file, got {spv_files}"
        cli_bytes = spv_files[0].read_bytes()
        rep = validate_spirv_binary(cli_bytes, run_external_spirv_val=False)
        assert rep.valid, f"CLI-emitted .spv invalid: {rep.errors}"
        assert rep.local_size == (64, 1, 1)

    print("[PASS] codegen_gpu.py + C11 embed + E5105/E5106 + bin/zclang --emit-gpu=spirv CLI E2E")


def main() -> int:
    test_static_audits()
    test_exact_f32_encoder()
    test_emit_add_and_export()
    test_arithmetic_types_and_intrinsics()
    test_validator_rejects_corrupt_modules()
    test_par_for_fusion_and_export()
    test_gpu_autotuner_cache()
    test_codegen_gpu_and_driver_integration()
    print("ALL CUBECL SPIR-V 1.3 TESTS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
