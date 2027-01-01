"""Pure Stdlib SPIR-V 1.3 Binary Emitter, Validator & ParFor Fusion Pass (CubeCL Backend).

Lowers ZcLang `ParForStmt` AST nodes directly into valid little-endian SPIR-V 1.3
binary modules (magic `0x07230203`, version `0x00010300`) with ZERO external
dependencies (`glslc`, `numpy`, or Vulkan SDK are NOT required).

Invariants:
  - Pure Python stdlib only (no `numpy`, no external compiler required).
  - ZERO Python `float()` calls in compiler decisions or literal encoding
    (IEEE-754 binary32 constants are encoded via exact `fractions.Fraction`
    round-to-nearest-even integer arithmetic).
  - Supports `ParForStmt`, `StorageBuffer` descriptor bindings (`set=0, binding=k`),
    `GlobalInvocationId` builtin, `PushConstant` scalar uniform block (`n: u32` at
    offset 0 followed by extra scalar params), `i32`/`u32`/`f32` arithmetic &
    comparisons, casts, ternary `select`, `if`/`else`, `GLSL.std.450` math
    intrinsics (`min`/`max`/`abs`/`sqrt`/`floor`/`ceil`/`clamp`/`sin`/`cos`/`exp`/`log`),
    and the out-of-bounds guard `gid >= n` (emitted as `if (gid < n) { body }`).
  - Pure SSA lowering for `LetStmt` bindings (no unnecessary `Function` stack vars).
  - Adjacent `ParForStmt` compute kernel fusion (`fuse_par_for_pair`) eliminating
    intermediate VRAM `StorageBuffer` allocations when access patterns are pointwise.
  - Built-in structural SPIR-V 1.3 binary validator (`validate_spirv_binary`) plus
    optional `spirv-val` cross-check when present on `PATH`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple, Union

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    BlockYieldStmt,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    Expr,
    ExprStmt,
    FieldExpr,
    IdentBind,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    ForStmt,
    ParForStmt,
    RawBlockExpr,
    ReturnStmt,
    Stmt,
    TernaryExpr,
    UnaryExpr,
)
from zclang.errors import SourceSpan

# ---------------------------------------------------------------------------
# SPIR-V 1.3 Constants (Khronos SPIR-V Unified Specification)
# ---------------------------------------------------------------------------

SPIRV_MAGIC: int = 0x07230203
SPIRV_VERSION_1_3: int = 0x00010300
SPIRV_GENERATOR_ZC: int = 0x5A430001  # 'ZC' v1

# Capabilities
CAP_SHADER: int = 1

# Addressing & Memory Models
ADDR_LOGICAL: int = 0
MEM_GLSL450: int = 1

# Execution Models & Modes
EXEC_MODEL_GLCOMPUTE: int = 5
EXEC_MODE_LOCAL_SIZE: int = 17

# Storage Classes
SC_INPUT: int = 1
SC_UNIFORM: int = 2
SC_OUTPUT: int = 3
SC_WORKGROUP: int = 4
SC_FUNCTION: int = 7
SC_PUSH_CONSTANT: int = 9
SC_STORAGE_BUFFER: int = 12

# Decorations
DEC_BLOCK: int = 2
DEC_ARRAY_STRIDE: int = 6
DEC_BUILTIN: int = 11
DEC_NON_WRITABLE: int = 24
DEC_BINDING: int = 33
DEC_DESCRIPTOR_SET: int = 34
DEC_OFFSET: int = 35

# BuiltIns
BUILTIN_WORKGROUP_ID: int = 26
BUILTIN_LOCAL_INVOCATION_ID: int = 27
BUILTIN_GLOBAL_INVOCATION_ID: int = 28

# Selection Control
SEL_CTRL_NONE: int = 0
FN_CTRL_NONE: int = 0

# Opcodes
OP_NOP: int = 0
OP_NAME: int = 5
OP_EXTENSION: int = 10
OP_EXT_INST_IMPORT: int = 11
OP_EXT_INST: int = 12
OP_MEMORY_MODEL: int = 14
OP_ENTRY_POINT: int = 15
OP_EXECUTION_MODE: int = 16
OP_CAPABILITY: int = 17
OP_TYPE_VOID: int = 19
OP_TYPE_BOOL: int = 20
OP_TYPE_INT: int = 21
OP_TYPE_FLOAT: int = 22
OP_TYPE_VECTOR: int = 23
OP_TYPE_RUNTIME_ARRAY: int = 29
OP_TYPE_STRUCT: int = 30
OP_TYPE_POINTER: int = 32
OP_TYPE_FUNCTION: int = 33
OP_CONSTANT: int = 43
OP_FUNCTION: int = 54
OP_FUNCTION_END: int = 56
OP_VARIABLE: int = 59
OP_LOAD: int = 61
OP_STORE: int = 62
OP_ACCESS_CHAIN: int = 65
OP_DECORATE: int = 71
OP_MEMBER_DECORATE: int = 72
OP_CONVERT_F_TO_U: int = 109
OP_CONVERT_F_TO_S: int = 110
OP_CONVERT_S_TO_F: int = 111
OP_CONVERT_U_TO_F: int = 112
OP_BITCAST: int = 124
OP_S_NEGATE: int = 126
OP_F_NEGATE: int = 127
OP_I_ADD: int = 128
OP_F_ADD: int = 129
OP_I_SUB: int = 130
OP_F_SUB: int = 131
OP_I_MUL: int = 132
OP_F_MUL: int = 133
OP_U_DIV: int = 134
OP_S_DIV: int = 135
OP_F_DIV: int = 136
OP_U_MOD: int = 137
OP_S_REM: int = 138
OP_F_REM: int = 140
OP_LOGICAL_EQUAL: int = 164
OP_LOGICAL_NOT_EQUAL: int = 165
OP_LOGICAL_OR: int = 166
OP_LOGICAL_AND: int = 167
OP_LOGICAL_NOT: int = 168
OP_SELECT: int = 169
OP_I_EQUAL: int = 170
OP_I_NOT_EQUAL: int = 171
OP_U_GREATER_THAN: int = 172
OP_S_GREATER_THAN: int = 173
OP_U_GREATER_THAN_EQUAL: int = 174
OP_S_GREATER_THAN_EQUAL: int = 175
OP_U_LESS_THAN: int = 176
OP_S_LESS_THAN: int = 177
OP_U_LESS_THAN_EQUAL: int = 178
OP_S_LESS_THAN_EQUAL: int = 179
OP_F_ORD_EQUAL: int = 180
OP_F_ORD_NOT_EQUAL: int = 182
OP_F_ORD_LESS_THAN: int = 184
OP_F_ORD_GREATER_THAN: int = 186
OP_F_ORD_LESS_THAN_EQUAL: int = 188
OP_F_ORD_GREATER_THAN_EQUAL: int = 190
OP_SHIFT_RIGHT_LOGICAL: int = 194
OP_SHIFT_RIGHT_ARITHMETIC: int = 195
OP_SHIFT_LEFT_LOGICAL: int = 196
OP_BITWISE_OR: int = 197
OP_BITWISE_XOR: int = 198
OP_BITWISE_AND: int = 199
OP_NOT: int = 200
OP_LOOP_MERGE: int = 246
OP_SELECTION_MERGE: int = 247
OP_LABEL: int = 248
OP_BRANCH: int = 249
OP_BRANCH_CONDITIONAL: int = 250
OP_RETURN: int = 253

# GLSL.std.450 Extended Instruction Numbers
GLSL_FABS: int = 4
GLSL_SABS: int = 5
GLSL_FLOOR: int = 8
GLSL_CEIL: int = 9
GLSL_SIN: int = 13
GLSL_COS: int = 14
GLSL_EXP: int = 27
GLSL_LOG: int = 28
GLSL_SQRT: int = 31
GLSL_FMIN: int = 37
GLSL_UMIN: int = 38
GLSL_SMIN: int = 39
GLSL_FMAX: int = 40
GLSL_UMAX: int = 41
GLSL_SMAX: int = 42
GLSL_FCLAMP: int = 43
GLSL_UCLAMP: int = 44
GLSL_SCLAMP: int = 45

# Result-ID-producing opcodes subset used by our structural validator
_RESULT_OPCODES: Dict[int, int] = {
    OP_EXT_INST_IMPORT: 1,
    OP_EXT_INST: 2,
    OP_TYPE_VOID: 1,
    OP_TYPE_BOOL: 1,
    OP_TYPE_INT: 1,
    OP_TYPE_FLOAT: 1,
    OP_TYPE_VECTOR: 1,
    OP_TYPE_RUNTIME_ARRAY: 1,
    OP_TYPE_STRUCT: 1,
    OP_TYPE_POINTER: 1,
    OP_TYPE_FUNCTION: 1,
    OP_CONSTANT: 2,
    OP_FUNCTION: 2,
    OP_VARIABLE: 2,
    OP_LOAD: 2,
    OP_ACCESS_CHAIN: 2,
    OP_CONVERT_F_TO_U: 2,
    OP_CONVERT_F_TO_S: 2,
    OP_CONVERT_S_TO_F: 2,
    OP_CONVERT_U_TO_F: 2,
    OP_BITCAST: 2,
    OP_S_NEGATE: 2,
    OP_F_NEGATE: 2,
    OP_I_ADD: 2,
    OP_F_ADD: 2,
    OP_I_SUB: 2,
    OP_F_SUB: 2,
    OP_I_MUL: 2,
    OP_F_MUL: 2,
    OP_U_DIV: 2,
    OP_S_DIV: 2,
    OP_F_DIV: 2,
    OP_U_MOD: 2,
    OP_S_REM: 2,
    OP_F_REM: 2,
    OP_LOGICAL_EQUAL: 2,
    OP_LOGICAL_NOT_EQUAL: 2,
    OP_LOGICAL_OR: 2,
    OP_LOGICAL_AND: 2,
    OP_LOGICAL_NOT: 2,
    OP_SELECT: 2,
    OP_I_EQUAL: 2,
    OP_I_NOT_EQUAL: 2,
    OP_U_GREATER_THAN: 2,
    OP_S_GREATER_THAN: 2,
    OP_U_GREATER_THAN_EQUAL: 2,
    OP_S_GREATER_THAN_EQUAL: 2,
    OP_U_LESS_THAN: 2,
    OP_S_LESS_THAN: 2,
    OP_U_LESS_THAN_EQUAL: 2,
    OP_S_LESS_THAN_EQUAL: 2,
    OP_F_ORD_EQUAL: 2,
    OP_F_ORD_NOT_EQUAL: 2,
    OP_F_ORD_LESS_THAN: 2,
    OP_F_ORD_GREATER_THAN: 2,
    OP_F_ORD_LESS_THAN_EQUAL: 2,
    OP_F_ORD_GREATER_THAN_EQUAL: 2,
    OP_SHIFT_RIGHT_LOGICAL: 2,
    OP_SHIFT_RIGHT_ARITHMETIC: 2,
    OP_SHIFT_LEFT_LOGICAL: 2,
    OP_BITWISE_OR: 2,
    OP_BITWISE_XOR: 2,
    OP_BITWISE_AND: 2,
    OP_NOT: 2,
    OP_LABEL: 1,
}

_SECTION_ORDER: Dict[int, int] = {
    OP_CAPABILITY: 1,
    OP_EXTENSION: 2,
    OP_EXT_INST_IMPORT: 3,
    OP_MEMORY_MODEL: 4,
    OP_ENTRY_POINT: 5,
    OP_EXECUTION_MODE: 6,
    OP_NAME: 7,
    OP_DECORATE: 8,
    OP_MEMBER_DECORATE: 8,
    OP_TYPE_VOID: 9,
    OP_TYPE_BOOL: 9,
    OP_TYPE_INT: 9,
    OP_TYPE_FLOAT: 9,
    OP_TYPE_VECTOR: 9,
    OP_TYPE_RUNTIME_ARRAY: 9,
    OP_TYPE_STRUCT: 9,
    OP_TYPE_POINTER: 9,
    OP_TYPE_FUNCTION: 9,
    OP_CONSTANT: 9,
    OP_VARIABLE: 9,  # Also allowed inside function entry block (handled separately)
    OP_FUNCTION: 10,
}

_OPCODE_NAMES: Dict[int, str] = {
    OP_NOP: "OpNop",
    OP_NAME: "OpName",
    OP_EXTENSION: "OpExtension",
    OP_EXT_INST_IMPORT: "OpExtInstImport",
    OP_EXT_INST: "OpExtInst",
    OP_MEMORY_MODEL: "OpMemoryModel",
    OP_ENTRY_POINT: "OpEntryPoint",
    OP_EXECUTION_MODE: "OpExecutionMode",
    OP_CAPABILITY: "OpCapability",
    OP_TYPE_VOID: "OpTypeVoid",
    OP_TYPE_BOOL: "OpTypeBool",
    OP_TYPE_INT: "OpTypeInt",
    OP_TYPE_FLOAT: "OpTypeFloat",
    OP_TYPE_VECTOR: "OpTypeVector",
    OP_TYPE_RUNTIME_ARRAY: "OpTypeRuntimeArray",
    OP_TYPE_STRUCT: "OpTypeStruct",
    OP_TYPE_POINTER: "OpTypePointer",
    OP_TYPE_FUNCTION: "OpTypeFunction",
    OP_CONSTANT: "OpConstant",
    OP_FUNCTION: "OpFunction",
    OP_FUNCTION_END: "OpFunctionEnd",
    OP_VARIABLE: "OpVariable",
    OP_LOAD: "OpLoad",
    OP_STORE: "OpStore",
    OP_ACCESS_CHAIN: "OpAccessChain",
    OP_DECORATE: "OpDecorate",
    OP_MEMBER_DECORATE: "OpMemberDecorate",
    OP_CONVERT_F_TO_U: "OpConvertFToU",
    OP_CONVERT_F_TO_S: "OpConvertFToS",
    OP_CONVERT_S_TO_F: "OpConvertSToF",
    OP_CONVERT_U_TO_F: "OpConvertUToF",
    OP_BITCAST: "OpBitcast",
    OP_S_NEGATE: "OpSNegate",
    OP_F_NEGATE: "OpFNegate",
    OP_I_ADD: "OpIAdd",
    OP_F_ADD: "OpFAdd",
    OP_I_SUB: "OpISub",
    OP_F_SUB: "OpFSub",
    OP_I_MUL: "OpIMul",
    OP_F_MUL: "OpFMul",
    OP_U_DIV: "OpUDiv",
    OP_S_DIV: "OpSDiv",
    OP_F_DIV: "OpFDiv",
    OP_U_MOD: "OpUMod",
    OP_S_REM: "OpSRem",
    OP_F_REM: "OpFRem",
    OP_LOGICAL_EQUAL: "OpLogicalEqual",
    OP_LOGICAL_NOT_EQUAL: "OpLogicalNotEqual",
    OP_LOGICAL_OR: "OpLogicalOr",
    OP_LOGICAL_AND: "OpLogicalAnd",
    OP_LOGICAL_NOT: "OpLogicalNot",
    OP_SELECT: "OpSelect",
    OP_I_EQUAL: "OpIEqual",
    OP_I_NOT_EQUAL: "OpINotEqual",
    OP_U_GREATER_THAN: "OpUGreaterThan",
    OP_S_GREATER_THAN: "OpSGreaterThan",
    OP_U_GREATER_THAN_EQUAL: "OpUGreaterThanEqual",
    OP_S_GREATER_THAN_EQUAL: "OpSGreaterThanEqual",
    OP_U_LESS_THAN: "OpULessThan",
    OP_S_LESS_THAN: "OpSLessThan",
    OP_U_LESS_THAN_EQUAL: "OpULessThanEqual",
    OP_S_LESS_THAN_EQUAL: "OpSLessThanEqual",
    OP_F_ORD_EQUAL: "OpFOrdEqual",
    OP_F_ORD_NOT_EQUAL: "OpFOrdNotEqual",
    OP_F_ORD_LESS_THAN: "OpFOrdLessThan",
    OP_F_ORD_GREATER_THAN: "OpFOrdGreaterThan",
    OP_F_ORD_LESS_THAN_EQUAL: "OpFOrdLessThanEqual",
    OP_F_ORD_GREATER_THAN_EQUAL: "OpFOrdGreaterThanEqual",
    OP_SHIFT_RIGHT_LOGICAL: "OpShiftRightLogical",
    OP_SHIFT_RIGHT_ARITHMETIC: "OpShiftRightArithmetic",
    OP_SHIFT_LEFT_LOGICAL: "OpShiftLeftLogical",
    OP_BITWISE_OR: "OpBitwiseOr",
    OP_BITWISE_XOR: "OpBitwiseXor",
    OP_BITWISE_AND: "OpBitwiseAnd",
    OP_NOT: "OpNot",
    OP_LOOP_MERGE: "OpLoopMerge",
    OP_SELECTION_MERGE: "OpSelectionMerge",
    OP_LABEL: "OpLabel",
    OP_BRANCH: "OpBranch",
    OP_BRANCH_CONDITIONAL: "OpBranchConditional",
    OP_RETURN: "OpReturn",
}

_SUPPORTED_SCALAR_TYPES: Set[str] = {"bool", "i32", "u32", "f32"}
_VALID_LOCAL_SIZES: Set[int] = {1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024}

# ---------------------------------------------------------------------------
# Public Errors & Data Structures
# ---------------------------------------------------------------------------


class SpirvCodegenError(Exception):
    """Error raised when lowering or validating SPIR-V 1.3 fails."""

    def __init__(
        self,
        code: str,
        message: str,
        span: Optional[SourceSpan] = None,
    ) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message
        self.span = span


@dataclass(frozen=True)
class SpirvBindingSpec:
    """Descriptor binding metadata for a `StorageBuffer` parameter."""

    name: str
    zc_type: str
    descriptor_set: int
    binding: int
    is_mut: bool
    elem_bytes: int


@dataclass(frozen=True)
class SpirvPushConstantField:
    """Field metadata for the PushConstant block (always starts with `n: u32` at offset 0)."""

    name: str
    zc_type: str
    offset: int
    size: int


@dataclass(frozen=True)
class SpirvValidationReport:
    """Result of structural SPIR-V 1.3 validation (+ optional `spirv-val`)."""

    valid: bool
    errors: Tuple[str, ...] = ()
    magic: int = 0
    version: int = 0
    bound: int = 0
    word_count: int = 0
    instruction_count: int = 0
    local_size: Tuple[int, int, int] = (0, 0, 0)
    bindings: Tuple[Tuple[int, int], ...] = ()
    external_validator_used: bool = False
    external_validator_output: str = ""


@dataclass(frozen=True)
class SpirvModule:
    """Emitted SPIR-V 1.3 compute kernel module plus exact ABI layout metadata."""

    kernel_name: str
    entry_point: str
    binary: bytes
    disassembly: str
    local_size_x: int
    local_size_y: int
    local_size_z: int
    bindings: Tuple[SpirvBindingSpec, ...]
    push_constants: Tuple[SpirvPushConstantField, ...]
    push_constant_bytes: int
    sha256: str
    validation: SpirvValidationReport


@dataclass(frozen=True)
class FusedParForResult:
    """Outcome of attempting to fuse two adjacent `ParForStmt` compute kernels."""

    fusion_applied: bool
    stmt: ParForStmt
    params: Tuple[Any, ...]
    eliminated_buffers: Tuple[str, ...]
    reason: str


# ---------------------------------------------------------------------------
# Pure Integer Helpers (Zero `float()` Calls)
# ---------------------------------------------------------------------------


def _encode_string_words(text: str) -> List[int]:
    raw = text.encode("utf-8") + b"\x00"
    rem = len(raw) % 4
    if rem != 0:
        raw += b"\x00" * (4 - rem)
    return list(struct.unpack(f"<{len(raw) // 4}I", raw))


def _decode_string_words(words: Sequence[int]) -> str:
    raw = struct.pack(f"<{len(words)}I", *words)
    nul = raw.find(b"\x00")
    if nul >= 0:
        raw = raw[:nul]
    return raw.decode("utf-8", errors="replace")


def _encode_inst(opcode: int, operands: Sequence[int] = ()) -> List[int]:
    wcount = 1 + len(operands)
    if wcount > 0xFFFF:
        raise SpirvCodegenError("E5106", f"SPIR-V instruction too large ({wcount} words)")
    return [(wcount << 16) | (opcode & 0xFFFF)] + [w & 0xFFFFFFFF for w in operands]


def encode_f32_bits_exact(value: Union[str, int, Fraction]) -> int:
    """Convert numeric literal to exact IEEE-754 binary32 uint32 bits using pure integer math.

    Implements exact round-to-nearest-even without ever calling Python `float()`.
    """
    if isinstance(value, Fraction):
        frac = value
        neg = frac < 0
    elif isinstance(value, int):
        frac = Fraction(value, 1)
        neg = value < 0
    else:
        s = str(value).strip()
        neg = False
        if s.startswith("-"):
            neg = True
            s = s[1:]
        elif s.startswith("+"):
            s = s[1:]
        low = s.lower()
        if low in ("inf", "infinity"):
            return (0x80000000 if neg else 0) | 0x7F800000
        if low == "nan":
            return (0x80000000 if neg else 0) | 0x7FC00000
        if s.endswith(("f", "F")):
            s = s[:-1]
        frac = Fraction(s)
        if frac < 0:
            neg = not neg
            frac = -frac

    sign_bit = 0x80000000 if neg else 0
    num = abs(frac.numerator)
    den = frac.denominator
    if num == 0:
        return sign_bit

    # Find integer exponent e such that 2^e <= num/den < 2^(e+1)
    # Using exact bit_length bounds then at most 1-step adjustment.
    e = num.bit_length() - den.bit_length()
    if e >= 0:
        while num < (den << e):
            e -= 1
        while num >= (den << (e + 1)):
            e += 1
    else:
        while (num << (-e)) < den:
            e -= 1
        while (num << (-e)) >= (den << 1):
            e += 1

    if e > 127:
        return sign_bit | 0x7F800000  # overflow to +/-Inf

    if e >= -126:
        # Normal binary32: significand = round_even(frac * 2^(23 - e))
        shift = 23 - e
        if shift >= 0:
            scaled_num = num << shift
            scaled_den = den
        else:
            scaled_num = num
            scaled_den = den << (-shift)
        q, r = divmod(scaled_num, scaled_den)
        twice_r = r << 1
        if twice_r > scaled_den or (twice_r == scaled_den and (q & 1) == 1):
            q += 1
        if q >= (1 << 24):
            q >>= 1
            e += 1
            if e > 127:
                return sign_bit | 0x7F800000
        exp_bits = (e + 127) << 23
        mant_bits = q & 0x007FFFFF
        return sign_bit | exp_bits | mant_bits

    # Subnormal binary32: value = m * 2^-149, 0 <= m <= 2^23
    scaled_num = num << 149
    scaled_den = den
    q, r = divmod(scaled_num, scaled_den)
    twice_r = r << 1
    if twice_r > scaled_den or (twice_r == scaled_den and (q & 1) == 1):
        q += 1
    if q >= (1 << 23):
        # Rounded up to smallest normal (2^-126)
        return sign_bit | (1 << 23)
    return sign_bit | q


def _normalize_scalar_type(ty: Any) -> str:
    if ty is None:
        return "f32"
    if isinstance(ty, str):
        s = ty.strip()
        for prefix in ("const ", "mut "):
            if s.startswith(prefix):
                s = s[len(prefix):].strip()
        if s.endswith("[]"):
            s = s[:-2].strip()
        return s
    if hasattr(ty, "elem") and hasattr(ty, "is_mut"):
        return _normalize_scalar_type(getattr(ty, "elem"))
    if hasattr(ty, "name"):
        return str(getattr(ty, "name"))
    return str(ty)


def _extract_param_info(p: Any) -> Tuple[str, str, bool, bool]:
    """Return `(name, zc_type, is_buffer, is_mut)` from GpuParam, dict, or tuple."""
    if hasattr(p, "name") and hasattr(p, "zc_type") and hasattr(p, "is_buffer"):
        return (str(p.name), _normalize_scalar_type(p.zc_type), bool(p.is_buffer), bool(getattr(p, "is_mut", False)))
    if isinstance(p, Mapping):
        return (
            str(p["name"]),
            _normalize_scalar_type(p.get("zc_type", p.get("type", "f32"))),
            bool(p.get("is_buffer", False)),
            bool(p.get("is_mut", False)),
        )
    if isinstance(p, tuple) and len(p) >= 3:
        return (
            str(p[0]),
            _normalize_scalar_type(p[1]),
            bool(p[2]),
            bool(p[3]) if len(p) >= 4 else False,
        )
    raise TypeError(f"unsupported kernel parameter descriptor: {p!r}")


def _infer_spirv_params(
    stmt: ParForStmt,
    type_map: Optional[Mapping[Any, Any]] = None,
) -> Tuple[Tuple[str, str, bool, bool], ...]:
    """Infer ordered buffer/scalar params from a `ParForStmt` AST when omitted."""
    buf_order: List[str] = []
    buf_seen: Set[str] = set()
    buf_writes: Set[str] = set()
    scalar_order: List[str] = []
    scalar_seen: Set[str] = set()
    locals_set: Set[str] = {stmt.var}

    def add_buf(name: str, is_w: bool) -> None:
        if name not in buf_seen:
            buf_seen.add(name)
            buf_order.append(name)
        if is_w:
            buf_writes.add(name)

    def add_scalar(name: str) -> None:
        if name in locals_set or name in buf_seen:
            return
        if name not in scalar_seen:
            scalar_seen.add(name)
            scalar_order.append(name)

    def visit_expr(e: Expr, is_write: bool = False) -> None:
        if isinstance(e, LitExpr):
            return
        if isinstance(e, IdentExpr):
            if not is_write:
                add_scalar(e.name)
            return
        if isinstance(e, IndexExpr):
            if isinstance(e.target, IdentExpr):
                add_buf(e.target.name, is_write)
            else:
                visit_expr(e.target, is_write)
            visit_expr(e.index, False)
            return
        if isinstance(e, FieldExpr):
            visit_expr(e.target, is_write)
            return
        if isinstance(e, BinExpr):
            visit_expr(e.left)
            visit_expr(e.right)
            return
        if isinstance(e, UnaryExpr):
            visit_expr(e.operand)
            return
        if isinstance(e, TernaryExpr):
            visit_expr(e.cond)
            visit_expr(e.then_expr)
            visit_expr(e.else_expr)
            return
        if isinstance(e, ChainedCmpExpr):
            for opnd in e.operands:
                visit_expr(opnd)
            return
        if isinstance(e, CastExpr):
            visit_expr(e.expr)
            return
        if isinstance(e, IfExpr):
            visit_expr(e.cond)
            visit_block(e.then_block)
            if isinstance(e.else_branch, Block):
                visit_block(e.else_branch)
            elif e.else_branch is not None:
                visit_expr(e.else_branch)
            return
        if isinstance(e, CallExpr):
            for arg in e.args:
                visit_expr(arg)
            return
        if isinstance(e, Block):
            visit_block(e)
            return

    def visit_stmt(st: Stmt) -> None:
        if isinstance(st, LetStmt):
            if st.init is not None:
                visit_expr(st.init)
            if isinstance(st.bind, IdentBind):
                locals_set.add(st.bind.name)
            return
        if isinstance(st, AssignStmt):
            visit_expr(st.target, True)
            visit_expr(st.value, False)
            return
        if isinstance(st, ExprStmt):
            visit_expr(st.expr)
            return
        if isinstance(st, BlockYieldStmt):
            if st.value is not None:
                visit_expr(st.value)
            return

    def visit_block(blk: Block) -> None:
        for st in blk.stmts:
            visit_stmt(st)
        if blk.tail_expr is not None:
            visit_expr(blk.tail_expr)

    visit_block(stmt.body)

    out: List[Tuple[str, str, bool, bool]] = []
    for name in buf_order:
        raw_t = type_map.get(name, "f32") if type_map else "f32"
        out.append((name, _normalize_scalar_type(raw_t), True, name in buf_writes))
    for name in scalar_order:
        if name in buf_seen:
            continue
        raw_t = type_map.get(name, "f32") if type_map else "f32"
        out.append((name, _normalize_scalar_type(raw_t), False, False))
    return tuple(out)


# ---------------------------------------------------------------------------
# AST Helpers for Adjacent `ParForStmt` Compute Fusion
# ---------------------------------------------------------------------------


def _expr_struct_eq(a: Expr, b: Expr) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, LitExpr) and isinstance(b, LitExpr):
        return a.kind == b.kind and str(a.value) == str(b.value) and a.suffix == b.suffix
    if isinstance(a, IdentExpr) and isinstance(b, IdentExpr):
        return a.name == b.name
    if isinstance(a, BinExpr) and isinstance(b, BinExpr):
        return a.op == b.op and _expr_struct_eq(a.left, b.left) and _expr_struct_eq(a.right, b.right)
    if isinstance(a, UnaryExpr) and isinstance(b, UnaryExpr):
        return a.op == b.op and _expr_struct_eq(a.operand, b.operand)
    return False


def _collect_buffer_accesses(blk: Block, loop_var: str) -> Tuple[Set[str], Set[str], bool]:
    """Return `(reads, writes, all_indices_are_loop_var)` for buffer accesses in `blk`."""
    reads: Set[str] = set()
    writes: Set[str] = set()
    all_pointwise = True

    def walk_expr(e: Expr, is_w: bool = False) -> None:
        nonlocal all_pointwise
        if isinstance(e, IndexExpr):
            if isinstance(e.target, IdentExpr):
                if is_w:
                    writes.add(e.target.name)
                else:
                    reads.add(e.target.name)
                if not (isinstance(e.index, IdentExpr) and e.index.name == loop_var):
                    all_pointwise = False
            else:
                walk_expr(e.target, is_w)
            walk_expr(e.index, False)
            return
        if isinstance(e, BinExpr):
            walk_expr(e.left)
            walk_expr(e.right)
        elif isinstance(e, UnaryExpr):
            walk_expr(e.operand)
        elif isinstance(e, TernaryExpr):
            walk_expr(e.cond)
            walk_expr(e.then_expr)
            walk_expr(e.else_expr)
        elif isinstance(e, CastExpr):
            walk_expr(e.expr)
        elif isinstance(e, CallExpr):
            for arg in e.args:
                walk_expr(arg)
        elif isinstance(e, ChainedCmpExpr):
            for opnd in e.operands:
                walk_expr(opnd)
        elif isinstance(e, IfExpr):
            walk_expr(e.cond)
            walk_block(e.then_block)
            if isinstance(e.else_branch, Block):
                walk_block(e.else_branch)
            elif e.else_branch is not None:
                walk_expr(e.else_branch)

    def walk_block(b: Block) -> None:
        for st in b.stmts:
            if isinstance(st, LetStmt) and st.init is not None:
                walk_expr(st.init)
            elif isinstance(st, AssignStmt):
                walk_expr(st.target, True)
                walk_expr(st.value, False)
            elif isinstance(st, ExprStmt):
                walk_expr(st.expr)
        if b.tail_expr is not None:
            walk_expr(b.tail_expr)

    walk_block(blk)
    return reads, writes, all_pointwise


def _subst_expr(
    e: Expr,
    var_rename: Mapping[str, str],
    buf_repl: Mapping[str, Tuple[str, str]],
) -> Expr:
    """Substitute loop variable names and replace `buf[loop_var]` reads with register Idents."""
    if isinstance(e, LitExpr):
        return e
    if isinstance(e, IdentExpr):
        new_name = var_rename.get(e.name, e.name)
        return IdentExpr(new_name, e.span)
    if isinstance(e, IndexExpr):
        if (
            isinstance(e.target, IdentExpr)
            and e.target.name in buf_repl
            and isinstance(e.index, IdentExpr)
        ):
            expected_idx, local_reg = buf_repl[e.target.name]
            if e.index.name == expected_idx:
                return IdentExpr(local_reg, e.span)
        return IndexExpr(
            _subst_expr(e.target, var_rename, buf_repl),
            _subst_expr(e.index, var_rename, buf_repl),
            e.span,
        )
    if isinstance(e, BinExpr):
        return BinExpr(
            e.op,
            _subst_expr(e.left, var_rename, buf_repl),
            _subst_expr(e.right, var_rename, buf_repl),
            e.span,
        )
    if isinstance(e, UnaryExpr):
        return UnaryExpr(e.op, _subst_expr(e.operand, var_rename, buf_repl), e.span)
    if isinstance(e, TernaryExpr):
        return TernaryExpr(
            _subst_expr(e.cond, var_rename, buf_repl),
            _subst_expr(e.then_expr, var_rename, buf_repl),
            _subst_expr(e.else_expr, var_rename, buf_repl),
            e.span,
        )
    if isinstance(e, CastExpr):
        return CastExpr(_subst_expr(e.expr, var_rename, buf_repl), e.target_type, e.span)
    if isinstance(e, ChainedCmpExpr):
        return ChainedCmpExpr(
            tuple(_subst_expr(o, var_rename, buf_repl) for o in e.operands),
            e.ops,
            e.span,
        )
    if isinstance(e, CallExpr):
        return CallExpr(
            _subst_expr(e.callee, var_rename, buf_repl),
            tuple(_subst_expr(a, var_rename, buf_repl) for a in e.args),
            e.span,
        )
    if isinstance(e, FieldExpr):
        return FieldExpr(_subst_expr(e.target, var_rename, buf_repl), e.field, e.span)
    if isinstance(e, IfExpr):
        new_else: Any = None
        if isinstance(e.else_branch, Block):
            new_else = _subst_block(e.else_branch, var_rename, buf_repl)
        elif e.else_branch is not None:
            new_else = _subst_expr(e.else_branch, var_rename, buf_repl)
        return IfExpr(
            _subst_expr(e.cond, var_rename, buf_repl),
            _subst_block(e.then_block, var_rename, buf_repl),
            new_else,
            e.span,
        )
    return e


def _subst_block(
    blk: Block,
    var_rename: Mapping[str, str],
    buf_repl: Mapping[str, Tuple[str, str]],
) -> Block:
    new_stmts: List[Stmt] = []
    for st in blk.stmts:
        if isinstance(st, LetStmt):
            new_init = _subst_expr(st.init, var_rename, buf_repl) if st.init is not None else None
            new_stmts.append(LetStmt(st.attrs, st.bind, st.type_expr, new_init, st.span))
        elif isinstance(st, AssignStmt):
            new_stmts.append(
                AssignStmt(
                    _subst_expr(st.target, var_rename, buf_repl),
                    _subst_expr(st.value, var_rename, buf_repl),
                    st.span,
                    op=st.op,
                )
            )
        elif isinstance(st, ExprStmt):
            new_stmts.append(ExprStmt(_subst_expr(st.expr, var_rename, buf_repl), st.span))
        else:
            new_stmts.append(st)
    new_tail = _subst_expr(blk.tail_expr, var_rename, buf_repl) if blk.tail_expr is not None else None
    return Block(tuple(new_stmts), new_tail, blk.span)


def fuse_par_for_pair(
    first: ParForStmt,
    second: ParForStmt,
    first_params: Sequence[Any] = (),
    second_params: Sequence[Any] = (),
    *,
    live_out_buffers: Iterable[str] = (),
) -> FusedParForResult:
    """Fuse two adjacent pointwise `ParForStmt` compute kernels into one kernel.

    When `first` writes an intermediate buffer `tmp[i] = expr1` and `second`
    reads only `tmp[i]` (same index, no neighbor/stencil access, `tmp` not in
    `live_out_buffers`), the intermediate VRAM buffer is completely eliminated:
    `tmp[i] = expr1` becomes a register-local `let __zc_fused_tmp = expr1` and
    every `tmp[i]` read in `second` reads directly from `__zc_fused_tmp`.
    """
    live_out = set(live_out_buffers)
    p1 = [_extract_param_info(p) for p in first_params] if first_params else list(_infer_spirv_params(first))
    p2 = [_extract_param_info(p) for p in second_params] if second_params else list(_infer_spirv_params(second))

    # 1. Domain equality check (exact syntactic match)
    if (
        first.inclusive != second.inclusive
        or not _expr_struct_eq(first.start, second.start)
        or not _expr_struct_eq(first.end, second.end)
    ):
        return FusedParForResult(
            fusion_applied=False,
            stmt=first,
            params=tuple(p1),
            eliminated_buffers=(),
            reason="iteration domains do not match",
        )

    # 2. Access pattern & pointwise safety check
    r1, w1, pt1 = _collect_buffer_accesses(first.body, first.var)
    r2, w2, pt2 = _collect_buffer_accesses(second.body, second.var)
    if not pt1 or not pt2:
        return FusedParForResult(
            fusion_applied=False,
            stmt=first,
            params=tuple(p1),
            eliminated_buffers=(),
            reason="non-pointwise (stencil or shifted) buffer indexing forbids safe fusion",
        )

    shared_intermediates = sorted((w1 & r2) - live_out)
    if not shared_intermediates:
        return FusedParForResult(
            fusion_applied=False,
            stmt=first,
            params=tuple(p1),
            eliminated_buffers=(),
            reason="no dead intermediate buffer produced by first kernel and consumed by second",
        )

    # Ensure no intermediate buffer is written by the second kernel or read by the first kernel
    # (preventing feedback/read-modify-write aliasing bugs)
    for buf in shared_intermediates:
        if buf in w2 or buf in r1:
            return FusedParForResult(
                fusion_applied=False,
                stmt=first,
                params=tuple(p1),
                eliminated_buffers=(),
                reason=f"intermediate buffer {buf!r} has self-read or second-kernel write",
            )

    # Ensure no anti-dependence: second kernel cannot overwrite a buffer read by first kernel
    # unless it is strictly the same index (already guaranteed by pt1 & pt2) AND not also
    # written by first into a different buffer. Still reject cross-output aliasing for safety.
    elim_set = set(shared_intermediates)
    if (r1 - elim_set) & w2:
        return FusedParForResult(
            fusion_applied=False,
            stmt=first,
            params=tuple(p1),
            eliminated_buffers=(),
            reason="second kernel writes to an input buffer of first kernel",
        )

    # 3. Verify each intermediate is assigned via simple `tmp[i] = expr` in first kernel
    # (no compound op+=, no nested conditional write)
    buf_to_reg: Dict[str, str] = {}
    first_new_stmts: List[Stmt] = []
    assigned_counts: Dict[str, int] = {b: 0 for b in elim_set}
    for st in first.body.stmts:
        if (
            isinstance(st, AssignStmt)
            and st.op is None
            and isinstance(st.target, IndexExpr)
            and isinstance(st.target.target, IdentExpr)
            and st.target.target.name in elim_set
            and isinstance(st.target.index, IdentExpr)
            and st.target.index.name == first.var
        ):
            bname = st.target.target.name
            assigned_counts[bname] += 1
            if assigned_counts[bname] > 1:
                return FusedParForResult(
                    fusion_applied=False,
                    stmt=first,
                    params=tuple(p1),
                    eliminated_buffers=(),
                    reason=f"intermediate buffer {bname!r} assigned multiple times in first kernel",
                )
            reg_name = f"__zc_fused_{bname}"
            buf_to_reg[bname] = reg_name
            first_new_stmts.append(
                LetStmt(
                    attrs=(),
                    bind=IdentBind(None, False, reg_name, st.span),
                    type_expr=None,
                    init=st.value,
                    span=st.span,
                )
            )
        else:
            first_new_stmts.append(st)

    if any(c != 1 for c in assigned_counts.values()):
        return FusedParForResult(
            fusion_applied=False,
            stmt=first,
            params=tuple(p1),
            eliminated_buffers=(),
            reason="intermediate buffer is not unconditionally assigned once at top level",
        )

    # 4. Substitute `tmp[k2.var]` reads -> `__zc_fused_tmp` and rename `k2.var` -> `k1.var`
    var_rename = {second.var: first.var} if second.var != first.var else {}
    buf_repl = {b: (second.var, reg) for b, reg in buf_to_reg.items()}
    second_rewritten = _subst_block(second.body, var_rename, buf_repl)

    fused_body = Block(
        stmts=tuple(first_new_stmts) + second_rewritten.stmts,
        tail_expr=second_rewritten.tail_expr,
        span=first.span,
    )
    fused_stmt = ParForStmt(
        var=first.var,
        start=first.start,
        end=first.end,
        body=fused_body,
        span=first.span,
        inclusive=first.inclusive,
        attrs=first.attrs,
        exec_space=first.exec_space,
        gpu_index=first.gpu_index,
        tile=first.tile,
        halo=first.halo,
        threads=first.threads,
    )

    # 5. Merge parameters preserving declaration order and dropping eliminated buffers
    merged_params: List[Any] = []
    seen_names: Set[str] = set()
    for p_raw, (pname, pty, is_buf, is_mut) in zip(
        (first_params if first_params else p1), p1
    ):
        if is_buf and pname in elim_set:
            continue
        if pname not in seen_names:
            seen_names.add(pname)
            merged_params.append((pname, pty, is_buf, is_mut))
    for _p_raw, (pname, pty, is_buf, is_mut) in zip(
        (second_params if second_params else p2), p2
    ):
        if is_buf and pname in elim_set:
            continue
        if pname not in seen_names:
            seen_names.add(pname)
            merged_params.append((pname, pty, is_buf, is_mut))

    return FusedParForResult(
        fusion_applied=True,
        stmt=fused_stmt,
        params=tuple(merged_params),
        eliminated_buffers=tuple(shared_intermediates),
        reason=f"fused adjacent ParForStmt kernels; eliminated VRAM buffer(s): {', '.join(shared_intermediates)}",
    )


# ---------------------------------------------------------------------------
# Internal SPIR-V 1.3 Binary Builder
# ---------------------------------------------------------------------------


class _SpirvBuilder:
    """Low-level pure-stdlib SPIR-V 1.3 module assembler with exact section ordering."""

    def __init__(self, kernel_name: str, local_size: Tuple[int, int, int]) -> None:
        self.kernel_name = kernel_name
        self.local_size = local_size
        self._next_id = 1

        # Distinct logical sections per SPIR-V 1.3 §2.4
        self.capabilities: List[int] = []
        self.extensions: List[int] = []
        self.ext_inst_imports: List[int] = []
        self.memory_models: List[int] = []
        self.entry_points: List[int] = []
        self.execution_modes: List[int] = []
        self.debug_names: List[int] = []
        self.annotations: List[int] = []
        self.types_constants_globals: List[int] = []
        self.functions: List[int] = []

        # Deduplication caches
        self._type_cache: Dict[Tuple[Any, ...], int] = {}
        self._const_cache: Dict[Tuple[int, Tuple[int, ...]], int] = {}
        self._glsl_ext_id: Optional[int] = None

        # Always emit Shader capability + Logical GLSL450 memory model
        self.capabilities.extend(_encode_inst(OP_CAPABILITY, [CAP_SHADER]))
        self.memory_models.extend(_encode_inst(OP_MEMORY_MODEL, [ADDR_LOGICAL, MEM_GLSL450]))

    def fresh_id(self) -> int:
        rid = self._next_id
        self._next_id += 1
        return rid

    def ensure_glsl_ext(self) -> int:
        if self._glsl_ext_id is None:
            eid = self.fresh_id()
            self.ext_inst_imports.extend(
                _encode_inst(OP_EXT_INST_IMPORT, [eid] + _encode_string_words("GLSL.std.450"))
            )
            self._glsl_ext_id = eid
        return self._glsl_ext_id

    def name(self, target_id: int, label: str) -> None:
        self.debug_names.extend(_encode_inst(OP_NAME, [target_id] + _encode_string_words(label)))

    def decorate(self, target_id: int, decoration: int, *extra: int) -> None:
        self.annotations.extend(_encode_inst(OP_DECORATE, [target_id, decoration, *extra]))

    def member_decorate(self, struct_id: int, member: int, decoration: int, *extra: int) -> None:
        self.annotations.extend(
            _encode_inst(OP_MEMBER_DECORATE, [struct_id, member, decoration, *extra])
        )

    # --- Types ---

    def t_void(self) -> int:
        key = ("void",)
        if key not in self._type_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(_encode_inst(OP_TYPE_VOID, [rid]))
            self._type_cache[key] = rid
        return self._type_cache[key]

    def t_bool(self) -> int:
        key = ("bool",)
        if key not in self._type_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(_encode_inst(OP_TYPE_BOOL, [rid]))
            self._type_cache[key] = rid
        return self._type_cache[key]

    def t_int(self, width: int, signed: int) -> int:
        key = ("int", width, signed)
        if key not in self._type_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(_encode_inst(OP_TYPE_INT, [rid, width, signed]))
            self._type_cache[key] = rid
        return self._type_cache[key]

    def t_float(self, width: int) -> int:
        key = ("float", width)
        if key not in self._type_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(_encode_inst(OP_TYPE_FLOAT, [rid, width]))
            self._type_cache[key] = rid
        return self._type_cache[key]

    def t_vector(self, elem_ty: int, count: int) -> int:
        key = ("vec", elem_ty, count)
        if key not in self._type_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(_encode_inst(OP_TYPE_VECTOR, [rid, elem_ty, count]))
            self._type_cache[key] = rid
        return self._type_cache[key]

    def t_runtime_array(self, elem_ty: int, stride: int) -> int:
        key = ("rta", elem_ty, stride)
        if key not in self._type_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(_encode_inst(OP_TYPE_RUNTIME_ARRAY, [rid, elem_ty]))
            self.decorate(rid, DEC_ARRAY_STRIDE, stride)
            self._type_cache[key] = rid
        return self._type_cache[key]

    def t_struct(self, members: Sequence[int], tag: str = "") -> int:
        key = ("struct", tuple(members), tag)
        if key not in self._type_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(_encode_inst(OP_TYPE_STRUCT, [rid, *members]))
            self._type_cache[key] = rid
        return self._type_cache[key]

    def t_pointer(self, storage_class: int, pointee_ty: int) -> int:
        key = ("ptr", storage_class, pointee_ty)
        if key not in self._type_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(
                _encode_inst(OP_TYPE_POINTER, [rid, storage_class, pointee_ty])
            )
            self._type_cache[key] = rid
        return self._type_cache[key]

    def t_function(self, ret_ty: int, param_tys: Sequence[int] = ()) -> int:
        key = ("fn", ret_ty, tuple(param_tys))
        if key not in self._type_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(_encode_inst(OP_TYPE_FUNCTION, [rid, ret_ty, *param_tys]))
            self._type_cache[key] = rid
        return self._type_cache[key]

    def scalar_type_id(self, zc_type: str) -> int:
        if zc_type == "bool":
            return self.t_bool()
        if zc_type == "i32":
            return self.t_int(32, 1)
        if zc_type == "u32":
            return self.t_int(32, 0)
        if zc_type == "f32":
            return self.t_float(32)
        raise SpirvCodegenError("E5106", f"unsupported SPIR-V 1.3 scalar type {zc_type!r} (expected bool/i32/u32/f32)")

    # --- Constants & Globals ---

    def const_u32(self, val: int) -> int:
        u = val & 0xFFFFFFFF
        ty = self.t_int(32, 0)
        key = (ty, (u,))
        if key not in self._const_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(_encode_inst(OP_CONSTANT, [ty, rid, u]))
            self._const_cache[key] = rid
        return self._const_cache[key]

    def const_i32(self, val: int) -> int:
        u = val & 0xFFFFFFFF
        ty = self.t_int(32, 1)
        key = (ty, (u,))
        if key not in self._const_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(_encode_inst(OP_CONSTANT, [ty, rid, u]))
            self._const_cache[key] = rid
        return self._const_cache[key]

    def const_f32_bits(self, bits: int) -> int:
        u = bits & 0xFFFFFFFF
        ty = self.t_float(32)
        key = (ty, (u,))
        if key not in self._const_cache:
            rid = self.fresh_id()
            self.types_constants_globals.extend(_encode_inst(OP_CONSTANT, [ty, rid, u]))
            self._const_cache[key] = rid
        return self._const_cache[key]

    def global_var(self, ptr_ty: int, storage_class: int) -> int:
        rid = self.fresh_id()
        self.types_constants_globals.extend(_encode_inst(OP_VARIABLE, [ptr_ty, rid, storage_class]))
        return rid

    def emit_fn(self, opcode: int, operands: Sequence[int] = ()) -> None:
        self.functions.extend(_encode_inst(opcode, operands))

    def finalize_bytes(self) -> bytes:
        header = [
            SPIRV_MAGIC,
            SPIRV_VERSION_1_3,
            SPIRV_GENERATOR_ZC,
            self._next_id,
            0,  # Schema
        ]
        words: List[int] = []
        words.extend(header)
        words.extend(self.capabilities)
        words.extend(self.extensions)
        words.extend(self.ext_inst_imports)
        words.extend(self.memory_models)
        words.extend(self.entry_points)
        words.extend(self.execution_modes)
        words.extend(self.debug_names)
        words.extend(self.annotations)
        words.extend(self.types_constants_globals)
        words.extend(self.functions)
        return struct.pack(f"<{len(words)}I", *words)


# ---------------------------------------------------------------------------
# Disassembler (Human-Readable Text Form)
# ---------------------------------------------------------------------------


def disassemble_spirv(data: bytes) -> str:
    """Produce a compact deterministic SPIR-V text disassembly using pure stdlib."""
    if len(data) < 20 or len(data) % 4 != 0:
        raise SpirvCodegenError("E5106", f"invalid SPIR-V byte length {len(data)}")
    words = struct.unpack(f"<{len(data) // 4}I", data)
    magic, version, generator, bound, schema = words[:5]
    if magic != SPIRV_MAGIC:
        raise SpirvCodegenError("E5106", f"invalid SPIR-V magic 0x{magic:08x}")
    ver_maj = (version >> 16) & 0xFF
    ver_min = (version >> 8) & 0xFF
    lines = [
        f"; SPIR-V Version: {ver_maj}.{ver_min}",
        f"; Generator: 0x{generator:08x} (ZcLang CubeCL)",
        f"; Bound: {bound}",
        f"; Schema: {schema}",
    ]
    pc = 5
    while pc < len(words):
        first = words[pc]
        wc = (first >> 16) & 0xFFFF
        op = first & 0xFFFF
        if wc == 0 or pc + wc > len(words):
            lines.append(f"; <truncated at word {pc}>")
            break
        operands = words[pc + 1 : pc + wc]
        op_name = _OPCODE_NAMES.get(op, f"Op_{op}")
        res_pos = _RESULT_OPCODES.get(op)
        if res_pos is not None and len(operands) >= res_pos:
            rid = operands[res_pos - 1]
            rest = [f"%{o}" if idx == 0 and res_pos == 2 else str(o) for idx, o in enumerate(operands) if idx != res_pos - 1]
            rhs = f"{op_name} " + " ".join(rest) if rest else op_name
            lines.append(f"%{rid} = {rhs}")
        else:
            ops_s = " ".join(str(o) for o in operands)
            lines.append(f"{op_name} {ops_s}".rstrip())
        pc += wc
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# AST -> SPIR-V 1.3 Compute Lowerer
# ---------------------------------------------------------------------------


@dataclass
class _Val:
    vid: int
    zc_type: str  # "bool" | "i32" | "u32" | "f32"


@dataclass
class _Var:
    """A local of the body that is given new values: a Function variable."""

    ptr: int
    zc_type: str


class _SpirvEmitter:
    """Lower a `ParForStmt` into a single-entry SPIR-V 1.3 GLCompute binary."""

    def __init__(
        self,
        stmt: ParForStmt,
        kernel_name: str,
        params: Sequence[Tuple[str, str, bool, bool]],
        local_size_x: int,
        entry_point: str,
    ) -> None:
        self.stmt = stmt
        self.kernel_name = kernel_name
        self.entry_point = entry_point
        self.local_size_x = local_size_x
        self.b = _SpirvBuilder(kernel_name, (local_size_x, 1, 1))

        # Partition buffers vs scalars
        self.buf_params: List[Tuple[str, str, bool]] = []
        self.scalar_params: List[Tuple[str, str]] = []
        for name, zct, is_buf, is_mut in params:
            norm_t = self._map_type(zct, stmt.span)
            if is_buf:
                self.buf_params.append((name, norm_t, is_mut))
            else:
                self.scalar_params.append((name, norm_t))

        # Core types & constants
        self.t_void = self.b.t_void()
        self.t_bool = self.b.t_bool()
        self.t_u32 = self.b.t_int(32, 0)
        self.t_i32 = self.b.t_int(32, 1)
        self.t_f32 = self.b.t_float(32)
        self.t_v3u32 = self.b.t_vector(self.t_u32, 3)
        self.c_u32_0 = self.b.const_u32(0)

        # Input GlobalInvocationId
        ptr_in_v3u32 = self.b.t_pointer(SC_INPUT, self.t_v3u32)
        self.ptr_in_u32 = self.b.t_pointer(SC_INPUT, self.t_u32)
        self.gid_var = self.b.global_var(ptr_in_v3u32, SC_INPUT)
        self.b.name(self.gid_var, "gl_GlobalInvocationID")
        self.b.decorate(self.gid_var, DEC_BUILTIN, BUILTIN_GLOBAL_INVOCATION_ID)

        # StorageBuffer descriptor variables (set = 0, binding = 0, 1, 2, ...)
        self.buf_vars: Dict[str, Tuple[int, str, int, bool]] = {}  # name -> (var_id, zc_type, ptr_elem_ty, is_mut)
        self.bindings: List[SpirvBindingSpec] = []
        for bind_idx, (bname, btype, is_mut) in enumerate(self.buf_params):
            elem_ty = self.b.scalar_type_id(btype)
            rta_ty = self.b.t_runtime_array(elem_ty, 4)
            buf_struct = self.b.t_struct([rta_ty], tag=f"sb_{bname}")
            self.b.decorate(buf_struct, DEC_BLOCK)
            self.b.member_decorate(buf_struct, 0, DEC_OFFSET, 0)
            if not is_mut:
                self.b.member_decorate(buf_struct, 0, DEC_NON_WRITABLE)
            ptr_buf = self.b.t_pointer(SC_STORAGE_BUFFER, buf_struct)
            ptr_elem = self.b.t_pointer(SC_STORAGE_BUFFER, elem_ty)
            var_id = self.b.global_var(ptr_buf, SC_STORAGE_BUFFER)
            self.b.name(var_id, bname)
            self.b.decorate(var_id, DEC_DESCRIPTOR_SET, 0)
            self.b.decorate(var_id, DEC_BINDING, bind_idx)
            self.buf_vars[bname] = (var_id, btype, ptr_elem, is_mut)
            self.bindings.append(
                SpirvBindingSpec(
                    name=bname,
                    zc_type=btype,
                    descriptor_set=0,
                    binding=bind_idx,
                    is_mut=is_mut,
                    elem_bytes=4,
                )
            )

        # PushConstant block: offset 0 is always `n: u32`, followed by kernel scalar params
        pc_fields: List[SpirvPushConstantField] = [
            SpirvPushConstantField(name="n", zc_type="u32", offset=0, size=4)
        ]
        pc_member_tys: List[int] = [self.t_u32]
        offset = 4
        for sname, stype in self.scalar_params:
            pc_fields.append(SpirvPushConstantField(name=sname, zc_type=stype, offset=offset, size=4))
            pc_member_tys.append(self.b.scalar_type_id(stype))
            offset += 4
        self.push_constants = tuple(pc_fields)
        self.push_constant_bytes = offset

        pc_struct = self.b.t_struct(pc_member_tys, tag="zc_push_constants")
        self.b.decorate(pc_struct, DEC_BLOCK)
        for idx, pf in enumerate(pc_fields):
            self.b.member_decorate(pc_struct, idx, DEC_OFFSET, pf.offset)
        ptr_pc_struct = self.b.t_pointer(SC_PUSH_CONSTANT, pc_struct)
        self.pc_var = self.b.global_var(ptr_pc_struct, SC_PUSH_CONSTANT)
        self.b.name(self.pc_var, "zc_pc")

        # Entry point (SPIR-V 1.3 requires Input/Output interface variables only)
        self.fn_ty = self.b.t_function(self.t_void)
        self.entry_id = self.b.fresh_id()
        self.b.name(self.entry_id, entry_point)
        self.b.entry_points.extend(
            _encode_inst(
                OP_ENTRY_POINT,
                [EXEC_MODEL_GLCOMPUTE, self.entry_id]
                + _encode_string_words(entry_point)
                + [self.gid_var],
            )
        )
        self.b.execution_modes.extend(
            _encode_inst(
                OP_EXECUTION_MODE,
                [self.entry_id, EXEC_MODE_LOCAL_SIZE, local_size_x, 1, 1],
            )
        )

        self.env: Dict[str, Union[_Val, _Var]] = {}
        self._block_terminated = False
        self._assigned: Set[str] = _assigned_scalars(stmt.body)
        self._variables: List[int] = []  # OpVariable words, put in the entry block at the end

    def _map_type(self, raw_ty: str, span: Optional[SourceSpan]) -> str:
        t = _normalize_scalar_type(raw_ty)
        if t == "f64":
            raise SpirvCodegenError(
                "E5106",
                "SPIR-V 1.3 base profile does not enable Float64 (`f64`); use `f32` or target `opencl`",
                span,
            )
        if t in ("i8", "i16", "i64", "isize"):
            return "i32"
        if t in ("u8", "u16", "u64", "usize"):
            return "u32"
        if t in _SUPPORTED_SCALAR_TYPES:
            return t
        raise SpirvCodegenError("E5106", f"unsupported SPIR-V 1.3 type {t!r}", span)

    def _emit_result(self, opcode: int, res_ty: int, *operands: int) -> int:
        rid = self.b.fresh_id()
        self.b.emit_fn(opcode, [res_ty, rid, *operands])
        return rid

    def _emit_pc_load(self, field_idx: int, zc_type: str) -> _Val:
        val_ty = self.b.scalar_type_id(zc_type)
        ptr_ty = self.b.t_pointer(SC_PUSH_CONSTANT, val_ty)
        idx_c = self.b.const_u32(field_idx)
        ptr_id = self._emit_result(OP_ACCESS_CHAIN, ptr_ty, self.pc_var, idx_c)
        val_id = self._emit_result(OP_LOAD, val_ty, ptr_id)
        return _Val(val_id, zc_type)

    def _coerce(self, val: _Val, target_type: str, span: Optional[SourceSpan] = None) -> _Val:
        if val.zc_type == target_type:
            return val
        dst_ty = self.b.scalar_type_id(target_type)
        if target_type == "f32":
            if val.zc_type == "i32":
                return _Val(self._emit_result(OP_CONVERT_S_TO_F, dst_ty, val.vid), "f32")
            if val.zc_type == "u32":
                return _Val(self._emit_result(OP_CONVERT_U_TO_F, dst_ty, val.vid), "f32")
        if target_type == "i32":
            if val.zc_type == "f32":
                return _Val(self._emit_result(OP_CONVERT_F_TO_S, dst_ty, val.vid), "i32")
            if val.zc_type == "u32":
                return _Val(self._emit_result(OP_BITCAST, dst_ty, val.vid), "i32")
        if target_type == "u32":
            if val.zc_type == "f32":
                return _Val(self._emit_result(OP_CONVERT_F_TO_U, dst_ty, val.vid), "u32")
            if val.zc_type == "i32":
                return _Val(self._emit_result(OP_BITCAST, dst_ty, val.vid), "u32")
        raise SpirvCodegenError(
            "E5105",
            f"cannot convert SPIR-V value from {val.zc_type!r} to {target_type!r}",
            span,
        )

    def _common_arith_type(self, lt: str, rt: str) -> str:
        if lt == rt:
            return lt
        if "f32" in (lt, rt):
            return "f32"
        if "u32" in (lt, rt):
            return "u32"
        return "i32"

    def _emit_index_ptr(self, e: IndexExpr) -> Tuple[int, str, bool]:
        if not isinstance(e.target, IdentExpr) or e.target.name not in self.buf_vars:
            raise SpirvCodegenError(
                "E5105",
                f"unknown SPIR-V StorageBuffer target in index expression",
                e.span,
            )
        var_id, elem_zct, ptr_elem_ty, is_mut = self.buf_vars[e.target.name]
        idx_val = self._coerce(self.emit_expr(e.index), "u32", e.index.span)
        ptr_id = self._emit_result(OP_ACCESS_CHAIN, ptr_elem_ty, var_id, self.c_u32_0, idx_val.vid)
        return ptr_id, elem_zct, is_mut

    def emit_expr(self, e: Expr) -> _Val:
        if isinstance(e, LitExpr):
            if e.kind == "int":
                ival = int(e.value)
                if e.suffix in ("u8", "u16", "u32", "u64", "usize"):
                    return _Val(self.b.const_u32(ival), "u32")
                return _Val(self.b.const_i32(ival), "i32")
            if e.kind == "float":
                if e.suffix == "f64":
                    raise SpirvCodegenError(
                        "E5106",
                        "SPIR-V 1.3 base profile does not enable Float64 literals (`f64`)",
                        e.span,
                    )
                bits = encode_f32_bits_exact(str(e.value))
                return _Val(self.b.const_f32_bits(bits), "f32")
            if e.kind == "bool":
                raise SpirvCodegenError("E5105", "boolean literals require OpConstantTrue/False (use comparisons)", e.span)
            raise SpirvCodegenError("E5105", f"unsupported SPIR-V literal kind {e.kind!r}", e.span)

        if isinstance(e, IdentExpr):
            if e.name in self.env:
                held = self.env[e.name]
                if isinstance(held, _Var):
                    ty = self.b.scalar_type_id(held.zc_type)
                    return _Val(self._emit_result(OP_LOAD, ty, held.ptr), held.zc_type)
                return held
            raise SpirvCodegenError("E5105", f"unknown identifier {e.name!r} inside SPIR-V kernel", e.span)

        if isinstance(e, IndexExpr):
            ptr_id, elem_zct, _ = self._emit_index_ptr(e)
            elem_ty = self.b.scalar_type_id(elem_zct)
            return _Val(self._emit_result(OP_LOAD, elem_ty, ptr_id), elem_zct)

        if isinstance(e, UnaryExpr):
            ov = self.emit_expr(e.operand)
            if e.op == "-":
                if ov.zc_type == "f32":
                    return _Val(self._emit_result(OP_F_NEGATE, self.t_f32, ov.vid), "f32")
                if ov.zc_type in ("i32", "u32"):
                    iv = self._coerce(ov, "i32", e.span)
                    return _Val(self._emit_result(OP_S_NEGATE, self.t_i32, iv.vid), ov.zc_type)
            if e.op == "!":
                if ov.zc_type == "bool":
                    return _Val(self._emit_result(OP_LOGICAL_NOT, self.t_bool, ov.vid), "bool")
                return _Val(self._emit_result(OP_NOT, self.b.scalar_type_id(ov.zc_type), ov.vid), ov.zc_type)
            if e.op == "~":
                return _Val(self._emit_result(OP_NOT, self.b.scalar_type_id(ov.zc_type), ov.vid), ov.zc_type)
            raise SpirvCodegenError("E5105", f"unsupported SPIR-V unary operator {e.op!r}", e.span)

        if isinstance(e, BinExpr):
            lv = self.emit_expr(e.left)
            rv = self.emit_expr(e.right)
            op = e.op
            if op in ("&&", "and"):
                return _Val(self._emit_result(OP_LOGICAL_AND, self.t_bool, lv.vid, rv.vid), "bool")
            if op in ("||", "or"):
                return _Val(self._emit_result(OP_LOGICAL_OR, self.t_bool, lv.vid, rv.vid), "bool")

            if op in ("==", "!=", "<", "<=", ">", ">="):
                ct = self._common_arith_type(lv.zc_type, rv.zc_type)
                lv = self._coerce(lv, ct, e.span)
                rv = self._coerce(rv, ct, e.span)
                cmp_map: Dict[str, Dict[str, int]] = {
                    "f32": {
                        "==": OP_F_ORD_EQUAL,
                        "!=": OP_F_ORD_NOT_EQUAL,
                        "<": OP_F_ORD_LESS_THAN,
                        "<=": OP_F_ORD_LESS_THAN_EQUAL,
                        ">": OP_F_ORD_GREATER_THAN,
                        ">=": OP_F_ORD_GREATER_THAN_EQUAL,
                    },
                    "i32": {
                        "==": OP_I_EQUAL,
                        "!=": OP_I_NOT_EQUAL,
                        "<": OP_S_LESS_THAN,
                        "<=": OP_S_LESS_THAN_EQUAL,
                        ">": OP_S_GREATER_THAN,
                        ">=": OP_S_GREATER_THAN_EQUAL,
                    },
                    "u32": {
                        "==": OP_I_EQUAL,
                        "!=": OP_I_NOT_EQUAL,
                        "<": OP_U_LESS_THAN,
                        "<=": OP_U_LESS_THAN_EQUAL,
                        ">": OP_U_GREATER_THAN,
                        ">=": OP_U_GREATER_THAN_EQUAL,
                    },
                }
                return _Val(self._emit_result(cmp_map[ct][op], self.t_bool, lv.vid, rv.vid), "bool")

            if op in ("&", "|", "^", "<<", ">>"):
                ct = "u32" if lv.zc_type == "u32" or rv.zc_type == "u32" else "i32"
                lv = self._coerce(lv, ct, e.span)
                rv = self._coerce(rv, ct, e.span)
                bit_ty = self.b.scalar_type_id(ct)
                bop = {
                    "&": OP_BITWISE_AND,
                    "|": OP_BITWISE_OR,
                    "^": OP_BITWISE_XOR,
                    "<<": OP_SHIFT_LEFT_LOGICAL,
                    ">>": OP_SHIFT_RIGHT_LOGICAL if ct == "u32" else OP_SHIFT_RIGHT_ARITHMETIC,
                }[op]
                return _Val(self._emit_result(bop, bit_ty, lv.vid, rv.vid), ct)

            ct = self._common_arith_type(lv.zc_type, rv.zc_type)
            lv = self._coerce(lv, ct, e.span)
            rv = self._coerce(rv, ct, e.span)
            res_ty = self.b.scalar_type_id(ct)
            arith_map: Dict[str, Dict[str, int]] = {
                "f32": {"+": OP_F_ADD, "-": OP_F_SUB, "*": OP_F_MUL, "/": OP_F_DIV, "%": OP_F_REM},
                "i32": {"+": OP_I_ADD, "-": OP_I_SUB, "*": OP_I_MUL, "/": OP_S_DIV, "%": OP_S_REM},
                "u32": {"+": OP_I_ADD, "-": OP_I_SUB, "*": OP_I_MUL, "/": OP_U_DIV, "%": OP_U_MOD},
            }
            # `+% -% *%` ask for the wrapping result, which is what the integer opcodes give.
            spv_op = op[:-1] if ct != "f32" and op in ("+%", "-%", "*%") else op
            if spv_op not in arith_map[ct]:
                raise SpirvCodegenError("E5105", f"unsupported SPIR-V binary operator {op!r}", e.span)
            return _Val(self._emit_result(arith_map[ct][spv_op], res_ty, lv.vid, rv.vid), ct)

        if isinstance(e, CastExpr):
            val = self.emit_expr(e.expr)
            tgt = self._map_type(_normalize_scalar_type(e.target_type), e.span)
            return self._coerce(val, tgt, e.span)

        if isinstance(e, TernaryExpr):
            cv = self.emit_expr(e.cond)
            tv = self.emit_expr(e.then_expr)
            fv = self.emit_expr(e.else_expr)
            ct = self._common_arith_type(tv.zc_type, fv.zc_type)
            tv = self._coerce(tv, ct, e.span)
            fv = self._coerce(fv, ct, e.span)
            return _Val(self._emit_result(OP_SELECT, self.b.scalar_type_id(ct), cv.vid, tv.vid, fv.vid), ct)

        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr):
            fn = e.callee.name
            if fn in ("f32", "i32", "u32"):
                if len(e.args) != 1:
                    raise SpirvCodegenError("E5105", f"cast {fn}() expects 1 argument", e.span)
                return self._coerce(self.emit_expr(e.args[0]), fn, e.span)
            if fn == "f64":
                raise SpirvCodegenError("E5106", "SPIR-V 1.3 base profile does not enable Float64 (`f64`)", e.span)
            ext_id = self.b.ensure_glsl_ext()
            args = [self.emit_expr(a) for a in e.args]
            if fn in ("min", "max") and len(args) == 2:
                ct = self._common_arith_type(args[0].zc_type, args[1].zc_type)
                a0 = self._coerce(args[0], ct, e.span)
                a1 = self._coerce(args[1], ct, e.span)
                ins = {
                    ("min", "f32"): GLSL_FMIN,
                    ("min", "i32"): GLSL_SMIN,
                    ("min", "u32"): GLSL_UMIN,
                    ("max", "f32"): GLSL_FMAX,
                    ("max", "i32"): GLSL_SMAX,
                    ("max", "u32"): GLSL_UMAX,
                }[(fn, ct)]
                return _Val(self._emit_result(OP_EXT_INST, self.b.scalar_type_id(ct), ext_id, ins, a0.vid, a1.vid), ct)
            if fn == "clamp" and len(args) == 3:
                ct = self._common_arith_type(args[0].zc_type, self._common_arith_type(args[1].zc_type, args[2].zc_type))
                a0 = self._coerce(args[0], ct, e.span)
                a1 = self._coerce(args[1], ct, e.span)
                a2 = self._coerce(args[2], ct, e.span)
                ins = {"f32": GLSL_FCLAMP, "i32": GLSL_SCLAMP, "u32": GLSL_UCLAMP}[ct]
                return _Val(self._emit_result(OP_EXT_INST, self.b.scalar_type_id(ct), ext_id, ins, a0.vid, a1.vid, a2.vid), ct)
            if fn in ("abs", "fabs") and len(args) == 1:
                a0 = args[0]
                if a0.zc_type == "f32" or fn == "fabs":
                    a0 = self._coerce(a0, "f32", e.span)
                    return _Val(self._emit_result(OP_EXT_INST, self.t_f32, ext_id, GLSL_FABS, a0.vid), "f32")
                a0 = self._coerce(a0, "i32", e.span)
                return _Val(self._emit_result(OP_EXT_INST, self.t_i32, ext_id, GLSL_SABS, a0.vid), "i32")
            f1_map = {
                "sqrt": GLSL_SQRT,
                "floor": GLSL_FLOOR,
                "ceil": GLSL_CEIL,
                "sin": GLSL_SIN,
                "cos": GLSL_COS,
                "exp": GLSL_EXP,
                "log": GLSL_LOG,
            }
            if fn in f1_map and len(args) == 1:
                a0 = self._coerce(args[0], "f32", e.span)
                return _Val(self._emit_result(OP_EXT_INST, self.t_f32, ext_id, f1_map[fn], a0.vid), "f32")
            raise SpirvCodegenError("E5105", f"call to non-GPU-safe function {fn!r} in SPIR-V kernel", e.span)

        if isinstance(e, RawBlockExpr):
            raise SpirvCodegenError("E5105", "`raw` blocks are forbidden inside SPIR-V kernels", e.span)

        raise SpirvCodegenError("E5105", f"unsupported AST expression {type(e).__name__} in SPIR-V kernel", getattr(e, "span", None))

    def _emit_if(self, e: IfExpr) -> None:
        cond = self.emit_expr(e.cond)
        if cond.zc_type != "bool":
            raise SpirvCodegenError("E5105", "if condition in SPIR-V kernel must be boolean", e.span)
        then_lbl = self.b.fresh_id()
        merge_lbl = self.b.fresh_id()
        else_lbl = self.b.fresh_id() if e.else_branch is not None else merge_lbl
        self.b.emit_fn(OP_SELECTION_MERGE, [merge_lbl, SEL_CTRL_NONE])
        self.b.emit_fn(OP_BRANCH_CONDITIONAL, [cond.vid, then_lbl, else_lbl])

        self.b.emit_fn(OP_LABEL, [then_lbl])
        self._block_terminated = False
        self.emit_block(e.then_block)
        if not self._block_terminated:
            self.b.emit_fn(OP_BRANCH, [merge_lbl])

        if e.else_branch is not None:
            self.b.emit_fn(OP_LABEL, [else_lbl])
            self._block_terminated = False
            if isinstance(e.else_branch, Block):
                self.emit_block(e.else_branch)
            else:
                self._emit_if(e.else_branch)
            if not self._block_terminated:
                self.b.emit_fn(OP_BRANCH, [merge_lbl])

        self.b.emit_fn(OP_LABEL, [merge_lbl])
        self._block_terminated = False

    def emit_stmt(self, st: Stmt) -> None:
        if isinstance(st, LetStmt):
            if not isinstance(st.bind, IdentBind):
                raise SpirvCodegenError("E5105", "destructuring `let` unsupported in SPIR-V kernel", st.span)
            if st.init is None:
                raise SpirvCodegenError("E5105", "uninitialized `let` unsupported in SPIR-V SSA kernel", st.span)
            val = self.emit_expr(st.init)
            if st.type_expr is not None:
                tgt = self._map_type(_normalize_scalar_type(st.type_expr), st.span)
                val = self._coerce(val, tgt, st.span)
            if st.bind.name in self._assigned:
                var = self._new_variable(val.zc_type)
                self.b.emit_fn(OP_STORE, [var.ptr, val.vid])
                self.env[st.bind.name] = var
            else:
                self.env[st.bind.name] = val
            return
        if isinstance(st, ForStmt):
            self._emit_for(st)
            return
        if isinstance(st, AssignStmt):
            local = self.env.get(st.target.name) if isinstance(st.target, IdentExpr) else None
            if isinstance(local, _Var):
                ptr_id, elem_zct, is_mut = local.ptr, local.zc_type, True
            elif isinstance(st.target, IndexExpr):
                ptr_id, elem_zct, is_mut = self._emit_index_ptr(st.target)
            else:
                raise SpirvCodegenError("E5105", "outer scalar mutation forbidden inside SPIR-V kernel", st.span)
            if not is_mut:
                tgt_name = st.target.target.name if isinstance(st.target.target, IdentExpr) else "?"
                raise SpirvCodegenError("E5105", f"cannot write to read-only StorageBuffer {tgt_name!r}", st.span)
            rhs = self.emit_expr(st.value)
            if st.op is not None:
                cur = _Val(self._emit_result(OP_LOAD, self.b.scalar_type_id(elem_zct), ptr_id), elem_zct)
                rhs_coerced = self._coerce(rhs, elem_zct, st.span)
                op_key = st.op
                op_map: Dict[str, Dict[str, int]] = {
                    "f32": {"+": OP_F_ADD, "-": OP_F_SUB, "*": OP_F_MUL, "/": OP_F_DIV, "%": OP_F_REM},
                    "i32": {"+": OP_I_ADD, "-": OP_I_SUB, "*": OP_I_MUL, "/": OP_S_DIV, "%": OP_S_REM},
                    "u32": {"+": OP_I_ADD, "-": OP_I_SUB, "*": OP_I_MUL, "/": OP_U_DIV, "%": OP_U_MOD},
                }
                for int_ty in ("i32", "u32"):
                    op_map[int_ty].update({"&": OP_BITWISE_AND, "|": OP_BITWISE_OR, "^": OP_BITWISE_XOR})
                if op_key not in op_map[elem_zct]:
                    raise SpirvCodegenError("E5105", f"unsupported compound assignment {op_key!r}=", st.span)
                rhs = _Val(self._emit_result(op_map[elem_zct][op_key], self.b.scalar_type_id(elem_zct), cur.vid, rhs_coerced.vid), elem_zct)
            else:
                rhs = self._coerce(rhs, elem_zct, st.span)
            self.b.emit_fn(OP_STORE, [ptr_id, rhs.vid])
            return
        if isinstance(st, ExprStmt):
            if isinstance(st.expr, IfExpr):
                self._emit_if(st.expr)
                return
            self.emit_expr(st.expr)
            return
        if isinstance(st, BlockYieldStmt):
            return
        if isinstance(st, ReturnStmt):
            raise SpirvCodegenError("E5105", "`return` inside SPIR-V ParForStmt is forbidden", st.span)
        raise SpirvCodegenError("E5105", f"unsupported statement {type(st).__name__} inside SPIR-V kernel", getattr(st, "span", None))

    def _new_variable(self, zc_type: str) -> _Var:
        ptr_ty = self.b.t_pointer(SC_FUNCTION, self.b.scalar_type_id(zc_type))
        var_id = self.b.fresh_id()
        self._variables.extend(_encode_inst(OP_VARIABLE, [ptr_ty, var_id, SC_FUNCTION]))
        return _Var(var_id, zc_type)

    def _emit_for(self, st: ForStmt) -> None:
        start = self._coerce(self.emit_expr(st.start), "u32", st.span)
        end = self._coerce(self.emit_expr(st.end), "u32", st.span)
        counter = self._new_variable("u32")
        self.b.emit_fn(OP_STORE, [counter.ptr, start.vid])
        header, check, body, step, merge = (self.b.fresh_id() for _ in range(5))
        self.b.emit_fn(OP_BRANCH, [header])
        self.b.emit_fn(OP_LABEL, [header])
        self.b.emit_fn(OP_LOOP_MERGE, [merge, step, 0])
        self.b.emit_fn(OP_BRANCH, [check])
        self.b.emit_fn(OP_LABEL, [check])
        index = _Val(self._emit_result(OP_LOAD, self.t_u32, counter.ptr), "u32")
        more = self._emit_result(OP_U_LESS_THAN, self.t_bool, index.vid, end.vid)
        self.b.emit_fn(OP_BRANCH_CONDITIONAL, [more, body, merge])
        self.b.emit_fn(OP_LABEL, [body])
        outer = dict(self.env)
        self.env[st.var] = index
        self.emit_block(st.body)
        self.env = outer
        self.b.emit_fn(OP_BRANCH, [step])
        self.b.emit_fn(OP_LABEL, [step])
        following = self._emit_result(OP_I_ADD, self.t_u32, index.vid, self.b.const_u32(1))
        self.b.emit_fn(OP_STORE, [counter.ptr, following])
        self.b.emit_fn(OP_BRANCH, [header])
        self.b.emit_fn(OP_LABEL, [merge])

    def emit_block(self, blk: Block) -> None:
        outer = dict(self.env)
        self._emit_block_parts(blk)
        self.env = outer

    def _emit_block_parts(self, blk: Block) -> None:
        for st in blk.stmts:
            self.emit_stmt(st)
        if blk.tail_expr is not None:
            if isinstance(blk.tail_expr, IfExpr):
                self._emit_if(blk.tail_expr)
            else:
                self.emit_expr(blk.tail_expr)

    def build(self) -> bytes:
        entry_lbl = self.b.fresh_id()
        body_lbl = self.b.fresh_id()
        merge_lbl = self.b.fresh_id()

        self.b.emit_fn(OP_FUNCTION, [self.t_void, self.entry_id, FN_CTRL_NONE, self.fn_ty])
        self.b.emit_fn(OP_LABEL, [entry_lbl])
        entry_at = len(self.b.functions)

        # Load gid = gl_GlobalInvocationID.x (u32)
        gid_ptr = self._emit_result(OP_ACCESS_CHAIN, self.ptr_in_u32, self.gid_var, self.c_u32_0)
        gid_val = _Val(self._emit_result(OP_LOAD, self.t_u32, gid_ptr), "u32")

        # Load PushConstant field 0 = n (u32) and extra scalar params
        n_val = self._emit_pc_load(0, "u32")
        for idx, (sname, stype) in enumerate(self.scalar_params, start=1):
            self.env[sname] = self._emit_pc_load(idx, stype)

        # Bounds guard: execute body iff gid < n (i.e. skip when gid >= n)
        in_bounds = self._emit_result(OP_U_LESS_THAN, self.t_bool, gid_val.vid, n_val.vid)
        self.b.emit_fn(OP_SELECTION_MERGE, [merge_lbl, SEL_CTRL_NONE])
        self.b.emit_fn(OP_BRANCH_CONDITIONAL, [in_bounds, body_lbl, merge_lbl])

        self.b.emit_fn(OP_LABEL, [body_lbl])
        self.env[self.stmt.var] = gid_val
        self.emit_block(self.stmt.body)
        self.b.emit_fn(OP_BRANCH, [merge_lbl])

        self.b.emit_fn(OP_LABEL, [merge_lbl])
        self.b.emit_fn(OP_RETURN)
        self.b.emit_fn(OP_FUNCTION_END)
        # Function variables must open the first block.
        self.b.functions[entry_at:entry_at] = self._variables
        return self.b.finalize_bytes()


def _assigned_scalars(node: Any) -> Set[str]:
    """Names that are given a new value somewhere below `node`."""
    found: Set[str] = set()
    todo: List[Any] = [node]
    while todo:
        n = todo.pop()
        if isinstance(n, Block):
            todo.extend(n.stmts)
            todo.append(n.tail_expr)
        elif isinstance(n, IfExpr):
            todo.extend((n.then_block, n.else_branch))
        elif isinstance(n, ExprStmt):
            todo.append(n.expr)
        elif isinstance(n, ForStmt):
            todo.append(n.body)
        elif isinstance(n, AssignStmt) and isinstance(n.target, IdentExpr):
            found.add(n.target.name)
    return found


# ---------------------------------------------------------------------------
# Internal Structural SPIR-V 1.3 Validator (+ Optional `spirv-val`)
# ---------------------------------------------------------------------------


def validate_spirv_binary(
    data: bytes,
    *,
    run_external_spirv_val: bool = True,
) -> SpirvValidationReport:
    """Validate a binary SPIR-V 1.3 module structurally (+ optional `spirv-val`)."""
    errors: List[str] = []
    if len(data) < 20:
        return SpirvValidationReport(valid=False, errors=(f"module too small ({len(data)} bytes < 20)",))
    if len(data) % 4 != 0:
        return SpirvValidationReport(valid=False, errors=(f"module byte length {len(data)} not divisible by 4",))

    words = struct.unpack(f"<{len(data) // 4}I", data)
    magic, version, _generator, bound, schema = words[:5]

    if magic != SPIRV_MAGIC:
        errors.append(f"bad magic 0x{magic:08x} (expected 0x{SPIRV_MAGIC:08x})")
    if not (0x00010000 <= version <= 0x00010600):
        errors.append(f"unexpected SPIR-V version 0x{version:08x}")
    if bound == 0:
        errors.append("id bound must be > 0")
    if schema != 0:
        errors.append(f"non-zero schema {schema}")

    pc = 5
    inst_count = 0
    seen_defs: Set[int] = set()
    has_cap_shader = False
    has_mem_model = False
    has_entry_glcompute = False
    local_size: Tuple[int, int, int] = (0, 0, 0)
    in_function = False
    fn_count = 0
    in_block = False
    block_terminated = False
    last_section = 0
    var_desc_set: Dict[int, int] = {}
    var_binding: Dict[int, int] = {}

    while pc < len(words):
        first = words[pc]
        wc = (first >> 16) & 0xFFFF
        op = first & 0xFFFF
        if wc == 0:
            errors.append(f"zero word count at word {pc}")
            break
        if pc + wc > len(words):
            errors.append(f"truncated instruction {op} at word {pc} (needs {wc} words, have {len(words) - pc})")
            break
        operands = words[pc + 1 : pc + wc]
        inst_count += 1

        # Section ordering check (skip OpVariable inside functions)
        if op in _SECTION_ORDER and not (in_function and op == OP_VARIABLE):
            sec = _SECTION_ORDER[op]
            if sec < last_section and op != OP_FUNCTION:
                errors.append(f"instruction {_OPCODE_NAMES.get(op, op)} out of logical section order at word {pc}")
            if sec > last_section:
                last_section = sec

        # Result ID bounds & SSA uniqueness check
        res_pos = _RESULT_OPCODES.get(op)
        if res_pos is not None:
            if len(operands) < res_pos:
                errors.append(f"instruction {_OPCODE_NAMES.get(op, op)} missing result id at word {pc}")
            else:
                rid = operands[res_pos - 1]
                if rid == 0 or rid >= bound:
                    errors.append(f"result id %{rid} out of range (1..{bound - 1}) at word {pc}")
                elif rid in seen_defs:
                    errors.append(f"duplicate SSA result id %{rid} at word {pc}")
                else:
                    seen_defs.add(rid)

        if op == OP_CAPABILITY and operands and operands[0] == CAP_SHADER:
            has_cap_shader = True
        elif op == OP_MEMORY_MODEL:
            if len(operands) != 2:
                errors.append(f"OpMemoryModel expects 2 operands, got {len(operands)}")
            has_mem_model = True
        elif op == OP_ENTRY_POINT:
            if len(operands) >= 3 and operands[0] == EXEC_MODEL_GLCOMPUTE:
                has_entry_glcompute = True
        elif op == OP_EXECUTION_MODE:
            if len(operands) >= 5 and operands[1] == EXEC_MODE_LOCAL_SIZE:
                local_size = (operands[2], operands[3], operands[4])
        elif op == OP_DECORATE:
            if len(operands) >= 3 and operands[1] == DEC_DESCRIPTOR_SET:
                var_desc_set[operands[0]] = operands[2]
            elif len(operands) >= 3 and operands[1] == DEC_BINDING:
                var_binding[operands[0]] = operands[2]
        elif op == OP_FUNCTION:
            if in_function:
                errors.append(f"nested OpFunction at word {pc}")
            in_function = True
            fn_count += 1
            in_block = False
            block_terminated = False
        elif op == OP_FUNCTION_END:
            if not in_function:
                errors.append(f"OpFunctionEnd outside OpFunction at word {pc}")
            if in_block and not block_terminated:
                errors.append(f"unterminated basic block before OpFunctionEnd at word {pc}")
            in_function = False
            in_block = False
        elif op == OP_LABEL:
            if not in_function:
                errors.append(f"OpLabel outside OpFunction at word {pc}")
            if in_block and not block_terminated:
                errors.append(f"unterminated basic block before new OpLabel at word {pc}")
            in_block = True
            block_terminated = False
        elif op in (OP_BRANCH, OP_BRANCH_CONDITIONAL, OP_RETURN):
            if not in_block:
                errors.append(f"terminator {_OPCODE_NAMES.get(op, op)} outside basic block at word {pc}")
            block_terminated = True

        pc += wc

    if not has_cap_shader:
        errors.append("missing OpCapability Shader")
    if not has_mem_model:
        errors.append("missing OpMemoryModel")
    if not has_entry_glcompute:
        errors.append("missing OpEntryPoint GLCompute")
    if local_size[0] == 0 or local_size[1] == 0 or local_size[2] == 0:
        errors.append(f"missing or zero LocalSize execution mode: {local_size}")
    if fn_count == 0:
        errors.append("module defines zero functions")
    if in_function:
        errors.append("unclosed OpFunction (missing OpFunctionEnd)")

    # Duplicate (descriptor_set, binding) detection
    pairs: List[Tuple[int, int]] = []
    seen_pairs: Set[Tuple[int, int]] = set()
    for vid, bidx in sorted(var_binding.items(), key=lambda kv: kv[1]):
        dset = var_desc_set.get(vid, 0)
        pair = (dset, bidx)
        if pair in seen_pairs:
            errors.append(f"duplicate descriptor binding (set={dset}, binding={bidx})")
        seen_pairs.add(pair)
        pairs.append(pair)

    ext_used = False
    ext_out = ""
    if run_external_spirv_val and not errors:
        spirv_val = shutil.which("spirv-val")
        if spirv_val:
            ext_used = True
            with tempfile.TemporaryDirectory(prefix="zc_spvval_") as td:
                spv_path = Path(td) / "kernel.spv"
                spv_path.write_bytes(data)
                proc = subprocess.run(
                    [spirv_val, "--target-env", "spv1.3", str(spv_path)],
                    capture_output=True,
                    text=True,
                )
                ext_out = ((proc.stdout or "") + (proc.stderr or "")).strip()
                if proc.returncode != 0:
                    errors.append(f"spirv-val failed (exit {proc.returncode}): {ext_out}")

    return SpirvValidationReport(
        valid=(len(errors) == 0),
        errors=tuple(errors),
        magic=magic,
        version=version,
        bound=bound,
        word_count=len(words),
        instruction_count=inst_count,
        local_size=local_size,
        bindings=tuple(pairs),
        external_validator_used=ext_used,
        external_validator_output=ext_out,
    )


# ---------------------------------------------------------------------------
# Public Entrypoint
# ---------------------------------------------------------------------------


def emit_spirv_par_for(
    stmt: ParForStmt,
    kernel_name: str = "zc_spirv_kernel",
    params: Sequence[Any] = (),
    *,
    local_size_x: int = 64,
    entry_point: str = "main",
    type_map: Optional[Mapping[Any, Any]] = None,
    validate: bool = True,
    run_external_spirv_val: bool = True,
) -> SpirvModule:
    """Compile a `ParForStmt` AST node directly to a validated SPIR-V 1.3 binary."""
    if not isinstance(stmt, ParForStmt):
        raise SpirvCodegenError(
            "E5105",
            f"emit_spirv_par_for expects ParForStmt, got {type(stmt).__name__}",
            getattr(stmt, "span", None),
        )
    if local_size_x not in _VALID_LOCAL_SIZES:
        raise SpirvCodegenError(
            "E5106",
            f"unsupported SPIR-V local_size_x={local_size_x}; expected one of {sorted(_VALID_LOCAL_SIZES)}",
            stmt.span,
        )

    resolved_params = (
        tuple(_extract_param_info(p) for p in params)
        if params
        else _infer_spirv_params(stmt, type_map)
    )
    emitter = _SpirvEmitter(stmt, kernel_name, resolved_params, local_size_x, entry_point)
    binary = emitter.build()
    report = (
        validate_spirv_binary(binary, run_external_spirv_val=run_external_spirv_val)
        if validate
        else SpirvValidationReport(valid=True, magic=SPIRV_MAGIC, version=SPIRV_VERSION_1_3)
    )
    if validate and not report.valid:
        raise SpirvCodegenError("E5106", f"SPIR-V 1.3 validation failed: {'; '.join(report.errors)}", stmt.span)

    disasm = disassemble_spirv(binary)
    digest = hashlib.sha256(binary).hexdigest()
    return SpirvModule(
        kernel_name=kernel_name,
        entry_point=entry_point,
        binary=binary,
        disassembly=disasm,
        local_size_x=local_size_x,
        local_size_y=1,
        local_size_z=1,
        bindings=tuple(emitter.bindings),
        push_constants=emitter.push_constants,
        push_constant_bytes=emitter.push_constant_bytes,
        sha256=digest,
        validation=report,
    )


__all__ = [
    "SPIRV_MAGIC",
    "SPIRV_VERSION_1_3",
    "SPIRV_GENERATOR_ZC",
    "SpirvCodegenError",
    "SpirvBindingSpec",
    "SpirvPushConstantField",
    "SpirvValidationReport",
    "SpirvModule",
    "FusedParForResult",
    "encode_f32_bits_exact",
    "disassemble_spirv",
    "validate_spirv_binary",
    "fuse_par_for_pair",
    "emit_spirv_par_for",
]
