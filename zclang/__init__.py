"""ZcLang -> Certified C11 -> GCC/Clang -O3 Compiler Package."""

from __future__ import annotations

from zclang.aara_verifier import AaraCertificateReport, FnAaraCertificate, verify_aara_bounds
from zclang.codegen_c11 import emit_c11, emit_c11_header
from zclang.driver import build_analysis_json, compile_source, main, simd_and_march_flags
from zclang.errors import (
    EXIT_AARA,
    EXIT_C11_BACKEND,
    EXIT_CLI_IO,
    EXIT_OK,
    EXIT_QTT_REGION,
    EXIT_STORAGE,
    EXIT_SYNTAX,
    EXIT_TYPE,
    Diagnostic,
    SourceSpan,
    ZcError,
)
from zclang.lexer import tokenize
from zclang.monomorphize import monomorphize_program
from zclang.parser import parse_source, parse_tokens
from zclang.qtt_regions import QttRegionReport, analyze_qtt_regions
from zclang.storage_coloring import StorageClass, StorageColorReport, analyze_storage_coloring
from zclang.typecheck import check_program

__all__ = [
    "EXIT_OK",
    "EXIT_CLI_IO",
    "EXIT_SYNTAX",
    "EXIT_TYPE",
    "EXIT_QTT_REGION",
    "EXIT_STORAGE",
    "EXIT_AARA",
    "EXIT_C11_BACKEND",
    "Diagnostic",
    "SourceSpan",
    "ZcError",
    "tokenize",
    "parse_tokens",
    "parse_source",
    "monomorphize_program",
    "check_program",
    "QttRegionReport",
    "analyze_qtt_regions",
    "StorageClass",
    "StorageColorReport",
    "analyze_storage_coloring",
    "FnAaraCertificate",
    "AaraCertificateReport",
    "verify_aara_bounds",
    "emit_c11",
    "emit_c11_header",
    "simd_and_march_flags",
    "build_analysis_json",
    "compile_source",
    "main",
]
