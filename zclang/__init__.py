"""ZcLang -> Certified C11 -> GCC/Clang -O3 Compiler Package (lazy-loaded)."""

from __future__ import annotations

import importlib
from typing import Any

_LAZY_EXPORTS = {
    "EXIT_OK": ("zclang.errors", "EXIT_OK"),
    "EXIT_CLI_IO": ("zclang.errors", "EXIT_CLI_IO"),
    "EXIT_SYNTAX": ("zclang.errors", "EXIT_SYNTAX"),
    "EXIT_TYPE": ("zclang.errors", "EXIT_TYPE"),
    "EXIT_QTT_REGION": ("zclang.errors", "EXIT_QTT_REGION"),
    "EXIT_STORAGE": ("zclang.errors", "EXIT_STORAGE"),
    "EXIT_AARA": ("zclang.errors", "EXIT_AARA"),
    "EXIT_C11_BACKEND": ("zclang.errors", "EXIT_C11_BACKEND"),
    "Diagnostic": ("zclang.errors", "Diagnostic"),
    "SourceSpan": ("zclang.errors", "SourceSpan"),
    "ZcError": ("zclang.errors", "ZcError"),
    "tokenize": ("zclang.lexer", "tokenize"),
    "parse_tokens": ("zclang.parser", "parse_tokens"),
    "parse_source": ("zclang.parser", "parse_source"),
    "monomorphize_program": ("zclang.monomorphize", "monomorphize_program"),
    "check_program": ("zclang.typecheck", "check_program"),
    "QttRegionReport": ("zclang.qtt_regions", "QttRegionReport"),
    "analyze_qtt_regions": ("zclang.qtt_regions", "analyze_qtt_regions"),
    "StorageClass": ("zclang.storage_coloring", "StorageClass"),
    "StorageColorReport": ("zclang.storage_coloring", "StorageColorReport"),
    "analyze_storage_coloring": ("zclang.storage_coloring", "analyze_storage_coloring"),
    "FnAaraCertificate": ("zclang.aara_verifier", "FnAaraCertificate"),
    "AaraCertificateReport": ("zclang.aara_verifier", "AaraCertificateReport"),
    "verify_aara_bounds": ("zclang.aara_verifier", "verify_aara_bounds"),
    "emit_c11": ("zclang.codegen_c11", "emit_c11"),
    "emit_c11_header": ("zclang.codegen_c11", "emit_c11_header"),
    "simd_and_march_flags": ("zclang.driver", "simd_and_march_flags"),
    "build_analysis_json": ("zclang.driver", "build_analysis_json"),
    "compile_source": ("zclang.driver", "compile_source"),
    "main": ("zclang.driver", "main"),
}

__all__ = list(_LAZY_EXPORTS.keys())


def __getattr__(name: str) -> Any:
    target = _LAZY_EXPORTS.get(name)
    if target is not None:
        mod = importlib.import_module(target[0])
        val = getattr(mod, target[1])
        globals()[name] = val
        return val
    raise AttributeError(f"module 'zclang' has no attribute {name!r}")
