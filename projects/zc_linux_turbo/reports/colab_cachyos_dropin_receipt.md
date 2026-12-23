{
  "nbformat": 4,
  "nbformat_minor": 5,
  "metadata": {
    "jupytext": {
      "notebook_metadata_filter": "-all",
      "cell_metadata_filter": "-all",
      "text_representation": {
        "extension": ".md",
        "format_name": "markdown"
      }
    },
    "kernelspec": {
      "name": "python3",
      "language": "python",
      "display_name": "Python 3 (ipykernel)"
    }
  },
  "cells": [
    {
      "id": "424bfab3",
      "cell_type": "markdown",
      "source": "# ZC Verification Receipt\n\n- **Schema**: `zc.verify_receipt.v1`\n- **Receipt SHA-256**: `072eaefbba689d0ce1ac284329f956c8f5ba6b817ec4afb6de71712057122019`\n- **Target**: `x86_64-unknown-linux-gnu` (`1bb87e07be9e`)\n- **Flags**: `-O3 -mcmodel=kernel -mno-sse -mno-avx` (`71bf0eff7599`)\n- **All Verified**: `False`\n\n## Summary\n\n| Bucket | Count |\n| --- | ---: |\n| Proven (Lean 4 Core) | 0 |\n| Assumed (`silicon_op` / FFI / `opaque_asm`) | 0 |\n| Unverified (fallback `.o` / rejected proofs) | 4 |\n| ABI checks unsound | 0 |\n\n## Unverified\n\n- `lib/string.c` \u2014 status: `fallback`, reason: `lifted_compile_failed`\n- `lib/kfifo.c` \u2014 status: `fallback`, reason: `lifted_compile_failed`\n- `lib/hexdump.c` \u2014 status: `fallback`, reason: `lifted_compile_failed`\n- `lib/crc32.c` \u2014 status: `fallback`, reason: `lifted_compile_failed`",
      "metadata": {}
    }
  ]
}