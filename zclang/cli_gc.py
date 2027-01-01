"""Command-line entry that skips cyclic garbage collection in one-shot runs.

A compile allocates many AST and proof objects that all live until exit, so the
collector rescans them for nothing (10 to 25% of the front end). `gc.freeze`
also spares the final collection at shutdown. Long-lived commands keep it.
"""

from __future__ import annotations

import gc
import sys
from typing import Optional

_LONG_LIVED = frozenset({"lsp", "bridge", "agent-loop", "synth"})


def run_cli(*, prog: Optional[str] = None) -> int:
    argv = sys.argv[1:]
    one_shot = not argv or argv[0] not in _LONG_LIVED
    if one_shot:
        gc.disable()
    from zclang.driver import main

    try:
        return main(prog=prog)
    finally:
        if one_shot:
            gc.freeze()
