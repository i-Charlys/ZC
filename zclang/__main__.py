"""Module entrypoint for `python3 -m zclang`."""

from __future__ import annotations

import sys

from zclang.cli_gc import run_cli

if __name__ == "__main__":
    raise SystemExit(run_cli())
