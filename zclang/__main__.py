"""Module entrypoint for `python3 -m zclang`."""

from __future__ import annotations

import sys

from zclang.driver import main

if __name__ == "__main__":
    raise SystemExit(main())
