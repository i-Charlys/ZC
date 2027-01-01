"""Layout of C aggregates, asked from the C compiler itself.

Offsets depend on attributes, bitfields, unions and the target. Rather than
redo those rules, compile the translation unit with a table of `sizeof` and
`offsetof` appended and read the numbers back from the assembly.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
from typing import List, Optional

_PROBE = "zc_layout_probe__"


class LayoutError(RuntimeError):
    pass


def ask(source: str, expressions: List[str]) -> List[int]:
    """Value of each constant C expression, in the context of `source`."""
    cc = os.environ.get("CC") or shutil.which("gcc") or shutil.which("cc")
    if not cc:
        raise LayoutError("a C compiler is needed to lay out structs")
    text = (
        f"{source}\nconst unsigned long long {_PROBE}[] __attribute__((__used__)) = {{\n"
        + ",\n".join(expressions)
        + "\n};\n"
    )
    failure = ""
    # Kernel headers hold asm that only assembles without PIE.
    for extra in (["-mcmodel=kernel"], []):
        run = subprocess.run(
            [cc, "-S", "-O1", "-w", "-fno-pie", *extra, "-x", "cpp-output", "-", "-o", "-"],
            input=text, capture_output=True, text=True, timeout=120,
        )
        if run.returncode == 0:
            return _read(run.stdout, len(expressions))
        failure = run.stderr
    first = next((line for line in failure.splitlines() if "error" in line), failure[:200])
    raise LayoutError(f"the C compiler could not lay out the struct: {first.strip()}")


def _read(asm: str, count: int) -> List[int]:
    values: List[int] = []
    lines = iter(asm.splitlines())
    for line in lines:
        if line.strip() == f"{_PROBE}:":
            break
    for line in lines:
        m = re.match(r"\s*\.(quad|xword|dword|8byte|zero|space)\s+(-?\d+)\s*$", line)
        if not m:
            break
        if m.group(1) in ("zero", "space"):
            values.extend([0] * (int(m.group(2)) // 8))
        else:
            values.append(int(m.group(2)))
    if len(values) < count:
        raise LayoutError("could not read the struct layout from the compiler output")
    return values[:count]
