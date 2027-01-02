"""Layout of C aggregates, asked from the C compiler itself.

Offsets depend on attributes, bitfields, unions and the target. Rather than
redo those rules, compile the translation unit with a table of `sizeof` and
`offsetof` appended and read the numbers back from the assembly.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import os
import platform
import re
import shutil
import subprocess
import sys
from typing import Dict, List, Tuple

_PROBE = "zc_layout_probe__"


class LayoutError(RuntimeError):
    pass


def _compile(text: str) -> str:
    cc = os.environ.get("CC") or shutil.which("gcc") or shutil.which("cc")
    if not cc:
        raise LayoutError("a C compiler is needed to lay out structs")
    failure = ""
    target = []
    if sys.platform == "darwin":
        # What follows reads ELF assembly. The same CPU's Linux target, which is what
        # kernel code is built for, lays aggregates out the same way.
        arch = "aarch64" if platform.machine() in ("arm64", "aarch64") else "x86_64"
        target = [f"--target={arch}-linux-gnu"]
    # Kernel headers hold asm that only assembles without PIE.
    for extra in (["-mcmodel=kernel"], []):
        run = subprocess.run(
            [cc, *target, "-S", "-O1", "-w", "-fno-pie", "-fno-common", *extra, "-x", "cpp-output", "-", "-o", "-"],
            input=text, capture_output=True, text=True, timeout=120,
        )
        if run.returncode == 0:
            return _uncommented(run.stdout)
        failure = run.stderr
    first = next((line for line in failure.splitlines() if "error" in line), failure[:200])
    raise LayoutError(f"the C compiler could not lay out the struct: {first.strip()}")


def _uncommented(asm: str) -> str:
    """`asm` without the `#` (x86) or `//` (arm) comments clang puts after directives."""
    code = re.compile(r'(?:"(?:\\.|[^"\\])*"|[^"#/]|/(?!/))*')
    return "\n".join(code.match(line).group().rstrip() for line in asm.splitlines())


def ask(source: str, expressions: List[str]) -> List[int]:
    """Value of each constant C expression, in the context of `source`."""
    text = (
        f"{source}\nconst unsigned long long {_PROBE}[] __attribute__((__used__)) = {{\n"
        + ",\n".join(expressions)
        + "\n};\n"
    )
    return _read(_compile(text), len(expressions))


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


@dataclass
class DataObject:
    """A variable as the compiler emits it: bytes, plus the addresses inside."""

    size: int
    section: str
    data: bytearray
    addresses: Dict[int, Tuple[str, int]] = field(default_factory=dict)  # offset -> (symbol, addend)


def compile_data(source: str, names: List[str]) -> str:
    """Assembly of `source`, with every variable in `names` kept."""
    keep = ",\n".join(f"&{name}" for name in names)
    return _compile(f"{source}\nstatic const void *zc_keep__[] __attribute__((__used__)) = {{\n{keep}\n}};\n")


def read_object(asm: str, name: str) -> DataObject:
    lines = [line.strip() for line in asm.splitlines()]
    section = ".text"
    size = None
    found = None
    for number, line in enumerate(lines):
        if line.startswith(".section"):
            section = line.split(None, 1)[1].split(",")[0].strip().strip('"')
        elif line in (".text", ".data", ".bss"):
            section = line
        elif line.startswith((".comm\t", ".comm ")):
            symbol, length = line.split(None, 1)[1].split(",")[:2]
            if symbol.strip() == name:
                return DataObject(int(length), ".bss", bytearray(int(length)))
        elif line.startswith(".size") and line.split(None, 1)[1].split(",")[0].strip() == name:
            size = int(line.rsplit(",", 1)[1])
        elif line == f"{name}:":
            found, where = number, section
    if found is None or size is None:
        raise LayoutError(f"the compiler emitted no data for `{name}`")
    obj = DataObject(size, where, bytearray())
    widths = {".quad": 8, ".long": 4, ".value": 2, ".short": 2, ".word": 2, ".byte": 1}
    if re.search(r"^\s*\.xword\s", asm, re.M):  # arm64, where a word is four bytes
        widths.update({".xword": 8, ".hword": 2, ".word": 4})
    for line in lines[found + 1 :]:
        directive, _, operand = line.replace("\t", " ").partition(" ")
        operand = operand.strip()
        width = widths.get(directive)
        if width:
            if re.fullmatch(r"-?\d+", operand):
                obj.data += (int(operand) % (1 << (8 * width))).to_bytes(width, "little")
                continue
            m = re.fullmatch(r"([A-Za-z_.][\w.]*)(?:\s*([+-])\s*(\d+))?", operand)
            if width != 8 or not m:
                raise LayoutError(f"initializer of `{name}` holds `{operand}`: not supported yet")
            addend = int(m.group(3) or 0) * (-1 if m.group(2) == "-" else 1)
            obj.addresses[len(obj.data)] = (m.group(1), addend)
            obj.data += bytes(8)
        elif directive in (".zero", ".space"):
            obj.data += bytes(int(operand.split(",")[0]))
        elif directive in (".string", ".asciz", ".ascii"):
            obj.data += _string_bytes(operand) + (b"" if directive == ".ascii" else b"\0")
        else:
            break
    if len(obj.data) != obj.size:
        raise LayoutError(f"could not read the {obj.size} bytes of `{name}` from the compiler output")
    return obj


def string_at(asm: str, label: str) -> bytes:
    """The text of a string literal the compiler named `label`."""
    lines = [line.strip() for line in asm.splitlines()]
    for number, line in enumerate(lines[:-1]):
        if line == f"{label}:":
            directive, _, operand = lines[number + 1].replace("\t", " ").partition(" ")
            if directive in (".string", ".asciz"):
                return _string_bytes(operand.strip())
            break
    raise LayoutError(f"an initializer points at `{label}`, which is not a string: not supported yet")


def _string_bytes(quoted: str) -> bytes:
    simple = {"n": 10, "t": 9, "r": 13, "f": 12, "b": 8, '"': 34, "\\": 92}
    out = bytearray()
    for m in re.finditer(r"\\([0-7]{1,3})|\\(.)|([^\\])", quoted[1:-1], re.S):
        if m.group(1):
            out.append(int(m.group(1), 8))
        elif m.group(2):
            out.append(simple[m.group(2)])
        else:
            out += m.group(3).encode()
    return bytes(out)
