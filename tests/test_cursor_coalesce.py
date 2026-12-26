from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZCLANG = [sys.executable, "-m", "zclang"]

SRC = """
import "std/stream"

fn parse_hdr(const buf: u8[]) -> u64 ! i32 {
    cur := cursor_new(buf)
    a := cur.read_u16_be_cur(buf)?
    b := cur.read_u32_be_cur(buf)?
    c := cur.read_u8(buf)?
    d := cur.read_u16_le_cur(buf)?
    if cur.pos != 9 {
        return Err(-99i32)
    }
    Ok(u64(a) + u64(b) + u64(c) + u64(d))
}

fn main() -> i32 {
    pkt := [0x01u8, 0x02u8, 0x00u8, 0x00u8, 0x01u8, 0x00u8, 0x05u8, 0x03u8, 0x00u8]
    v := switch parse_hdr(pkt[0..9]) {
        Ok(x) => x
        Err(_) => return 1
    }
    // 0x0102 (258) + 0x00000100 (256) + 5 + 0x0003 (3) = 522
    if v != 522u64 {
        return 2
    }
    // Truncated buffer MUST fail cleanly with Err(-1)
    rc := switch parse_hdr(pkt[0..8]) {
        Ok(_) => 3i32
        Err(e) => if e == -1i32 { 0i32 } else { 4i32 }
    }
    rc
}
"""


def test_cursor_coalesce() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        zc_file = d / "cc_test.zc"
        c_file = d / "cc_test.c"
        out_bin = d / "cc_test"
        zc_file.write_text(SRC, encoding="utf-8")

        p_emit = subprocess.run(
            [*ZCLANG, "--strict-syntax", "--emit-c", str(c_file), "--explain-opt", str(zc_file)],
            cwd=str(ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert p_emit.returncode == 0, f"emit-c failed: {p_emit.stderr}"
        c_text = c_file.read_text(encoding="utf-8")
        assert "/* [ZC CURSOR-COALESCE] 4 reads (9B) -> 1 upfront guard */" in c_text
        assert "StreamCursor Coalesced Reads: 1" in p_emit.stderr

        p_bin = subprocess.run(
            [*ZCLANG, "--strict-syntax", "--opt", "O3", str(zc_file), "-o", str(out_bin)],
            cwd=str(ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert p_bin.returncode == 0, f"compile failed: {p_bin.stderr}"
        p_run = subprocess.run([str(out_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert p_run.returncode == 0, f"run failed rc={p_run.returncode}"
    print("PASS test_cursor_coalesce")


if __name__ == "__main__":
    test_cursor_coalesce()
    print("ALL CURSOR COALESCE TESTS PASSED")
