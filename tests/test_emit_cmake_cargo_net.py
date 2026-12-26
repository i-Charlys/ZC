from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZCLANG = [sys.executable, "-m", "zclang"]

LIB_SRC = """
pub struct PktHdr {
    pub magic: u16,
    pub seq: u32,
}

pub extern "C" fn zc_add_u32(a: u32, b: u32) -> u32 {
    a + b
}

pub extern "C" fn zc_sum_slice(const data: u8[]) -> u64 {
    acc := 0u64
    i := 0usize
    while i < data.len {
        acc += u64(data[i])
        i += 1usize
    }
    acc
}
"""

COALESCE_EXT_SRC = """
import "std/stream"

struct Hdr {
    seq: u32,
}

fn parse_ext(const buf: u8[]) -> u64 ! i32 {
    cur := cursor_new(buf)
    h := Hdr { seq: 0u32 }
    a: u16 := cur.read_u16_be_cur(buf)?
    _ := cur.read_u8(buf)?
    h.seq = cur.read_u32_be_cur(buf)?
    Ok(u64(a) + u64(h.seq))
}

fn main() -> i32 {
    pkt := [0x00u8, 0x0Au8, 0xFFu8, 0x00u8, 0x00u8, 0x01u8, 0x00u8]
    v := switch parse_ext(pkt[0..7]) {
        Ok(x) => x
        Err(_) => return 1
    }
    if v != 266u64 { return 2 }
    rc := switch parse_ext(pkt[0..6]) {
        Ok(_) => 3i32
        Err(e) => if e == -1i32 { 0i32 } else { 4i32 }
    }
    rc
}
"""

NET_BATCH_C = r"""
#define _GNU_SOURCE
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>
#include "zc_net_batch.h"

int main(void) {
    int rx_fd = socket(AF_INET, SOCK_DGRAM, 0);
    int tx_fd = socket(AF_INET, SOCK_DGRAM, 0);
    assert(rx_fd >= 0 && tx_fd >= 0);

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = 0;
    assert(bind(rx_fd, (struct sockaddr *)&addr, sizeof(addr)) == 0);

    socklen_t alen = sizeof(addr);
    assert(getsockname(rx_fd, (struct sockaddr *)&addr, &alen) == 0);

    ZcNetPoller poller;
    assert(zc_net_poller_init(&poller));
    assert(zc_net_poller_add_rx(&poller, rx_fd, 42u));

    static ZcNetBatch tx_batch;
    static ZcNetBatch rx_batch;
    zc_net_batch_init(&tx_batch, tx_fd);
    zc_net_batch_init(&rx_batch, rx_fd);

    const char *msg0 = "hello-zc-batch-0";
    const char *msg1 = "hello-zc-batch-1";
    assert(zc_net_batch_stage_tx(&tx_batch, msg0, (uint16_t)strlen(msg0),
                                 (const struct sockaddr *)&addr, alen) == 0);
    assert(zc_net_batch_stage_tx(&tx_batch, msg1, (uint16_t)strlen(msg1),
                                 (const struct sockaddr *)&addr, alen) == 1);
    int sent = zc_net_batch_flush_tx(&tx_batch);
    assert(sent == 2);

    ZcNetReadyEvent evs[4];
    int ready = zc_net_poller_wait(&poller, evs, 4u, 500);
    assert(ready == 1 && evs[0].fd == rx_fd && evs[0].user_tag == 42u);

    int recvd = zc_net_batch_recv(&rx_batch, 8u);
    assert(recvd == 2);
    assert(rx_batch.rx_lens[0] == strlen(msg0));
    assert(memcmp(rx_batch.rx_buf[0], msg0, rx_batch.rx_lens[0]) == 0);
    assert(rx_batch.rx_lens[1] == strlen(msg1));
    assert(memcmp(rx_batch.rx_buf[1], msg1, rx_batch.rx_lens[1]) == 0);

    zc_net_poller_destroy(&poller);
    close(tx_fd);
    close(rx_fd);
    printf("PASS zc_net_batch + ZcNetPoller\n");
    return 0;
}
"""


def test_emit_cmake_and_cargo() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        zc_file = d / "zclib.zc"
        zc_file.write_text(LIB_SRC, encoding="utf-8")
        cm_dir = d / "cmake_pkg"
        cg_dir = d / "cargo_pkg"

        p = subprocess.run(
            [
                *ZCLANG,
                "--strict-syntax",
                "--emit-cmake",
                str(cm_dir),
                "--emit-cargo",
                str(cg_dir),
                str(zc_file),
            ],
            cwd=str(ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert p.returncode == 0, f"zclang failed: {p.stderr}"
        assert (cm_dir / "CMakeLists.txt").is_file()
        assert (cm_dir / "zclibConfig.cmake").is_file()
        assert (cm_dir / "include" / "zclib.h").is_file()
        assert (cm_dir / "src" / "zclib.c").is_file()

        assert (cg_dir / "Cargo.toml").is_file()
        assert (cg_dir / "build.rs").is_file()
        assert (cg_dir / "src" / "lib.rs").is_file()
        assert (cg_dir / "include" / "zclib.h").is_file()

        # Build and run a CMake consumer
        consumer_dir = d / "consumer"
        consumer_dir.mkdir()
        (consumer_dir / "main.c").write_text(
            '#include <assert.h>\n#include "zclib.h"\n'
            "int main(void) {\n"
            "  assert(zc_add_u32(19u, 23u) == 42u);\n"
            "  const uint8_t arr[4] = {1, 2, 3, 4};\n"
            "  ZcSlice_u8 sl = { arr, 4u };\n"
            "  assert(zc_sum_slice(sl) == 10u);\n"
            "  return 0;\n"
            "}\n",
            encoding="utf-8",
        )
        (consumer_dir / "CMakeLists.txt").write_text(
            "cmake_minimum_required(VERSION 3.16)\n"
            "project(consumer LANGUAGES C)\n"
            f'add_subdirectory("{cm_dir.as_posix()}" zclib_sub)\n'
            "add_executable(consumer main.c)\n"
            "target_link_libraries(consumer PRIVATE zc::zclib)\n",
            encoding="utf-8",
        )
        cm_build = d / "cm_build"
        subprocess.run(
            ["cmake", "-S", str(consumer_dir), "-B", str(cm_build)],
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        subprocess.run(
            ["cmake", "--build", str(cm_build)],
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        subprocess.run([str(cm_build / "consumer")], check=True)

        # Build Cargo sys-crate
        subprocess.run(
            ["cargo", "build"],
            cwd=str(cg_dir),
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
    print("PASS test_emit_cmake_and_cargo")


def test_cursor_coalesce_extended() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        zc_file = d / "cc_ext.zc"
        c_file = d / "cc_ext.c"
        out_bin = d / "cc_ext"
        zc_file.write_text(COALESCE_EXT_SRC, encoding="utf-8")

        p_emit = subprocess.run(
            [*ZCLANG, "--strict-syntax", "--emit-c", str(c_file), str(zc_file)],
            cwd=str(ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert p_emit.returncode == 0, f"emit-c failed: {p_emit.stderr}"
        c_text = c_file.read_text(encoding="utf-8")
        assert "/* [ZC CURSOR-COALESCE] 3 reads (7B) -> 1 upfront guard */" in c_text

        subprocess.run(
            [*ZCLANG, "--strict-syntax", "--opt", "O3", str(zc_file), "-o", str(out_bin)],
            cwd=str(ROOT),
            check=True,
        )
        subprocess.run([str(out_bin)], check=True)
    print("PASS test_cursor_coalesce_extended")


def test_net_batch_ubsan() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        c_file = d / "net_batch_test.c"
        out_bin = d / "net_batch_test"
        c_file.write_text(NET_BATCH_C, encoding="utf-8")
        subprocess.run(
            [
                "gcc",
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-UNDEBUG",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                f"-I{ROOT / 'csrc'}",
                str(c_file),
                "-o",
                str(out_bin),
            ],
            check=True,
        )
        subprocess.run([str(out_bin)], check=True)
    print("PASS test_net_batch_ubsan")


if __name__ == "__main__":
    test_emit_cmake_and_cargo()
    test_cursor_coalesce_extended()
    test_net_batch_ubsan()
    print("ALL NEW INTEGRATION TESTS PASSED")
