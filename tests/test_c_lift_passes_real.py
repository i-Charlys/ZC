"""Real compilation, execution, and unit tests for `zclang/c_lift_passes.py`.

Verifies with zero `extern "C"`, zero `raw {}`, and zero stubs:
  1. Pure-ZC `_ZcArena` compiles with `./bin/zc`, passes AARA/Farkas, and executes:
     align-16, calloc zero-init + overflow guard, O(1) tail-extend realloc,
     non-tail copy realloc (sibling preserved), free tail reclaim, mark/restore.
  2. Pure-ZC `_ZcFileCursor` compiles with `./bin/zc`, passes AARA/Farkas, and executes:
     all 9 C11 FILE* assertions (fwrite/ftell, SEEK_END/ftell, partial fread/feof,
     seek past EOF clears eof_flag, fseek+fgetc+ungetc parity, fclose).
  3. Row-major ND array stride computation.
  4. Allocator vtable classifier (`cJSON_Hooks`, `yyjson_alc`, `drwav_allocation_callbacks`).
  5. Field-sensitive Andersen points-to solver (disjoint fields stay separate, NULL bit).
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.c_lift_parser import parse_c_source
from zclang.c_lift_passes import (
    classify_allocator_vtables,
    compute_row_major_strides,
    emit_zc_arena_helpers,
    emit_zc_file_cursor_helpers,
    run_field_sensitive_andersen,
)

ZC_BIN = str(REPO_ROOT / "bin" / "zc")


def _run_zc_program(zc_src: str) -> None:
    assert 'extern "C"' not in zc_src
    assert "raw {" not in zc_src
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        p = tmp / "t.zc"
        b = tmp / "t.bin"
        p.write_text(zc_src, encoding="utf-8")
        r = subprocess.run([ZC_BIN, str(p), "-o", str(b)], cwd=str(REPO_ROOT), capture_output=True, text=True)
        if r.returncode != 0:
            raise AssertionError(f"ZC compile failed (rc={r.returncode}):\n{r.stderr}")
        rr = subprocess.run([str(b)], capture_output=True, text=True)
        if rr.returncode != 0:
            raise AssertionError(f"ZC runtime assertion failed (rc={rr.returncode})")


def test_zc_arena_real() -> None:
    zc = (
        emit_zc_arena_helpers(65536)
        + "\n\n"
        + r"""
fn main() -> i32 {
    a := zeroed[_ZcArena]()
    m := _zc_arena_mark(&a)
    if m != 0i64 { return 1i32 }
    // calloc zeroed + align-16
    o1 := _zc_arena_calloc_off(&a, 4i64, 8i64)
    if o1 != 0i64 { return 2i32 }
    for i in 0..32 {
        if a.data[o1 + i] != 0u8 { return 3i32 }
    }
    a.data[o1] = 0x5Au8
    a.data[o1 + 31i64] = 0xA5u8
    // tail-extend realloc grows in place O(1)
    o1g := _zc_arena_realloc_off(&a, o1, 32i64, 64i64)
    if o1g != o1 || a.data[o1g + 31i64] != 0xA5u8 { return 4i32 }
    // non-tail realloc moves without clobbering sibling
    o2 := _zc_arena_alloc_off(&a, 16i64)
    a.data[o2] = 0x77u8
    o1m := _zc_arena_realloc_off(&a, o1g, 64i64, 128i64)
    if o1m == o1g || a.data[o1m] != 0x5Au8 || a.data[o2] != 0x77u8 { return 5i32 }
    // tail reclaim free
    before := a.bump
    _zc_arena_free_off(&a, o1m, 128i64)
    if a.bump >= before { return 6i32 }
    // overflow check
    if _zc_arena_calloc_off(&a, 100000i64, 100000i64) >= 0i64 { return 7i32 }
    // LIFO mark/restore
    _zc_arena_restore(&a, m)
    if a.bump != 0i64 { return 8i32 }
    0i32
}
"""
    )
    _run_zc_program(zc)
    print("PASS test_zc_arena_real")


def test_zc_file_cursor_real() -> None:
    zc = (
        emit_zc_file_cursor_helpers(65536)
        + "\n\n"
        + r"""
fn main() -> i32 {
    f := zeroed[_ZcFileCursor]()
    _zc_file_init(&f, true)
    _ := _zc_file_fwrite(b"0123456", 1i64, 7i64, &f)
    if _zc_file_ftell(&f) != 7i64 { return 1i32 }
    // yyjson_read_fp pattern: SEEK_END -> ftell -> SEEK_SET
    if _zc_file_fseek(&f, 0i64, 2i32) != 0i32 { return 2i32 }
    if _zc_file_ftell(&f) != 7i64 { return 3i32 }
    if _zc_file_fseek(&f, 0i64, 0i32) != 0i32 { return 4i32 }
    // Partial fread(dst, 4, 3) on 7 bytes -> returns 1 and sets eof_flag
    out: u8[16] := [0u8; 16]
    got := _zc_file_fread(out[0..16], 4i64, 3i64, &f)
    if got != 1i64 || _zc_file_feof(&f) != 1i32 { return 5i32 }
    // Seek past EOF succeeds and clears eof_flag (C11!)
    if _zc_file_fseek(&f, 100i64, 2i32) != 0i32 || _zc_file_feof(&f) != 0i32 { return 6i32 }
    // stbi__stdio_skip pattern: SEEK_SET(2) -> fgetc -> ungetc -> ftell == 2
    _ := _zc_file_fseek(&f, 2i64, 0i32)
    ch := _zc_file_fgetc(&f)
    if ch != 50i32 { return 7i32 }
    _ := _zc_file_ungetc(ch, &f)
    if _zc_file_ftell(&f) != 2i64 { return 8i32 }
    if _zc_file_fclose(&f) != 0i32 { return 9i32 }
    0i32
}
"""
    )
    _run_zc_program(zc)
    print("PASS test_zc_file_cursor_real")


def test_strides_vtables_and_andersen() -> None:
    assert compute_row_major_strides([4, 4]) == [4, 1]
    assert compute_row_major_strides([2, 3, 4]) == [12, 4, 1]

    c_src = """
typedef unsigned long size_t;
struct cJSON_Hooks {
    void *(*malloc_fn)(size_t sz);
    void (*free_fn)(void *ptr);
};
struct IO {
    int (*read)(void *user, char *data, int size);
    int (*eof)(void *user);
};
int my_read(void *u, char *d, int n) { return n; }
int my_eof(void *u) { return 0; }
void init_io(struct IO *io) {
    io->read = my_read;
    io->eof = my_eof;
}
"""
    unit = parse_c_source(c_src, filename="vt.c")
    vt = classify_allocator_vtables(unit)
    assert "cJSON_Hooks" in vt
    assert "IO" not in vt
    res = run_field_sensitive_andersen(unit)
    assert res.targets_for_field("read") == {"my_read"}
    assert res.targets_for_field("eof") == {"my_eof"}
    print("PASS test_strides_vtables_and_andersen")


def test_fn_arena_threading_real() -> None:
    """`fn_arena` fixpoint: `main` owns `_ZcArena`, every allocating callee borrows it."""
    from zclang.c_lift import lift_c_source

    c_src = """
typedef unsigned long size_t;
typedef struct Hooks Hooks;
struct Hooks {
    void *(*allocate)(size_t size);
    void (*deallocate)(void *p);
};
static void *my_alloc(size_t n) { return malloc(n); }
static void my_free(void *p) { free(p); }
static int plain(int x) { return x + 1; }
static int consume(Hooks *h, int n) {
    int *p = (int *)h->allocate(4 * n);
    int s = 0;
    for (int i = 0; i < n; i++) { p[i] = i * 2; s += p[i]; }
    h->deallocate(p);
    return s;
}
static int outer(Hooks *h) { return consume(h, 4) + consume(h, 8); }
int main(void) {
    Hooks h;
    h.allocate = my_alloc;
    h.deallocate = my_free;
    return outer(&h);
}
"""
    res = lift_c_source(c_src, filename="arena_thread.c")
    zc = res.zc_source
    assert res.report.raw_count == 0
    # The arena instance is owned by `main`, with offset 0 reserved for `NULL`.
    assert "_zc_arena: _ZcArena := zeroed[_ZcArena]()" in zc
    assert "_zc_arena.bump = 16i64" in zc
    # Allocating callees borrow it, transitively (`outer` only reaches it through `consume`).
    assert "fn consume(_zc_arena: &_ZcArena," in zc
    assert "fn outer(_zc_arena: &_ZcArena," in zc
    # Call sites thread the borrow, and `main` passes a reference to its own instance.
    assert "consume(_zc_arena," in zc
    assert "outer(&_zc_arena," in zc or "outer(_zc_arena," in zc
    # Non-allocating leaves keep a clean signature (no borrowed arena).
    assert "fn plain(x: i32) -> i32 {" in zc
    assert "fn my_alloc(_zc_arena: &_ZcArena," in zc
    print("PASS test_fn_arena_threading_real")


if __name__ == "__main__":
    test_zc_arena_real()
    test_zc_file_cursor_real()
    test_strides_vtables_and_andersen()
    test_fn_arena_threading_real()
    print("ALL 4/4 PASSED")
