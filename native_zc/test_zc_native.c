#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

/* =========================================================================
 * Automated Test & Benchmark Harness for zc-native (ZC-Core 1.0 Compiler)
 *   Suite 1: Positive ZC-Core 1.0 Programs + Generated-C11 UBSan/ASan + CLI
 *   Suite 2: Negative Safety Diagnostics + Runtime OOB Trap
 *   Suite 3: Compile-Speed Benchmark (zc-native vs Python bin/zc)
 * ========================================================================= */

static int g_passed = 0;
static int g_failed = 0;

static void check(bool cond, const char *name) {
    if (cond) {
        g_passed++;
        printf("  [PASS] %s\n", name);
    } else {
        g_failed++;
        printf("  [FAIL] %s\n", name);
    }
}

static bool write_text_file2(const char *path, const char *p1, const char *p2) {
    FILE *fp = fopen(path, "wb");
    if (!fp) return false;
    size_t n1 = strlen(p1), n2 = strlen(p2);
    bool ok = (fwrite(p1, 1u, n1, fp) == n1) && (fwrite(p2, 1u, n2, fp) == n2);
    fclose(fp);
    return ok;
}

static bool write_text_file(const char *path, const char *content) {
    return write_text_file2(path, content, "");
}

static bool file_contains(const char *path, const char *needle) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    static char buf[512u * 1024u];
    size_t n = fread(buf, 1u, sizeof(buf) - 1u, fp);
    fclose(fp);
    buf[n] = '\0';
    return strstr(buf, needle) != NULL;
}

static int run_cmd_capture(const char *const argv[], const char *stderr_path) {
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        if (stderr_path) {
            FILE *ef = fopen(stderr_path, "wb");
            if (ef) {
                dup2(fileno(ef), STDERR_FILENO);
                fclose(ef);
            }
        }
        char *args[32];
        size_t i = 0u;
        while (argv[i] != NULL && i < 31u) {
            args[i] = (char *)(uintptr_t)argv[i];
            i++;
        }
        args[i] = NULL;
        execvp(args[0], args);
        _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) return -1;
    }
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
    return -1;
}

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

/* Comprehensive ZC-Core 1.0 showcase program (split < 4095 bytes for ISO C11 -Wpedantic) */
static const char *PROG_SHOWCASE_1 =
    "// ZC-Core 1.0 Full Feature Showcase\n"
    "/* Outer /* nested */ block comment */\n"
    "const MAX_SLOTS := 64\n"
    "const MAGIC: u32 := 0x5A43_4D34\n"
    "const PERMS: u32 := 0o755\n"
    "const MASK_BITS: u8 := 0b1010_0101\n"
    "\n"
    "struct AutoCompact {\n"
    "    tag: u8\n"
    "    ts_ns: u64\n"
    "    flags: u8\n"
    "}\n"
    "\n"
    "extern struct CAbiLayout {\n"
    "    tag: u8\n"
    "    ts_ns: u64\n"
    "    flags: u8\n"
    "}\n"
    "\n"
    "packed struct WireHdr {\n"
    "    version: u2\n"
    "    flags: u6\n"
    "    channel: u4\n"
    "    prio: u4\n"
    "    seq: u32\n"
    "}\n"
    "\n"
    "packed struct DeltaSample {\n"
    "    delta: i7\n"
    "    level: u9\n"
    "}\n"
    "\n"
    "struct RingArq {\n"
    "    slots: u32[64]\n"
    "    head: u6\n"
    "    count: u32\n"
    "}\n"
    "\n"
    "enum PacketKind {\n"
    "    Data\n"
    "    Ack\n"
    "    Control\n"
    "}\n"
    "\n"
    "pub fn push_slot(mut r: RingArq, seq: u32) {\n"
    "    r.slots[r.head] = seq\n"
    "    r.head = r.head +% 1u6\n"
    "    r.count = r.count +| 1u32\n"
    "}\n"
    "\n"
    "fn read_slot(r: RingArq, idx: u6) -> u32 {\n"
    "    r.slots[idx]\n"
    "}\n"
    "\n"
    "fn read_wire_len(wire: const u8[]) -> i64 {\n"
    "    wire.len\n"
    "}\n"
    "\n"
    "fn write_slice_pattern(dst: u8[], n: i64) -> i64 {\n"
    "    cold if n > 16 => return -1\n"
    "    sum := 0\n"
    "    for i in 0..n {\n"
    "        dst[i] = u8(i * 3 + 1)\n"
    "        sum += i64(dst[i])\n"
    "    }\n"
    "    sum\n"
    "}\n"
    "\n"
    "fn bounded_sum_min(n: i64) -> i64 {\n"
    "    acc := 0\n"
    "    for i in 0..min(n, 32) {\n"
    "        acc += i\n"
    "    }\n"
    "    acc\n"
    "}\n"
    "\n"
    "fn bounded_sum_guard(n: i64) -> i64 {\n"
    "    acc := 0\n"
    "    if n <= 32 {\n"
    "        for i in 0..n {\n"
    "            acc += i\n"
    "        }\n"
    "    }\n"
    "    acc\n"
    "}\n"
    "\n"
    "fn dispatch_kind(k: i64) -> PacketKind {\n"
    "    switch k {\n"
    "        0 => PacketKind.Data\n"
    "        1 => PacketKind.Ack\n"
    "        _ => PacketKind.Control\n"
    "    }\n"
    "}\n"
    "\n"
    "fn parse_seq_be(wire: const u8[], off: i64) -> u32 {\n"
    "    b0 := u32(wire[off])\n"
    "    b1 := u32(wire[off + 1])\n"
    "    b2 := u32(wire[off + 2])\n"
    "    b3 := u32(wire[off + 3])\n"
    "    (b0 << 24u32) | (b1 << 16u32) | (b2 << 8u32) | b3\n"
    "}\n";

static const char *PROG_SHOWCASE_2 =
    "\n"
    "fn main() -> i32 {\n"
    "    // 1. Struct layout sizes\n"
    "    cold if sizeof(AutoCompact) != 16u64 => return 1\n"
    "    cold if sizeof(CAbiLayout) != 24u64 => return 2\n"
    "    cold if sizeof(WireHdr) != 6u64 => return 3\n"
    "    cold if sizeof(DeltaSample) != 2u64 => return 4\n"
    "\n"
    "    // 2. Digit separators & local const\n"
    "    const MILLION := 1_000_000\n"
    "    cold if MILLION != 1000000 or MAGIC != 0x5A434D34u32 or PERMS != 493u32 or MASK_BITS != 165u8 => return 5\n"
    "\n"
    "    // 3. Packed struct bit-level round-trip (unsigned + signed + compound assign)\n"
    "    ds := DeltaSample { delta: -42i7, level: 300u9 }\n"
    "    ds.delta += 2i7\n"
    "    cold if ds.delta != -40i7 or ds.level != 300u9 => return 6\n"
    "\n"
    "    wire := [0xC5u8, 0xA3u8, 0x00u8, 0x01u8, 0x02u8, 0x03u8]\n"
    "    hdr := WireHdr {\n"
    "        version: u2(wire[0] >> 6u8),\n"
    "        flags: u6(wire[0]),\n"
    "        channel: u4(wire[1] >> 4u8),\n"
    "        prio: u4(wire[1]),\n"
    "        seq: parse_seq_be(wire, 2),\n"
    "    }\n"
    "    hot if (wire[0] & 0xC0u8) == 0xC0u8 {\n"
    "        cold if hdr.version != 3u2 or hdr.flags != 5u6 or hdr.channel != 10u4 or hdr.prio != 3u4 or hdr.seq != 0x00010203u32 => return 7\n"
    "    } else {\n"
    "        return 8\n"
    "    }\n"
    "\n"
    "    // 4. if-init condition + const slice\n"
    "    if (n := read_wire_len(wire)) > 0 {\n"
    "        cold if n != 6 => return 9\n"
    "    } else {\n"
    "        return 10\n"
    "    }\n"
    "\n"
    "    // 5. RingArq + UFCS + u6 static BCE + wraparound\n"
    "    ring := RingArq { slots: [0u32; 64], head: 0u6, count: 0u32 }\n"
    "    ring.push_slot(hdr.seq)\n"
    "    ring.push_slot(42u32)\n"
    "    cold if ring.read_slot(0u6) != 0x00010203u32 or ring.read_slot(1u6) != 42u32 or ring.head != 2u6 or ring.count != 2u32 => return 11\n"
    "\n"
    "    // Wraparound u6 across 63 -> 0\n"
    "    for k in 0..64 {\n"
    "        ring.push_slot(u32(k))\n"
    "    }\n"
    "    cold if ring.head != 2u6 or ring.count != 66u32 => return 12\n"
    "\n"
    "    // 6. Enum + switch expression + switch statement\n"
    "    pk := dispatch_kind(1)\n"
    "    pk_code := switch pk {\n"
    "        PacketKind.Data => 10\n"
    "        PacketKind.Ack => 20\n"
    "        PacketKind.Control => 30\n"
    "    }\n"
    "    cold if pk_code != 20 => return 13\n"
    "\n"
    "    sw_acc := 0\n"
    "    switch pk_code {\n"
    "        10, 20 => sw_acc = 77\n"
    "        _ => sw_acc = 99\n"
    "    }\n"
    "    cold if sw_acc != 77 => return 14\n"
    "\n"
    "    // 7. Chained comparisons & exact mixed signed/unsigned comparison\n"
    "    x := 17\n"
    "    cold if not (0 <= x < MAX_SLOTS) => return 15\n"
    "    neg_one := -1\n"
    "    cold if not (neg_one < 1u32) => return 16\n"
    "    cold if (1u32 < neg_one) => return 17\n"
    "\n"
    "    // 8. Wrapping (+%, -%, *%) & Saturating (+|, -|)\n"
    "    a := 0xFFFF_FFF0u32\n"
    "    b := 0x0000_0010u32\n"
    "    cold if not (i32(a -% b) < 0) => return 18\n"
    "    cold if (250u8 +| 20u8) != 255u8 or (5u8 -| 20u8) != 0u8 => return 19\n"
    "    cold if (100i8 +| 50i8) != 127i8 or (-100i8 -| 50i8) != -128i8 => return 20\n"
    "    cold if (16u8 *% 16u8) != 0u8 => return 21\n"
    "\n"
    "    // 9. Ternary, select, min/max/clamp/abs, bool->int casts\n"
    "    b1 := u1(x > 10)\n"
    "    b8 := u8(x == 17)\n"
    "    picked := (x > 10) ? 100 : 200\n"
    "    picked2 := select(x < 10, 100, 200)\n"
    "    clamped := clamp(abs(-50), 0, 32)\n"
    "    cold if b1 != 1u1 or b8 != 1u8 or picked != 100 or picked2 != 200 or clamped != 32 => return 22\n"
    "    cold if min(7, 3) != 3 or max(7, 3) != 7 => return 23\n"
    "\n"
    "    // 10. Mutable slice + early-exit/min/if-guarded AARA loops\n"
    "    buf := [0u8; 8]\n"
    "    s_tot := write_slice_pattern(buf, 5)\n"
    "    cold if s_tot != 35 or buf[4] != 13u8 => return 24\n"
    "    cold if bounded_sum_min(100) != 496 or bounded_sum_guard(10) != 45 => return 25\n"
    "\n"
    "    // 11. Labeled nested for loops with stop/next + while loop\n"
    "    found := 0\n"
    "    outer: for i in 0..8 {\n"
    "        for j in 0..8 {\n"
    "            if j == 2 => next\n"
    "            if i == 3 and j == 5 {\n"
    "                found = i * 10 + j\n"
    "                stop outer\n"
    "            }\n"
    "        }\n"
    "    }\n"
    "    cold if found != 35 => return 26\n"
    "\n"
    "    wsum := 0\n"
    "    wi := 0\n"
    "    while wi < 10 {\n"
    "        wi += 1\n"
    "        if wi == 5 => next\n"
    "        wsum += wi\n"
    "        if wi == 8 => stop\n"
    "    }\n"
    "    // 1+2+3+4+6+7+8 = 31\n"
    "    cold if wsum != 31 => return 27\n"
    "\n"
    "    0i32\n"
    "}\n";

/* Edge-case program: single-eval chained cmp, short-circuit, floats, bit-assigns, sub-slice */
static const char *PROG_EDGE_CASES =
    "packed struct PackedFloat {\n"
    "    tag: u8\n"
    "    val: f32\n"
    "}\n"
    "struct Counter { hits: i64 }\n"
    "fn bump(mut c: Counter) -> i64 {\n"
    "    c.hits += 1\n"
    "    5\n"
    "}\n"
    "fn bump_idx(mut c: Counter) -> i64 {\n"
    "    c.hits += 1\n"
    "    2\n"
    "}\n"
    "fn main() -> i32 {\n"
    "    // Chained comparison must evaluate middle operand EXACTLY ONCE\n"
    "    c := Counter { hits: 0 }\n"
    "    ok := 0 <= c.bump() < 10\n"
    "    cold if not ok or c.hits != 1 => return 1\n"
    "\n"
    "    // Compound assign on indexed LHS must evaluate index EXACTLY ONCE\n"
    "    arr := [10u32, 20u32, 30u32, 40u32]\n"
    "    arr[c.bump_idx()] += 5u32\n"
    "    cold if arr[2] != 35u32 or c.hits != 2 => return 8\n"
    "\n"
    "    // Packed struct with f32 field (sizeof == 5)\n"
    "    pf := PackedFloat { tag: 7u8, val: 2.25f32 }\n"
    "    cold if sizeof(PackedFloat) != 5u64 or pf.tag != 7u8 or pf.val != 2.25f32 => return 9\n"
    "\n"
    "    // Short-circuit `and` / `or` must NOT evaluate RHS\n"
    "    oob := 99\n"
    "    if false and (arr[oob] == 10u32) => return 2\n"
    "    if true or (arr[oob] == 10u32) {\n"
    "        // ok\n"
    "    } else {\n"
    "        return 3\n"
    "    }\n"
    "\n"
    "    // Sub-slice\n"
    "    sub := arr[1..3]\n"
    "    cold if sub.len != 2 or sub[0] != 20u32 or sub[1] != 35u32 => return 4\n"
    "\n"
    "    // Compound bitwise/arithmetic assignments\n"
    "    v: u32 := 0x0Fu32\n"
    "    v <<= 4u32\n"
    "    v |= 0x05u32\n"
    "    v &= 0xFFu32\n"
    "    v ^= 0x0Fu32\n"
    "    v >>= 1u32\n"
    "    // (0xF0 | 0x05) = 0xF5; 0xF5 ^ 0x0F = 0xFA; 0xFA >> 1 = 0x7D (125)\n"
    "    cold if v != 125u32 => return 5\n"
    "\n"
    "    // Float arithmetic & builtins\n"
    "    fx: f32 := 3.5f32\n"
    "    fy: f32 := -9.5f32\n"
    "    cold if abs(fy) != 9.5f32 or min(fx, 1.0f32) != 1.0f32 or clamp(fx, 0.0f32, 2.0f32) != 2.0f32 => return 6\n"
    "\n"
    "    // u1 boundary wrap\n"
    "    bit: u1 := 1u1\n"
    "    cold if (bit +% 1u1) != 0u1 => return 7\n"
    "\n"
    "    37i32\n"
    "}\n";

/* Regression suite: nested switch, nested struct/packed literals, u6 BCE soundness,
 * if-else-if tail exprs, switch-pattern ternary, deep binary expr, INT64_MIN const,
 * top-level const arrays, UB-free shifts/div */
static const char *PROG_REGRESSIONS =
    "const MIN64: i64 := -9223372036854775808\n"
    "const U64MAX: u64 := 0xFFFF_FFFF_FFFF_FFFFu64\n"
    "const TOP_ARR := [10u32, 20u32, 30u32]\n"
    "const TOP_REP := [7u32; 4]\n"
    "struct Inner { x: i32, y: i32 }\n"
    "struct Outer { a: Inner, b: i32 }\n"
    "packed struct InnerP { a: u3, b: u5 }\n"
    "packed struct OuterP { hdr: InnerP, val: u16 }\n"
    "fn nested_sw(a: i64, b: i64) -> i64 {\n"
    "    switch a {\n"
    "        0 => switch b {\n"
    "            0 => 10\n"
    "            1 => 20\n"
    "            _ => 30\n"
    "        }\n"
    "        1 => 40\n"
    "        _ => 50\n"
    "    }\n"
    "}\n"
    "fn pick_if_tail(x: i64) -> i64 {\n"
    "    if x == 1 { 10 } else if x == 2 { 20 } else { 30 }\n"
    "}\n"
    "fn sw_all_ret(x: i64) -> i32 {\n"
    "    switch x {\n"
    "        0 => return 11i32\n"
    "        _ => return 22i32\n"
    "    }\n"
    "}\n"
    "fn shl_u8(x: u8, n: u32) -> u8 { x << n }\n"
    "fn sdiv64(a: i64, b: i64) -> i64 { a / b }\n"
    "fn main() -> i32 {\n"
    "    // Nested switch\n"
    "    cold if nested_sw(0, 1) != 20 or nested_sw(1, 0) != 40 or nested_sw(9, 0) != 50 => return 1\n"
    "    // Nested struct literal\n"
    "    o := Outer { a: Inner { x: 10i32, y: 20i32 }, b: 30i32 }\n"
    "    cold if o.a.x != 10i32 or o.a.y != 20i32 or o.b != 30i32 => return 2\n"
    "    // Nested packed struct\n"
    "    op := OuterP { hdr: InnerP { a: 5u3, b: 19u5 }, val: 0x1234u16 }\n"
    "    cold if sizeof(OuterP) != 3u64 or op.hdr.a != 5u3 or op.hdr.b != 19u5 or op.val != 0x1234u16 => return 3\n"
    "    // Narrow u6 arithmetic / compound assign / bitnot must preserve [0..63] for static BCE\n"
    "    arr := [0u32; 64]\n"
    "    arr[6] = 42u32\n"
    "    arr[63] = 77u32\n"
    "    idx: u6 := 60u6\n"
    "    idx += 10u6\n"
    "    a6: u6 := 60u6\n"
    "    b6: u6 := 10u6\n"
    "    c6: u6 := a6 + b6\n"
    "    inv6: u6 := ~0u6\n"
    "    cold if idx != 6u6 or arr[idx] != 42u32 or c6 != 6u6 or arr[c6] != 42u32 or inv6 != 63u6 or arr[inv6] != 77u32 => return 4\n"
    "    // if-else-if expression & tail expression + diverging switch tail\n"
    "    cold if pick_if_tail(1) != 10 or pick_if_tail(2) != 20 or pick_if_tail(5) != 30 => return 5\n"
    "    cold if sw_all_ret(0) != 11i32 or sw_all_ret(3) != 22i32 => return 6\n"
    "    // switch pattern with ternary\n"
    "    swp := switch 2 { (true ? 2 : 3) => 88\n _ => 0 }\n"
    "    cold if swp != 88 => return 7\n"
    "    // Deep binary expression (must not truncate)\n"
    "    x := 1\n"
    "    s := (((x+x)+(x+x))+((x+x)+(x+x)))+(((x+x)+(x+x))+((x+x)+(x+x)))\n"
    "    cold if s != 16 => return 8\n"
    "    // INT64_MIN, U64MAX, top-level const arrays, UB-free shift & INT64_MIN / -1\n"
    "    cold if MIN64 >= 0 or U64MAX != 18446744073709551615u64 => return 9\n"
    "    cold if TOP_ARR[1] != 20u32 or TOP_REP[3] != 7u32 => return 10\n"
    "    cold if shl_u8(1u8, 31u32) != 0u8 or sdiv64(MIN64, -1) != MIN64 => return 11\n"
    "    // Packed array element compound assign\n"
    "    parr := [InnerP { a: 1u3, b: 2u5 }, InnerP { a: 3u3, b: 4u5 }]\n"
    "    parr[1].a += 2u3\n"
    "    cold if parr[1].a != 5u3 or parr[1].b != 4u5 => return 12\n"
    "    0i32\n"
    "}\n";

/* Benchmark program valid in BOTH zc-native AND Python bin/zc! */
static const char *PROG_BENCH =
    "const N := 64\n"
    "struct BenchRing {\n"
    "    slots: u32[64]\n"
    "    head: u6\n"
    "    acc: u32\n"
    "}\n"
    "packed struct BenchHdr {\n"
    "    ver: u2\n"
    "    flags: u6\n"
    "    channel: u4\n"
    "    prio: u4\n"
    "    seq: u32\n"
    "}\n"
    "fn push_item(mut r: BenchRing, v: u32) {\n"
    "    r.slots[r.head] = v\n"
    "    r.head = r.head +% 1u6\n"
    "    r.acc = r.acc +% v\n"
    "}\n"
    "fn sum_ring(r: BenchRing) -> u32 {\n"
    "    total := 0u32\n"
    "    for i in 0..N {\n"
    "        total = total +% r.slots[u6(i)]\n"
    "    }\n"
    "    total\n"
    "}\n"
    "fn main() -> i32 {\n"
    "    cold if sizeof(BenchHdr) != 6u64 => return 1\n"
    "    r := BenchRing { slots: [0u32; 64], head: 0u6, acc: 0u32 }\n"
    "    for i in 0..N {\n"
    "        h := BenchHdr { ver: 3u2, flags: u6(i), channel: 2u4, prio: 1u4, seq: u32(i * 7 + 1) }\n"
    "        r.push_item(h.seq)\n"
    "    }\n"
    "    s := r.sum_ring()\n"
    "    cold if s != r.acc => return 2\n"
    "    0i32\n"
    "}\n";

int main(void) {
    unsigned long pid = (unsigned long)getpid();
    char compiler_bin[256];
    bool own_compiler_bin = false;

    const char *env_bin = getenv("ZC_NATIVE_BIN");
    if (env_bin && env_bin[0] != '\0') {
        snprintf(compiler_bin, sizeof(compiler_bin), "%s", env_bin);
    } else {
        snprintf(compiler_bin, sizeof(compiler_bin), "/tmp/zc_native_bin_%lu", pid);
        own_compiler_bin = true;
        printf("=== Building native_zc/zc_native.c (-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic) ===\n");
        const char *cc_argv[] = {
            "gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
            "native_zc/zc_native.c", "-o", compiler_bin, NULL
        };
        int rc = run_cmd_capture(cc_argv, NULL);
        check(rc == 0, "Build zc_native.c cleanly under strict ISO C11 -O3 -Werror -Wpedantic");
        if (rc != 0) return 1;
    }

    char zc_file[256], c_file[256], exe_file[256], san_exe[256], err_file[256];
    snprintf(zc_file,  sizeof(zc_file),  "/tmp/zc_test_prog_%lu.zc",  pid);
    snprintf(c_file,   sizeof(c_file),   "/tmp/zc_test_prog_%lu.c",   pid);
    snprintf(exe_file, sizeof(exe_file), "/tmp/zc_test_prog_%lu.out", pid);
    snprintf(san_exe,  sizeof(san_exe),  "/tmp/zc_test_san_%lu.out",  pid);
    snprintf(err_file, sizeof(err_file), "/tmp/zc_test_err_%lu.txt",  pid);

    /* =====================================================================
     * SUITE 1: Positive ZC-Core 1.0 Programs + Generated C11 UBSan/ASan
     * ===================================================================== */
    printf("\n=== Suite 1: Positive ZC-Core 1.0 Programs & CLI Modes ===\n");
    write_text_file2(zc_file, PROG_SHOWCASE_1, PROG_SHOWCASE_2);

    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        check(run_cmd_capture(a, err_file) == 0, "Showcase: --check-only passes (typecheck + AARA)");
    }
    {
        const char *a[] = { compiler_bin, "--emit-c", c_file, zc_file, NULL };
        check(run_cmd_capture(a, err_file) == 0, "Showcase: --emit-c emits standalone C11");
        check(file_contains(c_file, "/*BCE*/"), "Showcase: u6 -> u32[64] static BCE verified in emitted C11");
    }
    {
        const char *a[] = { compiler_bin, zc_file, "-o", exe_file, NULL };
        check(run_cmd_capture(a, err_file) == 0, "Showcase: zc-native <in.zc> -o <bin> compiles cleanly (-Werror -Wpedantic)");
        const char *r[] = { exe_file, NULL };
        check(run_cmd_capture(r, NULL) == 0, "Showcase: native binary executes with exit code 0");
    }
    {
        /* Also compile emitted C11 under UBSan+ASan and run it! */
        const char *a[] = {
            "gcc", "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
            "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
            c_file, "-o", san_exe, "-lm", NULL
        };
        int crc = run_cmd_capture(a, err_file);
        check(crc == 0, "Showcase: emitted C11 compiles cleanly under UBSan+ASan -Wpedantic");
        if (crc == 0) {
            const char *r[] = { san_exe, NULL };
            check(run_cmd_capture(r, NULL) == 0, "Showcase: emitted C11 passes runtime UBSan+ASan with exit 0");
        }
    }

    /* Test 1.2: Edge cases + `zc-native run` exit code forwarding */
    write_text_file(zc_file, PROG_EDGE_CASES);
    {
        const char *a[] = { compiler_bin, "run", zc_file, NULL };
        check(run_cmd_capture(a, err_file) == 37,
              "Edge cases: single-eval chain-cmp, short-circuit, sub-slice, floats, u1 wrap, `run` forwards exit 37");
    }
    {
        const char *a[] = { compiler_bin, "--emit-c", c_file, zc_file, NULL };
        int erc = run_cmd_capture(a, err_file);
        const char *cc[] = {
            "gcc", "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
            "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
            c_file, "-o", san_exe, "-lm", NULL
        };
        int crc = (erc == 0) ? run_cmd_capture(cc, err_file) : 1;
        const char *r[] = { san_exe, NULL };
        check(crc == 0 && run_cmd_capture(r, NULL) == 37,
              "Edge cases: emitted C11 passes UBSan+ASan with exit 37");
    }

    /* Test 1.3: Deep regression program (nested switch/struct/packed, u6 BCE soundness, UB-free ops) */
    write_text_file(zc_file, PROG_REGRESSIONS);
    {
        const char *a[] = { compiler_bin, "--emit-c", c_file, zc_file, NULL };
        int erc = run_cmd_capture(a, err_file);
        const char *cc[] = {
            "gcc", "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
            "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
            c_file, "-o", san_exe, "-lm", NULL
        };
        int crc = (erc == 0) ? run_cmd_capture(cc, err_file) : 1;
        const char *r[] = { san_exe, NULL };
        check(crc == 0 && run_cmd_capture(r, NULL) == 0,
              "Regressions: nested switch/struct/packed, u6 BCE safety, deep expr, const arrays pass UBSan+ASan");
    }

    /* =====================================================================
     * SUITE 2: Negative Safety Diagnostics & Runtime OOB Trap
     * ===================================================================== */
    printf("\n=== Suite 2: Negative Safety Diagnostics & Runtime OOB Trap ===\n");

    /* 2.1: Reject `if x = 0` */
    write_text_file(zc_file,
        "fn main() -> i32 {\n"
        "    x := 1\n"
        "    if x = 0 { return 1 }\n"
        "    0i32\n"
        "}\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "assignment `=`"),
              "Rejects `if x = 0` assignment inside condition");
    }

    /* 2.2a: Reject unparenthesized `a & b == c` */
    write_text_file(zc_file,
        "fn main() -> i32 {\n"
        "    a := 3u32\n"
        "    b := 1u32\n"
        "    c := 1u32\n"
        "    if a & b == c { return 1 }\n"
        "    0i32\n"
        "}\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "parentheses are required"),
              "Rejects unparenthesized `a & b == c` bitwise/comparison mix");
    }

    /* 2.2b: Reject unparenthesized `a << 1 < b` */
    write_text_file(zc_file,
        "fn main() -> i32 {\n"
        "    a := 3u32\n"
        "    b := 10u32\n"
        "    if a << 1u32 < b { return 1 }\n"
        "    0i32\n"
        "}\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "parentheses are required"),
              "Rejects unparenthesized `a << 1 < b` shift/comparison mix");
    }

    /* 2.3: Reject C leading-zero octal `010` */
    write_text_file(zc_file,
        "fn main() -> i32 {\n"
        "    x := 010\n"
        "    i32(x)\n"
        "}\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "leading-zero octal"),
              "Rejects C-style leading-zero octal `010`");
    }

    /* 2.4: Reject unbounded `for i in 0..n` (AARA loop-bound rejection!) */
    write_text_file(zc_file,
        "fn bad_sum(n: i64) -> i64 {\n"
        "    acc := 0\n"
        "    for i in 0..n {\n"
        "        acc += i\n"
        "    }\n"
        "    acc\n"
        "}\n"
        "fn main() -> i32 { i32(bad_sum(10)) }\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "AARA loop-bound"),
              "Rejects unbounded `for i in 0..n` with AARA diagnostic + fix hint");
    }

    /* 2.5: Reject compile-time constant OOB `arr[64]` */
    write_text_file(zc_file,
        "fn main() -> i32 {\n"
        "    arr := [0u32; 64]\n"
        "    i32(arr[64])\n"
        "}\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "out of bounds"),
              "Rejects compile-time constant OOB `arr[64]` on `u32[64]`");
    }

    /* 2.6: Reject writing to `const u8[]` slice */
    write_text_file(zc_file,
        "fn bad_write(s: const u8[]) {\n"
        "    s[0] = 1u8\n"
        "}\n"
        "fn main() -> i32 { 0i32 }\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "immutable"),
              "Rejects mutation of `const u8[]` slice element");
    }

    /* 2.7a: Runtime OOB trap on dynamic fixed-array index */
    write_text_file(zc_file,
        "fn get_at(idx: i64) -> u32 {\n"
        "    arr := [10u32, 20u32, 30u32, 40u32]\n"
        "    arr[idx]\n"
        "}\n"
        "fn main() -> i32 {\n"
        "    i32(get_at(4))\n"
        "}\n");
    {
        const char *a[] = { compiler_bin, "run", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc >= 128, "Runtime OOB fixed-array index traps with signal (rc >= 128)");
    }

    /* 2.7b: Runtime OOB trap on slice index */
    write_text_file(zc_file,
        "fn read_s(s: const u8[], idx: i64) -> u8 { s[idx] }\n"
        "fn main() -> i32 {\n"
        "    buf := [1u8, 2u8, 3u8]\n"
        "    i32(read_s(buf, -1))\n"
        "}\n");
    {
        const char *a[] = { compiler_bin, "run", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc >= 128, "Runtime negative slice index traps with signal (rc >= 128)");
    }

    /* 2.8: Malformed / truncated / empty inputs do not crash or hang */
    write_text_file(zc_file, "");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        check(run_cmd_capture(a, err_file) == 0, "Empty file: --check-only exits cleanly");
    }
    write_text_file(zc_file, "fn broken(a: i32 /* unterminated comment");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && rc < 128, "Malformed truncated input exits non-zero cleanly (no crash)");
    }

    /* 2.9: Out-of-range narrow integer literal `200u6` */
    write_text_file(zc_file, "fn main() -> i32 { x: u6 := 200u6\n i32(x) }\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "out of range"),
              "Rejects out-of-range narrow literal `200u6`");
    }

    /* 2.10: Reject passing bit-packed struct field to `mut` param */
    write_text_file(zc_file,
        "packed struct P { a: u8, b: u8 }\n"
        "fn inc(mut x: u8) { x += 1u8 }\n"
        "fn main() -> i32 { p := P { a: 1u8, b: 2u8 }\n inc(p.a)\n 0i32 }\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "bit-packed"),
              "Rejects passing bit-packed field to `mut` parameter");
    }

    /* 2.11: Reject AARA bypass via `mut` clobber and `while`-loop mutation */
    write_text_file(zc_file,
        "fn clobber(mut x: i64, big: i64) { x = big }\n"
        "fn bad(n_in: i64, big: i64) -> i64 {\n"
        "    n := n_in\n"
        "    cold if n > 10 => return 0\n"
        "    clobber(n, big)\n"
        "    acc := 0\n"
        "    for i in 0..n { acc += i }\n"
        "    acc\n"
        "}\n"
        "fn main() -> i32 { i32(bad(5, 1000)) }\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "AARA loop-bound"),
              "Rejects AARA bypass via `mut` parameter clobber");
    }
    write_text_file(zc_file,
        "fn bad_w(n_in: i64, big: i64) -> i64 {\n"
        "    n := n_in\n"
        "    cold if n > 10 => return 0\n"
        "    acc := 0\n"
        "    k := 0\n"
        "    while k < 2 { for i in 0..n { acc += i }\n n = big\n k += 1 }\n"
        "    acc\n"
        "}\n"
        "fn main() -> i32 { i32(bad_w(5, 1000)) }\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "AARA loop-bound"),
              "Rejects AARA bypass via `while`-loop variable mutation");
    }

    /* 2.12: Reject recursive struct, missing return, non-exhaustive switch, duplicate fn */
    write_text_file(zc_file, "struct Node { child: Node }\nfn main() -> i32 { 0i32 }\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "recursive struct"),
              "Rejects recursive struct definition");
    }
    write_text_file(zc_file, "fn forgot() -> i32 { x := 1i32 }\nfn main() -> i32 { forgot() }\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "without returning"),
              "Rejects non-void function missing return");
    }
    write_text_file(zc_file,
        "enum E { A, B, C }\n"
        "fn f(e: E) -> i64 { switch e { E.A => 1 } }\n"
        "fn main() -> i32 { i32(f(E.C)) }\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && file_contains(err_file, "non-exhaustive"),
              "Rejects non-exhaustive `switch` on enum");
    }
    write_text_file(zc_file, "const OVER := 9223372036854775807 + 1\nfn main() -> i32 { 0i32 }\n");
    {
        const char *a[] = { compiler_bin, "--check-only", zc_file, NULL };
        int rc = run_cmd_capture(a, err_file);
        check(rc != 0 && rc < 128,
              "Overflowing const expression fails cleanly without compiler UB");
    }

    /* =====================================================================
     * SUITE 3: Compile-Speed Benchmark (zc-native vs Python bin/zc)
     * ===================================================================== */
    printf("\n=== Suite 3: Compile-Speed Benchmark (zc-native vs Python bin/zc) ===\n");
    write_text_file(zc_file, PROG_BENCH);

    /* Verify parity: both compilers execute PROG_BENCH with exit 0 */
    {
        const char *a[] = { compiler_bin, "run", zc_file, NULL };
        check(run_cmd_capture(a, err_file) == 0, "Benchmark program executes with exit 0 on zc-native");
    }

    bool have_py_zc = (access("bin/zc", R_OK) == 0);
    if (have_py_zc) {
        const char *py_emit[] = { "python3", "bin/zc", "--emit-c", c_file, zc_file, NULL };
        int py_rc = run_cmd_capture(py_emit, err_file);
        check(py_rc == 0, "Benchmark program also compiles cleanly on Python bin/zc --emit-c");

        if (py_rc == 0) {
            const int N_NAT = 25;
            const int N_PY  = 5;
            const char *nat_emit[] = { compiler_bin, "--emit-c", c_file, zc_file, NULL };
            const char *nat_full[] = { compiler_bin, zc_file, "-o", exe_file, NULL };
            const char *py_full[]  = { "python3", "bin/zc", zc_file, "-o", exe_file, NULL };

            /* Warmup */
            (void)run_cmd_capture(nat_emit, err_file);
            (void)run_cmd_capture(py_emit, err_file);

            double t0 = now_ms();
            for (int i = 0; i < N_NAT; ++i) {
                (void)run_cmd_capture(nat_emit, err_file);
            }
            double nat_emit_ms = (now_ms() - t0) / (double)N_NAT;

            t0 = now_ms();
            for (int i = 0; i < N_PY; ++i) {
                (void)run_cmd_capture(py_emit, err_file);
            }
            double py_emit_ms = (now_ms() - t0) / (double)N_PY;

            t0 = now_ms();
            for (int i = 0; i < 5; ++i) {
                (void)run_cmd_capture(nat_full, err_file);
            }
            double nat_full_ms = (now_ms() - t0) / 5.0;

            t0 = now_ms();
            for (int i = 0; i < 3; ++i) {
                (void)run_cmd_capture(py_full, err_file);
            }
            double py_full_ms = (now_ms() - t0) / 3.0;

            printf("  --emit-c : zc-native = %6.2f ms/run | python bin/zc = %7.2f ms/run | speedup = %.1fx\n",
                   nat_emit_ms, py_emit_ms, py_emit_ms / (nat_emit_ms > 0.001 ? nat_emit_ms : 0.001));
            printf("  full -O3 : zc-native = %6.2f ms/run | python bin/zc = %7.2f ms/run | speedup = %.1fx\n",
                   nat_full_ms, py_full_ms, py_full_ms / (nat_full_ms > 0.001 ? nat_full_ms : 0.001));
            check(nat_emit_ms < py_emit_ms, "zc-native --emit-c is faster than Python bin/zc --emit-c");
        }
    } else {
        printf("  [INFO] bin/zc not found in CWD; skipping Python comparison\n");
    }

    /* Cleanup temp files */
    remove(zc_file);
    remove(c_file);
    remove(exe_file);
    remove(san_exe);
    remove(err_file);
    if (own_compiler_bin) remove(compiler_bin);

    printf("\n=== Summary: %d passed, %d failed ===\n", g_passed, g_failed);
    return (g_failed == 0) ? 0 : 1;
}
