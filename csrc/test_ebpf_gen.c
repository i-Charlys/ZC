/*
 * test_ebpf_gen.c — Strict ISO C11 + ASan/UBSan Verification Suite for
 *                   `csrc/zcvid_ebpf_gen.h` (Direct RFC 9669 eBPF Emitter & Verifier)
 *
 * ZERO malloc/free, ZERO <stdlib.h>, ZERO float/double, ZERO __int128.
 */

#include "zcvid_ebpf_gen.h"

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

static void test_rfc9669_encoding_and_wide_imm64(void) {
    ZcBpfProg p;
    zc_ebpf_prog_init(&p);

    /* Emit: LD_IMM64 R0, 0x1122334455667788; ADD64 R0, 1; EXIT */
    assert(zc_ebpf_emit_ld_imm64(&p, ZC_BPF_REG_0, UINT64_C(0x1122334455667788)));
    assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_ADD, ZC_BPF_REG_0, 1));
    assert(zc_ebpf_emit_exit(&p));
    assert(p.len == 4u);

    /* Verify exact RFC 9669 wire encoding bytes */
    uint8_t wire[64];
    size_t wire_len = 0u;
    assert(zc_ebpf_encode_bytes(&p, wire, sizeof(wire), &wire_len));
    assert(wire_len == 32u);
    /* Slot 0: opcode=0x18, regs=0x00, off=0x0000, imm=0x55667788 LE */
    assert(wire[0] == 0x18u && wire[1] == 0x00u && wire[2] == 0x00u && wire[3] == 0x00u);
    assert(wire[4] == 0x88u && wire[5] == 0x77u && wire[6] == 0x66u && wire[7] == 0x55u);
    /* Slot 1: opcode=0x00, regs=0x00, off=0x0000, imm=0x11223344 LE */
    assert(wire[8] == 0x00u && wire[9] == 0x00u);
    assert(wire[12] == 0x44u && wire[13] == 0x33u && wire[14] == 0x22u && wire[15] == 0x11u);
    /* Slot 2: ADD64_IMM R0, 1 => opcode=0x07 */
    assert(wire[16] == 0x07u && wire[17] == 0x00u && wire[20] == 0x01u);
    /* Slot 3: EXIT => opcode=0x95 */
    assert(wire[24] == 0x95u);

    ZcBpfVerifyReport rep;
    assert(zc_ebpf_verify(&p, &rep) == ZC_EBPF_OK);
    assert(rep.exits_verified == 1u);

    uint64_t r0 = 0u;
    assert(zc_ebpf_exec(&p, NULL, 0u, NULL, 0u, 64u, &r0));
    assert(r0 == UINT64_C(0x1122334455667789));

    printf("[PASS] test_rfc9669_encoding_and_wide_imm64 (wire=%zuB, r0=0x%" PRIx64 ")\n",
           wire_len, r0);
}

static void test_arena_null_check_and_stack_valid(void) {
    ZcBpfProg p;
    zc_ebpf_prog_init(&p);

    ZcBpfArenaDesc ad;
    assert(zc_ebpf_arena_desc_init(&ad, 4u, 16384u, UINT64_C(0x10000000)));
    assert(ad.map_type == ZC_BPF_MAP_TYPE_ARENA);
    assert(ad.byte_len == 65536u);
    assert(zc_ebpf_prog_attach_arena(&p, &ad));

    /*
     * Valid program using stack [-8] + __arena pointer with dominating null check:
     *   0: ST_MEM DW [R10 - 8] = 42
     *   1: CALL ARENA_PTR            ; R0 = PTR_ARENA_NULL
     *   2: JEQ R0, 0, +4 (-> 7)      ; if null, jump to fallback return 0
     *   3: LDX_MEM DW R2, [R10 - 8]  ; R2 = 42 (stack slot initialized!)
     *   4: STX_MEM DW [R0 + 0], R2   ; safe deref of non-null __arena!
     *   5: LDX_MEM DW R0, [R0 + 0]   ; read back 42
     *   6: EXIT
     *   7: MOV64 R0, 0
     *   8: EXIT
     */
    assert(zc_ebpf_emit_st_mem(&p, ZC_BPF_DW, ZC_BPF_REG_10, -8, 42));
    assert(zc_ebpf_emit_call(&p, ZC_BPF_FUNC_ARENA_PTR));
    assert(zc_ebpf_emit_jmp_imm(&p, ZC_BPF_JEQ, ZC_BPF_REG_0, 0, 4));
    assert(zc_ebpf_emit_ldx_mem(&p, ZC_BPF_DW, ZC_BPF_REG_2, ZC_BPF_REG_10, -8));
    assert(zc_ebpf_emit_stx_mem(&p, ZC_BPF_DW, ZC_BPF_REG_0, ZC_BPF_REG_2, 0));
    assert(zc_ebpf_emit_ldx_mem(&p, ZC_BPF_DW, ZC_BPF_REG_0, ZC_BPF_REG_0, 0));
    assert(zc_ebpf_emit_exit(&p));
    assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_MOV, ZC_BPF_REG_0, 0));
    assert(zc_ebpf_emit_exit(&p));

    ZcBpfVerifyReport rep;
    assert(zc_ebpf_verify(&p, &rep) == ZC_EBPF_OK);
    assert(rep.max_stack_bytes == 8u);
    assert(rep.exits_verified == 2u);

    uint8_t arena_buf[64];
    memset(arena_buf, 0, sizeof(arena_buf));
    uint64_t r0 = 0u;
    assert(zc_ebpf_exec(&p, NULL, 0u, arena_buf, sizeof(arena_buf), 128u, &r0));
    assert(r0 == 42u);

    /* Execute with NULL arena: must take safe null fallback returning 0 */
    assert(zc_ebpf_exec(&p, NULL, 0u, NULL, 0u, 128u, &r0));
    assert(r0 == 0u);

    printf("[PASS] test_arena_null_check_and_stack_valid (max_stack=%uB, exits=%u)\n",
           rep.max_stack_bytes, rep.exits_verified);
}

static void test_bounded_loop_valid(void) {
    /*
     * Compute sum 1..10 = 55 using a bounded countdown loop:
     *   0: MOV64 R0, 0
     *   1: MOV64 R2, 10
     *   2: ADD64 R0, R2          ; loop header
     *   3: SUB64 R2, 1           ; strictly decreasing counter
     *   4: JGT   R2, 0, -3 (-> 2)
     *   5: EXIT
     */
    ZcBpfProg p;
    zc_ebpf_prog_init(&p);
    assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_MOV, ZC_BPF_REG_0, 0));
    assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_MOV, ZC_BPF_REG_2, 10));
    assert(zc_ebpf_emit_alu64_reg(&p, ZC_BPF_ADD, ZC_BPF_REG_0, ZC_BPF_REG_2));
    assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_SUB, ZC_BPF_REG_2, 1));
    assert(zc_ebpf_emit_jmp_imm(&p, ZC_BPF_JGT, ZC_BPF_REG_2, 0, -3));
    assert(zc_ebpf_emit_exit(&p));

    ZcBpfVerifyReport rep;
    assert(zc_ebpf_verify(&p, &rep) == ZC_EBPF_OK);
    assert(rep.bounded_loops_verified == 1u);
    assert(rep.exits_verified == 1u);

    uint64_t r0 = 0u;
    assert(zc_ebpf_exec(&p, NULL, 0u, NULL, 0u, 128u, &r0));
    assert(r0 == 55u);

    printf("[PASS] test_bounded_loop_valid (sum_1_to_10=%" PRIu64 ", loops=%u)\n",
           r0, rep.bounded_loops_verified);
}

static void test_verifier_negative_rejections(void) {
    ZcBpfVerifyReport rep;

    /* 1. Stack > 512B OOB rejected */
    {
        ZcBpfProg p;
        zc_ebpf_prog_init(&p);
        assert(zc_ebpf_emit_st_mem(&p, ZC_BPF_DW, ZC_BPF_REG_10, -520, 1));
        assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_MOV, ZC_BPF_REG_0, 0));
        assert(zc_ebpf_emit_exit(&p));
        assert(zc_ebpf_verify(&p, &rep) == ZC_EBPF_ERR_STACK_OOB);
    }

    /* 2. Null deref without dominating null-check rejected */
    {
        ZcBpfProg p;
        zc_ebpf_prog_init(&p);
        assert(zc_ebpf_emit_call(&p, ZC_BPF_FUNC_ARENA_PTR));
        assert(zc_ebpf_emit_ldx_mem(&p, ZC_BPF_DW, ZC_BPF_REG_0, ZC_BPF_REG_0, 0));
        assert(zc_ebpf_emit_exit(&p));
        assert(zc_ebpf_verify(&p, &rep) == ZC_EBPF_ERR_NULL_DEREF);
    }

    /* 3. Reading uninitialized register rejected */
    {
        ZcBpfProg p;
        zc_ebpf_prog_init(&p);
        assert(zc_ebpf_emit_alu64_reg(&p, ZC_BPF_MOV, ZC_BPF_REG_0, ZC_BPF_REG_7));
        assert(zc_ebpf_emit_exit(&p));
        assert(zc_ebpf_verify(&p, &rep) == ZC_EBPF_ERR_UNINIT_REG);
    }

    /* 4. Writing to read-only R10 frame pointer rejected */
    {
        ZcBpfProg p;
        zc_ebpf_prog_init(&p);
        assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_ADD, ZC_BPF_REG_10, -16));
        assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_MOV, ZC_BPF_REG_0, 0));
        assert(zc_ebpf_emit_exit(&p));
        assert(zc_ebpf_verify(&p, &rep) == ZC_EBPF_ERR_RO_FP);
    }

    /* 5. Unbounded infinite loop rejected */
    {
        ZcBpfProg p;
        zc_ebpf_prog_init(&p);
        assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_MOV, ZC_BPF_REG_0, 0));
        assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_MOV, ZC_BPF_REG_2, 10));
        /* Infinite loop: adds 1 instead of subtracting while checking JGT R2, 0 */
        assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_ADD, ZC_BPF_REG_2, 1));
        assert(zc_ebpf_emit_jmp_imm(&p, ZC_BPF_JGT, ZC_BPF_REG_2, 0, -2));
        assert(zc_ebpf_emit_exit(&p));
        assert(zc_ebpf_verify(&p, &rep) == ZC_EBPF_ERR_UNBOUNDED_LOOP);
    }

    /* 6. Missing EXIT on fallthrough path rejected */
    {
        ZcBpfProg p;
        zc_ebpf_prog_init(&p);
        assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_MOV, ZC_BPF_REG_0, 1));
        assert(zc_ebpf_verify(&p, &rep) == ZC_EBPF_ERR_NO_EXIT);
    }

    /* 7. Reading uninitialized stack slot rejected */
    {
        ZcBpfProg p;
        zc_ebpf_prog_init(&p);
        assert(zc_ebpf_emit_ldx_mem(&p, ZC_BPF_DW, ZC_BPF_REG_0, ZC_BPF_REG_10, -8));
        assert(zc_ebpf_emit_exit(&p));
        assert(zc_ebpf_verify(&p, &rep) == ZC_EBPF_ERR_UNINIT_STACK);
    }

    /* 8. Division by immediate zero rejected */
    {
        ZcBpfProg p;
        zc_ebpf_prog_init(&p);
        assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_MOV, ZC_BPF_REG_0, 10));
        assert(zc_ebpf_emit_alu64_imm(&p, ZC_BPF_DIV, ZC_BPF_REG_0, 0));
        assert(zc_ebpf_emit_exit(&p));
        assert(zc_ebpf_verify(&p, &rep) == ZC_EBPF_ERR_DIV_ZERO);
    }

    printf("[PASS] test_verifier_negative_rejections (all 8 unsafe eBPF classes rejected)\n");
}

int main(void) {
    test_rfc9669_encoding_and_wide_imm64();
    test_arena_null_check_and_stack_valid();
    test_bounded_loop_valid();
    test_verifier_negative_rejections();
    printf("[ALL PASS] test_ebpf_gen.c completed.\n");
    return 0;
}
