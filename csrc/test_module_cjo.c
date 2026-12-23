/* test_module_cjo.c — Unit tests & CLI cross-validator for zc_module_cjo.h */
#include "zc_module_cjo.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t test_align8(uint32_t v) {
    return (v + 7u) & ~7u;
}

static size_t build_sample_zcm(uint8_t *out, size_t cap) {
    const char *s0 = "vec_dot";
    const char *s1 = "Vec4";
    const char *s2 = "scratch_buf";
    uint32_t l0 = (uint32_t)strlen(s0);
    uint32_t l1 = (uint32_t)strlen(s1);
    uint32_t l2 = (uint32_t)strlen(s2);
    uint32_t o0 = 0u;
    uint32_t o1 = o0 + l0 + 1u;
    uint32_t o2 = o1 + l1 + 1u;

    uint32_t sym_off = ZC_ZCM_HEADER_SIZE;
    uint32_t sym_cnt = 3u;
    uint32_t lay_off = test_align8(sym_off + sym_cnt * ZC_ZCM_SYMBOL_SIZE);
    uint32_t lay_cnt = 1u;
    uint32_t esc_off = test_align8(lay_off + lay_cnt * ZC_ZCM_LAYOUT_SIZE);
    uint32_t esc_cnt = 2u;
    uint32_t str_off = test_align8(esc_off + esc_cnt * ZC_ZCM_ESCAPE_SIZE);
    uint32_t str_sz  = o2 + l2 + 1u;
    uint32_t pay_off = test_align8(str_off + str_sz);
    uint32_t pay_sz  = 4u;
    uint32_t total   = pay_off + pay_sz;

    assert(total <= cap);
    memset(out, 0, total);

    /* Symbols */
    uint8_t *sp = out + sym_off;
    zc_zcm_write_u32_le(sp + 0u,  o0);
    zc_zcm_write_u32_le(sp + 4u,  l0);
    zc_zcm_write_u32_le(sp + 8u,  ZC_ZCM_SYM_FN);
    zc_zcm_write_u32_le(sp + 12u, ZC_ZCM_SYM_FLAG_EXPORTED | ZC_ZCM_SYM_FLAG_FINAL | ZC_ZCM_SYM_FLAG_PURE);
    zc_zcm_write_u32_le(sp + 16u, UINT32_C(0x12345678));
    zc_zcm_write_u32_le(sp + 20u, 42u);

    sp += ZC_ZCM_SYMBOL_SIZE;
    zc_zcm_write_u32_le(sp + 0u,  o1);
    zc_zcm_write_u32_le(sp + 4u,  l1);
    zc_zcm_write_u32_le(sp + 8u,  ZC_ZCM_SYM_STRUCT);
    zc_zcm_write_u32_le(sp + 12u, ZC_ZCM_SYM_FLAG_EXPORTED);
    zc_zcm_write_u32_le(sp + 16u, UINT32_C(0x9ABCDEF0));
    zc_zcm_write_u32_le(sp + 20u, 0u);

    sp += ZC_ZCM_SYMBOL_SIZE;
    zc_zcm_write_u32_le(sp + 0u,  o2);
    zc_zcm_write_u32_le(sp + 4u,  l2);
    zc_zcm_write_u32_le(sp + 8u,  ZC_ZCM_SYM_FN);
    zc_zcm_write_u32_le(sp + 12u, ZC_ZCM_SYM_FLAG_SINGLE_IMPL);
    zc_zcm_write_u32_le(sp + 16u, UINT32_C(0x0FEDCBA9));
    zc_zcm_write_u32_le(sp + 20u, 7u);

    /* Layout */
    uint8_t *lp = out + lay_off;
    zc_zcm_write_u32_le(lp + 0u,  o1);
    zc_zcm_write_u32_le(lp + 4u,  l1);
    zc_zcm_write_u32_le(lp + 8u,  16u);
    zc_zcm_write_u32_le(lp + 12u, 16u);
    zc_zcm_write_u32_le(lp + 16u, 4u);
    zc_zcm_write_u32_le(lp + 20u, ZC_ZCM_LAYOUT_REPR_C | ZC_ZCM_LAYOUT_TRIVIAL_COPY | ZC_ZCM_LAYOUT_NO_RAW_PTR);

    /* Escapes */
    uint8_t *ep = out + esc_off;
    zc_zcm_write_u32_le(ep + 0u,  0u);
    zc_zcm_write_u32_le(ep + 4u,  ZC_ZCM_ESC_NO_ESCAPE);
    zc_zcm_write_u32_le(ep + 8u,  64u);
    zc_zcm_write_u32_le(ep + 12u, ZC_ZCM_ESC_FLAG_SROA_OK | ZC_ZCM_ESC_FLAG_ZERO_LEAK);

    ep += ZC_ZCM_ESCAPE_SIZE;
    zc_zcm_write_u32_le(ep + 0u,  2u);
    zc_zcm_write_u32_le(ep + 4u,  ZC_ZCM_ESC_ARG_ESCAPE);
    zc_zcm_write_u32_le(ep + 8u,  256u);
    zc_zcm_write_u32_le(ep + 12u, ZC_ZCM_ESC_FLAG_ZERO_LEAK);

    /* String table (NUL-terminated entries) */
    memcpy(out + str_off + o0, s0, l0 + 1u);
    memcpy(out + str_off + o1, s1, l1 + 1u);
    memcpy(out + str_off + o2, s2, l2 + 1u);

    /* Payload */
    const uint8_t payload[4] = {0xDEu, 0xADu, 0xBEu, 0xEFu};
    memcpy(out + pay_off, payload, 4u);

    /* Header */
    zc_zcm_write_u32_le(out + 0u, ZC_ZCM_MAGIC);
    zc_zcm_write_u16_le(out + 4u, ZC_ZCM_VERSION);
    zc_zcm_write_u16_le(out + 6u, ZC_ZCM_FLAG_CLOSED_WORLD | ZC_ZCM_FLAG_HAS_CAPSULE);
    zc_zcm_write_u32_le(out + 8u, total);
    zc_zcm_write_u32_le(out + 12u, 8u);
    for (size_t i = 0; i < 32u; ++i) {
        out[16u + i] = (uint8_t)(i + 1u);
        out[48u + i] = (uint8_t)(0xA0u + i);
    }
    zc_zcm_write_u32_le(out + 80u, sym_off);
    zc_zcm_write_u32_le(out + 84u, sym_cnt);
    zc_zcm_write_u32_le(out + 88u, lay_off);
    zc_zcm_write_u32_le(out + 92u, lay_cnt);
    zc_zcm_write_u32_le(out + 96u, esc_off);
    zc_zcm_write_u32_le(out + 100u, esc_cnt);
    zc_zcm_write_u32_le(out + 104u, str_off);
    zc_zcm_write_u32_le(out + 108u, str_sz);
    zc_zcm_write_u32_le(out + 112u, pay_off);
    zc_zcm_write_u32_le(out + 116u, pay_sz);
    zc_zcm_write_u32_le(out + 120u, 0u);
    uint32_t crc = zc_zcm_compute_crc32(out, total);
    zc_zcm_write_u32_le(out + 124u, crc);

    return total;
}

static int validate_file_cli(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot open %s\n", path);
        return 2;
    }
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return 2;
    }
    long sz = ftell(fp);
    if (sz < 0) {
        fclose(fp);
        return 2;
    }
    if (fseek(fp, 0, SEEK_SET) != 0) {
        fclose(fp);
        return 2;
    }
    size_t len = (size_t)sz;
    uint8_t *buf = (uint8_t *)malloc(len > 0 ? len : 1u);
    if (!buf) {
        fclose(fp);
        return 2;
    }
    if (len > 0 && fread(buf, 1u, len, fp) != len) {
        free(buf);
        fclose(fp);
        return 2;
    }
    fclose(fp);

    ZcZcmView view;
    ZcZcmStatus st = zc_zcm_validate(buf, len, &view);
    if (st != ZC_ZCM_OK) {
        fprintf(stderr, "INVALID status=%d\n", (int)st);
        free(buf);
        return 1;
    }
    printf("OK symbols=%u layouts=%u escapes=%u strtab=%u payload=%u\n",
           view.hdr.symbols_count,
           view.hdr.layouts_count,
           view.hdr.escapes_count,
           view.hdr.strtab_size,
           view.hdr.payload_size);
    for (uint32_t i = 0; i < view.hdr.symbols_count; ++i) {
        ZcZcmSymbolEntry s;
        assert(zc_zcm_get_symbol(&view, i, &s));
        const char *name = zc_zcm_get_string(&view, s.name_off, s.name_len);
        assert(name != NULL);
        printf("SYM %.*s kind=%u flags=%u target=%u\n",
               (int)s.name_len, name, s.kind, s.flags, s.target_id);
    }
    free(buf);
    return 0;
}

static void run_unit_tests(void) {
    _Alignas(8) uint8_t buf[1024];
    size_t len = build_sample_zcm(buf, sizeof(buf));

    ZcZcmView view;
    assert(zc_zcm_validate(buf, len, &view) == ZC_ZCM_OK);
    assert(view.hdr.symbols_count == 3u);
    assert(view.hdr.layouts_count == 1u);
    assert(view.hdr.escapes_count == 2u);

    uint8_t sha[32], cap_sha[32];
    for (size_t i = 0; i < 32u; ++i) {
        sha[i] = (uint8_t)(i + 1u);
        cap_sha[i] = (uint8_t)(0xA0u + i);
    }
    assert(zc_zcm_fingerprint_matches(&view, sha, cap_sha) == 1);
    sha[0] ^= 1u;
    assert(zc_zcm_fingerprint_matches(&view, sha, cap_sha) == 0);
    sha[0] ^= 1u;
    cap_sha[31] ^= 1u;
    assert(zc_zcm_fingerprint_matches(&view, sha, cap_sha) == 0);

    ZcZcmSymbolEntry s0;
    assert(zc_zcm_get_symbol(&view, 0u, &s0) == 1);
    assert(s0.target_id == 42u);
    const char *s0_ptr = NULL;
    uint32_t s0_len = 0u;
    assert(zc_zcm_get_string_slice(&view, s0.name_off, s0.name_len, &s0_ptr, &s0_len) == 1);
    assert(s0_len == 7u && memcmp(s0_ptr, "vec_dot", 7u) == 0 && s0_ptr[s0_len] == '\0');
    ZcZcmView null_view = view;
    null_view.buf = NULL;
    assert(zc_zcm_get_string_slice(&null_view, s0.name_off, s0.name_len, &s0_ptr, &s0_len) == 0);
    assert(zc_zcm_get_string(&null_view, s0.name_off, s0.name_len) == NULL);

    ZcZcmLayoutEntry l0;
    assert(zc_zcm_get_layout(&view, 0u, &l0) == 1);
    assert(l0.size_bytes == 16u && l0.align_bytes == 16u && l0.field_count == 4u);

    ZcZcmEscapeEntry e0, e1;
    assert(zc_zcm_get_escape(&view, 0u, &e0) == 1);
    assert(e0.tier == ZC_ZCM_ESC_NO_ESCAPE && e0.max_bytes == 64u);
    assert(zc_zcm_get_escape(&view, 1u, &e1) == 1);
    assert(e1.tier == ZC_ZCM_ESC_ARG_ESCAPE && e1.max_bytes == 256u);

    /* Reject NULL & truncated */
    assert(zc_zcm_validate(NULL, len, &view) == ZC_ZCM_ERR_NULL);
    assert(zc_zcm_validate(buf, 64u, &view) == ZC_ZCM_ERR_TOO_SMALL);

    /* Reject bad magic */
    _Alignas(8) uint8_t bad[1024];
    memcpy(bad, buf, len);
    bad[0] = 'X';
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_MAGIC);

    /* Reject bad version */
    memcpy(bad, buf, len);
    zc_zcm_write_u16_le(bad + 4u, 99u);
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_VERSION);

    /* Reject wrong total_size */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + 8u, (uint32_t)len + 8u);
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_SIZE);

    /* Reject unaligned offset */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + 80u, ZC_ZCM_HEADER_SIZE + 1u);
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_ALIGN);

    /* Reject overflow count in symbols_count */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + 84u, UINT32_MAX);
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_OOB_RANGE);

    /* Reject OOB strtab */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + 108u, 9999u);
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_OOB_RANGE);

    /* Reject corrupted payload byte (CRC mismatch) */
    memcpy(bad, buf, len);
    bad[len - 1u] ^= 0x01u;
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_CRC);

    /* Reject invalid escape tier (recompute valid CRC) */
    memcpy(bad, buf, len);
    uint32_t esc_off = view.hdr.escapes_off;
    zc_zcm_write_u32_le(bad + esc_off + 4u, 9u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_ESCAPE);

    /* Reject non-power-of-two layout alignment (recompute valid CRC) */
    memcpy(bad, buf, len);
    uint32_t lay_off = view.hdr.layouts_off;
    zc_zcm_write_u32_le(bad + lay_off + 12u, 3u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_LAYOUT);

    /* Reject OOB string reference inside symbol (recompute valid CRC) */
    memcpy(bad, buf, len);
    uint32_t sym_off = view.hdr.symbols_off;
    zc_zcm_write_u32_le(bad + sym_off + 4u, view.hdr.strtab_size + 1u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_STRING);

    /* Reject invalid symbol kind (recompute valid CRC) */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + sym_off + 8u, 99u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_SYMBOL);

    /* Reject overlapping sections (layouts_off == symbols_off). */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + 88u, view.hdr.symbols_off);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_OVERLAP);

    /* Reject unaligned strtab_off when non-empty. */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + 104u, view.hdr.strtab_off + 1u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_ALIGN);

    /* Reject non-zero offset for empty payload section. */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + 116u, 0u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_OOB_RANGE);

    /* Reject non-empty section offset < 128. */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + 112u, 64u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_OOB_RANGE);

    /* Reject missing NUL terminator and interior NUL in strtab. */
    memcpy(bad, buf, len);
    bad[view.hdr.strtab_off + 7u] = 'X';
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_STRING);

    memcpy(bad, buf, len);
    bad[view.hdr.strtab_off + 3u] = '\0';
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_STRING);

    /* Reject unknown flag bits in header, symbol, layout, escape. */
    memcpy(bad, buf, len);
    zc_zcm_write_u16_le(bad + 6u, 0x8000u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_RESERVED);

    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + sym_off + 12u, 0x8000u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_SYMBOL);

    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + lay_off + 20u, 0x8000u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_LAYOUT);

    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + esc_off + 12u, 0x8000u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_ESCAPE);

    /* Reject duplicate symbol name. */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + sym_off + ZC_ZCM_SYMBOL_SIZE + 0u, 0u);
    zc_zcm_write_u32_le(bad + sym_off + ZC_ZCM_SYMBOL_SIZE + 4u, 7u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_SYMBOL);

    /* Reject duplicate escape entry for same sym_index. */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + esc_off + ZC_ZCM_ESCAPE_SIZE + 0u, 0u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_ESCAPE);

    /* Reject non-packed layout with size_bytes % align_bytes != 0, allow when packed. */
    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + lay_off + 8u, 20u);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_ERR_BAD_LAYOUT);

    memcpy(bad, buf, len);
    zc_zcm_write_u32_le(bad + lay_off + 8u, 20u);
    zc_zcm_write_u32_le(bad + lay_off + 20u, ZC_ZCM_LAYOUT_REPR_C | ZC_ZCM_LAYOUT_PACKED);
    zc_zcm_write_u32_le(bad + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(bad, len));
    assert(zc_zcm_validate(bad, len, &view) == ZC_ZCM_OK);

    /* Canonical sweep-line zero-slack certificate check. */
    assert(zc_zcm_validate(buf, len, &view) == ZC_ZCM_OK);
    assert(zc_zcm_is_canonical_layout(&view) == 1);
    assert(zc_zcm_is_canonical_layout(NULL) == 0);

    /* Trailing 8 bytes of dead unauthenticated padding still validate structurally
     * but MUST fail the canonical zero-slack certificate. */
    _Alignas(8) uint8_t padded[1024];
    memset(padded, 0, len + 8u);
    memcpy(padded, buf, len);
    zc_zcm_write_u32_le(padded + 8u, (uint32_t)(len + 8u));
    zc_zcm_write_u32_le(padded + ZC_ZCM_CRC_OFFSET, zc_zcm_compute_crc32(padded, len + 8u));
    assert(zc_zcm_validate(padded, len + 8u, &view) == ZC_ZCM_OK);
    assert(zc_zcm_is_canonical_layout(&view) == 0);

    printf("test_module_cjo: ALL PASSED\n");
}

int main(int argc, char **argv) {
    if (argc == 2) {
        return validate_file_cli(argv[1]);
    }
    run_unit_tests();
    return 0;
}
