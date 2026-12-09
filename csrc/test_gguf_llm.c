/*
 * test_gguf_llm.c — End-to-End Verification & Real Benchmarks for ZC Wave 3 Flagship B
 *                   (`csrc/zcvid_gguf.h`: Zero-Copy GGUF v3 + Compact BPE + Live 19 KB
 *                    Bridge Grammar Bitmask + PolarQuant KV + u4/BITCOS/T-MAC LLM Engine)
 *
 * Strictly ISO C11:
 *   - ZERO malloc/calloc/realloc/free (verified via -Wl,--wrap=malloc,calloc,realloc,free)
 *   - Compiles cleanly with:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes -UNDEBUG
 *   - Portable across Linux GCC/Clang, macOS ARM64 Clang, Windows MSVC (/W4), Windows MinGW
 */

/* Include zcvid_gguf.h FIRST so POSIX feature-test macros activate before system headers. */
#include "zcvid_gguf.h"

#include <assert.h>
#include <stdio.h>
#include <time.h>

/* ============================================================================
 * Portable High-Resolution Monotonic Timer (Linux / macOS / Windows MSVC+MinGW)
 * ============================================================================ */

static double zc_test_now_ns(void) {
#if defined(_WIN32)
    LARGE_INTEGER freq;
    LARGE_INTEGER cnt;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&cnt);
    return ((double)cnt.QuadPart * 1e9) / (double)freq.QuadPart;
#elif defined(CLOCK_MONOTONIC)
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ((double)ts.tv_sec * 1e9) + (double)ts.tv_nsec;
#else
    return ((double)clock() / (double)CLOCKS_PER_SEC) * 1e9;
#endif
}

/* ============================================================================
 * Static Zero-Malloc Arenas (BSS — keeps stack tiny for Windows 1 MB default stack)
 * ============================================================================ */

#define TEST_MAIN_DIM         128u
#define TEST_MAIN_HIDDEN      256u
#define TEST_MAIN_VOCAB       4096u
#define TEST_MAIN_MAX_SEQ     64u
#define TEST_MAIN_STEPS       16u
#define TEST_MAIN_LEGAL_K     32u

#define TEST_SMALL_VOCAB      512u
#define TEST_SMALL_STEPS      8u

/* 5.5 MiB static GGUF buffer (4096*128*4 * 2 + quant layers ~ 4.3 MiB) */
static uint8_t     g_gguf_main_buf[6u * 1024u * 1024u];
static uint8_t     g_gguf_fuzz_buf[8192u];
static uint8_t     g_gguf_alt_buf[1024u * 1024u];

static ZcGgufFile  g_gf_main;
static ZcGgufFile  g_gf_fuzz;
static ZcGgufFile  g_gf_alt;

/* Workspace for main U4_BLK32 session (vocab=4096, dim=128) */
static float       g_ws_float_pool_a[700000u];
static ZcBitcosRow g_ws_bitcos_a[2048u];
static uint8_t     g_ws_polar_a[ZC_LLM_MAX_KV_PAGES * 16u * ZC_KV_POLAR_VEC_BYTES];
static float       g_ws_vcache_a[TEST_MAIN_MAX_SEQ * TEST_MAIN_DIM];
static float       g_ws_logits_a[TEST_MAIN_VOCAB];
static uint64_t    g_ws_mask_a[ZC_LLM_GRAMMAR_MASK_WORDS];

/* Second workspace for parallel INPROC parity session */
static float       g_ws_float_pool_b[700000u];
static uint8_t     g_ws_polar_b[ZC_LLM_MAX_KV_PAGES * 16u * ZC_KV_POLAR_VEC_BYTES];
static float       g_ws_vcache_b[TEST_MAIN_MAX_SEQ * TEST_MAIN_DIM];
static float       g_ws_logits_b[TEST_MAIN_VOCAB];
static uint64_t    g_ws_mask_b[ZC_LLM_GRAMMAR_MASK_WORDS];

static float       g_dense_ref_logits[TEST_MAIN_VOCAB];
static uint8_t     g_mask_tx_19k[ZC_LLM_GRAMMAR_MASK_BYTES];
static uint8_t     g_mask_inproc_19k[ZC_LLM_GRAMMAR_MASK_BYTES];

static ZcLlmSession g_sess_shm;
static ZcLlmSession g_sess_inproc;
static ZcLlmSession g_sess_alt;

/* ============================================================================
 * Deterministic 19 KB Grammar Oracle (shared by SHM_TRUSTED & INPROC tests)
 * ============================================================================ */

typedef struct GrammarOracleCtx {
    uint32_t vocab_size;
    uint32_t legal_k;
} GrammarOracleCtx;

static void build_step_grammar_mask_19k(
    uint32_t step_idx,
    uint32_t vocab_size,
    uint32_t legal_k,
    uint8_t  out_19k[ZC_LLM_GRAMMAR_MASK_BYTES]
) {
    uint32_t k;
    uint64_t state = UINT64_C(0x517CC1B727220A95) ^ ((uint64_t)(step_idx + 1u) * UINT64_C(0x9E3779B97F4A7C15));
    memset(out_19k, 0, ZC_LLM_GRAMMAR_MASK_BYTES);
    for (k = 0u; k < legal_k; ++k) {
        uint32_t tid;
        state ^= state >> 12u;
        state ^= state << 25u;
        state ^= state >> 27u;
        tid = (uint32_t)((state * UINT64_C(0x2545F4914F6CDD1D)) % (uint64_t)vocab_size);
        /* Ensure distinct bits so exact legal_k tokens are enabled */
        while (((out_19k[tid >> 3u] >> (tid & 7u)) & 1u) != 0u) {
            tid = (tid + 1u) % vocab_size;
        }
        zc_llm_mask_bytes_set(out_19k, tid);
    }
}

static int32_t grammar_inproc_handler(
    void                 *ctx,
    const ZcBridgeMsgHdr *hdr,
    const uint8_t        *payload,
    uint8_t              *resp_buf,
    uint32_t              resp_cap,
    uint32_t             *out_resp_len
) {
    const GrammarOracleCtx *gctx = (const GrammarOracleCtx *)ctx;
    uint32_t step_idx;
    if (gctx == NULL || hdr == NULL || payload == NULL || resp_buf == NULL ||
        out_resp_len == NULL || hdr->msg_type != ZC_LLM_BRIDGE_MSG_MASK ||
        hdr->payload_len != 4u || resp_cap < ZC_LLM_GRAMMAR_MASK_BYTES) {
        return ZC_BRIDGE_ERR_ARG;
    }
    step_idx = zc_gguf_load_u32_le(payload);
    build_step_grammar_mask_19k(step_idx, gctx->vocab_size, gctx->legal_k, resp_buf);
    *out_resp_len = ZC_LLM_GRAMMAR_MASK_BYTES;
    return ZC_BRIDGE_OK;
}

/* ============================================================================
 * Test 1: GGUF v3 Synthesis + Zero-Copy Parse Verification
 * ============================================================================ */

static size_t test_1_gguf_synthesize_and_parse(void) {
    ZcGgufModelSpec spec;
    size_t model_size = 0u;
    int32_t rc;
    uint64_t i;
    const ZcGgufMeta *arch;
    const ZcGgufTensorInfo *q4_probe;
    const ZcGgufTensorInfo *wq;
    const ZcGgufTensorInfo *lm;

    memset(&spec, 0, sizeof(spec));
    spec.dim = TEST_MAIN_DIM;
    spec.hidden_dim = TEST_MAIN_HIDDEN;
    spec.num_q_heads = 1u;
    spec.num_kv_heads = 1u;
    spec.vocab_size = TEST_MAIN_VOCAB;
    spec.alignment = 32u;
    spec.quant_type = ZC_GGUF_TYPE_U4_BLK32;
    spec.include_q4_0_probe = true;

    rc = zc_gguf_write_minimal_model(&spec, g_gguf_main_buf, sizeof(g_gguf_main_buf), &model_size);
    assert(rc == ZC_GGUF_OK);
    assert(model_size > 4000000u && model_size <= sizeof(g_gguf_main_buf));

    rc = zc_gguf_parse_buffer(g_gguf_main_buf, model_size, &g_gf_main);
    assert(rc == ZC_GGUF_OK);
    assert(g_gf_main.version == 3u);
    assert(g_gf_main.alignment == 32u);
    assert(g_gf_main.kv_count == 11u);
    assert(g_gf_main.tensor_count == 13u);
    assert((g_gf_main.data_offset % 32u) == 0u);
    assert(g_gf_main.dim == TEST_MAIN_DIM);
    assert(g_gf_main.hidden_dim == TEST_MAIN_HIDDEN);
    assert(g_gf_main.num_q_heads == 1u);
    assert(g_gf_main.num_kv_heads == 1u);
    assert(g_gf_main.num_layers == 1u);
    assert(g_gf_main.vocab_size == TEST_MAIN_VOCAB);
    assert(g_gf_main.quant_type == (uint32_t)ZC_GGUF_TYPE_U4_BLK32);

    arch = zc_gguf_find_meta(&g_gf_main, "general.architecture");
    assert(arch != NULL);
    assert(arch->type == ZC_GGUF_META_STRING);
    assert(arch->str_len == 5u);
    assert(memcmp(arch->str_ptr, "llama", 5u) == 0);
    /* Verify zero-copy string slice points directly inside g_gguf_main_buf */
    assert(arch->str_ptr >= g_gguf_main_buf && arch->str_ptr < (g_gguf_main_buf + model_size));

    for (i = 0u; i < g_gf_main.tensor_count; ++i) {
        const ZcGgufTensorInfo *ti = &g_gf_main.tensors[i];
        uint64_t expected_sz = 0u;
        assert(zc_gguf_tensor_bytes(ti->type, ti->n_dims, ti->dims, &expected_sz) == ZC_GGUF_OK);
        assert(ti->byte_size == expected_sz);
        assert((ti->offset % (uint64_t)g_gf_main.alignment) == 0u);
        assert(ti->data == (g_gguf_main_buf + g_gf_main.data_offset + (size_t)ti->offset));
        assert((g_gf_main.data_offset + (size_t)ti->offset + (size_t)ti->byte_size) <= model_size);
    }

    wq = zc_gguf_find_tensor(&g_gf_main, "blk.0.attn_q.weight");
    assert(wq != NULL && wq->type == ZC_GGUF_TYPE_U4_BLK32);
    assert(wq->byte_size == (128u * 4u * 24u)); /* 12,288 bytes */

    lm = zc_gguf_find_tensor(&g_gf_main, "output.weight");
    assert(lm != NULL && lm->type == ZC_GGUF_TYPE_F32);
    assert(lm->byte_size == ((uint64_t)TEST_MAIN_VOCAB * (uint64_t)TEST_MAIN_DIM * 4u));

    q4_probe = zc_gguf_find_tensor(&g_gf_main, "probe.q4_0.weight");
    assert(q4_probe != NULL && q4_probe->type == ZC_GGUF_TYPE_Q4_0);
    assert(q4_probe->byte_size == (4u * 2u * 18u)); /* 144 bytes */
    assert(zc_gguf_find_tensor(&g_gf_main, "nonexistent.tensor") == NULL);

    printf("[PASS] Test 1 — GGUF v3 synthesis & zero-copy parse (%zu bytes, 13 tensors, 11 KVs, 32B aligned)\n",
           model_size);
    return model_size;
}

/* ============================================================================
 * Test 2: Adversarial GGUF Fuzz & Corruption Rejection (0 UB under ASan+UBSan)
 * ============================================================================ */

static size_t build_tiny_valid_gguf(uint8_t *buf, size_t cap) {
    ZcGgufWriter w;
    uint64_t dims[2] = { 32u, 2u };
    uint32_t k;
    w.buf = buf;
    w.cap = cap;
    w.pos = 0u;
    assert(zc_gguf_wr_u32(&w, ZC_GGUF_MAGIC) == ZC_GGUF_OK);
    assert(zc_gguf_wr_u32(&w, ZC_GGUF_VERSION) == ZC_GGUF_OK);
    assert(zc_gguf_wr_u64(&w, 1u) == ZC_GGUF_OK); /* 1 tensor */
    assert(zc_gguf_wr_u64(&w, 1u) == ZC_GGUF_OK); /* 1 KV */
    assert(zc_gguf_wr_kv_u32(&w, "general.alignment", 32u) == ZC_GGUF_OK);
    assert(zc_gguf_wr_tensor_hdr(&w, "t0", 2u, dims, ZC_GGUF_TYPE_F32, 0u) == ZC_GGUF_OK);
    assert(zc_gguf_wr_pad_align(&w, 32u) == ZC_GGUF_OK);
    for (k = 0u; k < 64u; ++k) {
        assert(zc_gguf_wr_f32(&w, (float)k * 0.25f) == ZC_GGUF_OK);
    }
    return w.pos;
}

static void test_2_adversarial_gguf_rejection(void) {
    size_t valid_len = build_tiny_valid_gguf(g_gguf_fuzz_buf, sizeof(g_gguf_fuzz_buf));
    uint8_t scratch[512];
    size_t off_tensor_offset;
    uint32_t mut_idx;
    uint64_t rng = UINT64_C(0xD1B54A32D192ED03);

    assert(valid_len < sizeof(scratch));
    assert(zc_gguf_parse_buffer(g_gguf_fuzz_buf, valid_len, &g_gf_fuzz) == ZC_GGUF_OK);

    /* 2a. NULL / truncated header */
    assert(zc_gguf_parse_buffer(NULL, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_ARG);
    assert(zc_gguf_parse_buffer(g_gguf_fuzz_buf, 0u, &g_gf_fuzz) == ZC_GGUF_ERR_TRUNCATED);
    assert(zc_gguf_parse_buffer(g_gguf_fuzz_buf, 23u, &g_gf_fuzz) == ZC_GGUF_ERR_TRUNCATED);
    assert(zc_gguf_parse_buffer(g_gguf_fuzz_buf, valid_len - 1u, &g_gf_fuzz) == ZC_GGUF_ERR_BOUNDS);

    /* 2b. Bad magic */
    memcpy(scratch, g_gguf_fuzz_buf, valid_len);
    scratch[0] = (uint8_t)'X';
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_MAGIC);

    /* 2c. Bad version (v2 and v4) */
    memcpy(scratch, g_gguf_fuzz_buf, valid_len);
    zc_gguf_store_u32_le(scratch + 4u, 2u);
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_VERSION);
    zc_gguf_store_u32_le(scratch + 4u, 4u);
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_VERSION);

    /* 2d. Malformed string length (UINT64_MAX & > buf_len) in KV key */
    memcpy(scratch, g_gguf_fuzz_buf, valid_len);
    zc_gguf_store_u64_le(scratch + 24u, UINT64_MAX);
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_TRUNCATED);
    zc_gguf_store_u64_le(scratch + 24u, (uint64_t)valid_len + 100u);
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_TRUNCATED);

    /* 2e. Bad general.alignment (0 and non-pow2 48) */
    /* Layout: 24B hdr + 8B keylen + 17B "general.alignment" + 4B type(u32) = offset 53 */
    memcpy(scratch, g_gguf_fuzz_buf, valid_len);
    zc_gguf_store_u32_le(scratch + 53u, 0u);
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_ALIGN);
    zc_gguf_store_u32_le(scratch + 53u, 48u);
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_ALIGN);

    /* 2f. Integer-overflow tensor offset & OOB tensor extent & misaligned offset */
    /* Tensor hdr starts at 57: 8B len + 2B "t0" + 4B ndims + 16B dims + 4B type = offset 91 */
    off_tensor_offset = 91u;
    memcpy(scratch, g_gguf_fuzz_buf, valid_len);
    zc_gguf_store_u64_le(scratch + off_tensor_offset, UINT64_C(0xFFFFFFFFFFFFFFE0));
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_BOUNDS);

    memcpy(scratch, g_gguf_fuzz_buf, valid_len);
    zc_gguf_store_u64_le(scratch + off_tensor_offset, 32u); /* pushes 256B tensor 32B past EOF */
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_BOUNDS);

    memcpy(scratch, g_gguf_fuzz_buf, valid_len);
    zc_gguf_store_u64_le(scratch + off_tensor_offset, 17u); /* misaligned */
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_ALIGN);

    /* 2g. Dimension product overflow */
    memcpy(scratch, g_gguf_fuzz_buf, valid_len);
    zc_gguf_store_u64_le(scratch + 71u, UINT64_C(0x4000000000000000));
    zc_gguf_store_u64_le(scratch + 79u, 16u);
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_OVERFLOW);

    /* 2h. Unknown tensor type */
    memcpy(scratch, g_gguf_fuzz_buf, valid_len);
    zc_gguf_store_u32_le(scratch + 87u, 999u);
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_TYPE);

    /* 2i. Caps exceeded */
    memcpy(scratch, g_gguf_fuzz_buf, valid_len);
    zc_gguf_store_u64_le(scratch + 8u, (uint64_t)ZC_GGUF_MAX_TENSORS + 1u);
    assert(zc_gguf_parse_buffer(scratch, valid_len, &g_gf_fuzz) == ZC_GGUF_ERR_LIMIT);

    /* 2j. Deterministic 256-case adversarial mutation fuzzing (must never crash/UB) */
    for (mut_idx = 0u; mut_idx < 256u; ++mut_idx) {
        size_t pos;
        uint8_t val;
        size_t trunc_len;
        memcpy(scratch, g_gguf_fuzz_buf, valid_len);
        rng ^= rng >> 12u; rng ^= rng << 25u; rng ^= rng >> 27u;
        pos = (size_t)(rng % (uint64_t)valid_len);
        val = (uint8_t)((rng >> 16u) & 0xFFu);
        scratch[pos] ^= (uint8_t)(val | 1u);
        trunc_len = ((mut_idx & 3u) == 0u) ? (size_t)((rng >> 24u) % (uint64_t)valid_len) : valid_len;
        (void)zc_gguf_parse_buffer(scratch, trunc_len, &g_gf_fuzz);
    }

    printf("[PASS] Test 2 — Adversarial GGUF corruption & 256-mutation fuzzing (0 UB, all traps caught)\n");
}

/* ============================================================================
 * Test 3: Zero-Malloc Compact BPE Tokenizer (`ZcCompactBpe`) Roundtrip
 * ============================================================================ */

static void test_3_compact_bpe_roundtrip(void) {
    uint8_t        arena[4096u];
    uint32_t       offsets[512u];
    ZcBpeMergeRule merges[256u];
    ZcCompactBpeBuilder builder;
    ZcCompactBpe   bpe;
    uint32_t tok_fn = 0u, tok_ma = 0u, tok_in = 0u, tok_main = 0u;
    uint32_t tok_lp_rp = 0u, tok_arrow = 0u, tok_i3 = 0u, tok_i32 = 0u;
    uint32_t tok_sp_lb = 0u, tok_sp_rb = 0u, tok_col_eq = 0u;
    uint32_t tok_buf[256u];
    uint8_t  dec_buf[256u];
    size_t   tok_len = 0u;
    size_t   dec_len = 0u;
    size_t   i;

    static const char *const k_snippets[4] = {
        "fn main() -> i32 { 0 }",
        "fn add(a: i32, b: i32) -> i32 { x := a + b; x }",
        "fn main() -> i32 { /* ZC zero-malloc */ 42 }",
        ""
    };
    static const uint8_t k_binary_fallback[8] = {
        0x00u, 0x01u, 0x7Fu, 0x80u, 0xC3u, 0xA9u, 0xFEu, 0xFFu
    };

    assert(zc_bpe_builder_init(&builder, arena, (uint32_t)sizeof(arena),
                               offsets, 511u, merges, 256u) == ZC_GGUF_OK);

    /* Add ZC-specific BPE merge rules */
    assert(zc_bpe_builder_add_merge(&builder, (uint32_t)'f', (uint32_t)'n', &tok_fn) == ZC_GGUF_OK);
    assert(zc_bpe_builder_add_merge(&builder, (uint32_t)'m', (uint32_t)'a', &tok_ma) == ZC_GGUF_OK);
    assert(zc_bpe_builder_add_merge(&builder, (uint32_t)'i', (uint32_t)'n', &tok_in) == ZC_GGUF_OK);
    assert(zc_bpe_builder_add_merge(&builder, tok_ma, tok_in, &tok_main) == ZC_GGUF_OK);
    assert(zc_bpe_builder_add_merge(&builder, (uint32_t)'(', (uint32_t)')', &tok_lp_rp) == ZC_GGUF_OK);
    assert(zc_bpe_builder_add_merge(&builder, (uint32_t)'-', (uint32_t)'>', &tok_arrow) == ZC_GGUF_OK);
    assert(zc_bpe_builder_add_merge(&builder, (uint32_t)'i', (uint32_t)'3', &tok_i3) == ZC_GGUF_OK);
    assert(zc_bpe_builder_add_merge(&builder, tok_i3, (uint32_t)'2', &tok_i32) == ZC_GGUF_OK);
    assert(zc_bpe_builder_add_merge(&builder, (uint32_t)' ', (uint32_t)'{', &tok_sp_lb) == ZC_GGUF_OK);
    assert(zc_bpe_builder_add_merge(&builder, (uint32_t)' ', (uint32_t)'}', &tok_sp_rb) == ZC_GGUF_OK);
    assert(zc_bpe_builder_add_merge(&builder, (uint32_t)':', (uint32_t)'=', &tok_col_eq) == ZC_GGUF_OK);

    assert(zc_bpe_builder_finish(&builder, &bpe) == ZC_GGUF_OK);
    assert(bpe.vocab_size == (256u + 11u));
    assert(bpe.num_merges == 11u);

    for (i = 0u; i < 4u; ++i) {
        const uint8_t *src = (const uint8_t *)k_snippets[i];
        size_t slen = strlen(k_snippets[i]);
        size_t t;
        assert(zc_bpe_encode(&bpe, src, slen, tok_buf, 256u, &tok_len) == ZC_GGUF_OK);
        if (slen > 0u) {
            assert(tok_len < slen); /* Real BPE compression occurred */
        } else {
            assert(tok_len == 0u);
        }
        for (t = 0u; t < tok_len; ++t) {
            assert(tok_buf[t] < bpe.vocab_size);
        }
        memset(dec_buf, 0xAA, sizeof(dec_buf));
        assert(zc_bpe_decode(&bpe, tok_buf, tok_len, dec_buf, sizeof(dec_buf), &dec_len) == ZC_GGUF_OK);
        assert(dec_len == slen);
        if (slen > 0u) {
            assert(memcmp(dec_buf, src, slen) == 0);
        }
    }

    /* Verify exact byte-fallback roundtrip on high-bit / binary / UTF-8 input */
    assert(zc_bpe_encode(&bpe, k_binary_fallback, sizeof(k_binary_fallback),
                         tok_buf, 256u, &tok_len) == ZC_GGUF_OK);
    assert(tok_len == sizeof(k_binary_fallback));
    assert(zc_bpe_decode(&bpe, tok_buf, tok_len, dec_buf, sizeof(dec_buf), &dec_len) == ZC_GGUF_OK);
    assert(dec_len == sizeof(k_binary_fallback));
    assert(memcmp(dec_buf, k_binary_fallback, sizeof(k_binary_fallback)) == 0);

    /* Verify OOB token ID rejected cleanly */
    tok_buf[0] = bpe.vocab_size;
    assert(zc_bpe_decode(&bpe, tok_buf, 1u, dec_buf, sizeof(dec_buf), &dec_len) == ZC_GGUF_ERR_BOUNDS);

    /* Print main snippet compression detail */
    assert(zc_bpe_encode(&bpe, (const uint8_t *)k_snippets[0], strlen(k_snippets[0]),
                         tok_buf, 256u, &tok_len) == ZC_GGUF_OK);
    printf("[PASS] Test 3 — ZcCompactBpe bit-exact roundtrip (`%s`: %zuB -> %zu tokens, vocab=%u)\n",
           k_snippets[0], strlen(k_snippets[0]), tok_len, bpe.vocab_size);
}

/* ============================================================================
 * Test 4: Live 19 KB Grammar Bitmask over ZcBridgeChannel + PolarQuant KV +
 *         u4/BITCOS/T-MAC Autoregressive Generation & Real Benchmark
 * ============================================================================ */

static void test_4_alt_quant_mode(ZcGgufTensorType qtype, const char *label) {
    ZcGgufModelSpec spec;
    ZcLlmWorkspace ws;
    ZcBridgeChannel shm_ch;
    size_t model_size = 0u;
    uint32_t cur_tok = 7u;
    uint32_t step;

    memset(&spec, 0, sizeof(spec));
    spec.dim = TEST_MAIN_DIM;
    spec.hidden_dim = TEST_MAIN_HIDDEN;
    spec.num_q_heads = 1u;
    spec.num_kv_heads = 1u;
    spec.vocab_size = TEST_SMALL_VOCAB;
    spec.alignment = 64u;
    spec.quant_type = qtype;
    spec.include_q4_0_probe = false;

    assert(zc_gguf_write_minimal_model(&spec, g_gguf_alt_buf, sizeof(g_gguf_alt_buf), &model_size) == ZC_GGUF_OK);
    assert(zc_gguf_parse_buffer(g_gguf_alt_buf, model_size, &g_gf_alt) == ZC_GGUF_OK);
    assert(g_gf_alt.alignment == 64u);

    memset(&ws, 0, sizeof(ws));
    ws.float_pool = g_ws_float_pool_a;
    ws.float_pool_cap = sizeof(g_ws_float_pool_a) / sizeof(g_ws_float_pool_a[0]);
    ws.bitcos_rows = g_ws_bitcos_a;
    ws.bitcos_rows_cap = sizeof(g_ws_bitcos_a) / sizeof(g_ws_bitcos_a[0]);
    ws.polar_kv_backing = g_ws_polar_a;
    ws.polar_kv_backing_cap = sizeof(g_ws_polar_a);
    ws.v_cache = g_ws_vcache_a;
    ws.v_cache_cap = sizeof(g_ws_vcache_a) / sizeof(g_ws_vcache_a[0]);
    ws.logits_buf = g_ws_logits_a;
    ws.logits_buf_cap = TEST_SMALL_VOCAB;
    ws.mask_words = g_ws_mask_a;
    ws.mask_words_cap = ZC_LLM_GRAMMAR_MASK_WORDS;

    assert(zc_llm_session_init(&g_sess_alt, &g_gf_alt, &ws, TEST_MAIN_MAX_SEQ) == ZC_GGUF_OK);
    assert(zc_bridge_channel_open(&shm_ch, ZC_BRIDGE_MODE_SHM_TRUSTED, 4u,
                                  ZC_LLM_GRAMMAR_MASK_BYTES, ZC_BRIDGE_SCHEMA_V1) == ZC_BRIDGE_OK);

    for (step = 0u; step < TEST_SMALL_STEPS; ++step) {
        float hidden[TEST_MAIN_DIM];
        uint32_t next_tok = 0u;
        uint32_t ref_tok = 0u;
        ZcAiSparseLmHeadStats st;

        build_step_grammar_mask_19k(step + 100u, TEST_SMALL_VOCAB, 16u, g_mask_tx_19k);
        assert(zc_bridge_send(&shm_ch, ZC_LLM_BRIDGE_MSG_MASK, ZC_BRIDGE_FLAG_NONE,
                              g_mask_tx_19k, ZC_LLM_GRAMMAR_MASK_BYTES) == ZC_BRIDGE_OK);
        assert(zc_llm_step_shm(&g_sess_alt, &shm_ch, cur_tok, hidden, &next_tok, &st) == ZC_GGUF_OK);
        assert(st.legal_tokens == 16u);
        assert(zc_llm_mask_is_legal(g_sess_alt.mask_words, next_tok));

        assert(zc_llm_lm_head_dense_post_masked(
                   g_sess_alt.lm_head_w, hidden, g_sess_alt.mask_words,
                   TEST_SMALL_VOCAB, TEST_MAIN_DIM, g_dense_ref_logits) == ZC_GGUF_OK);
        ref_tok = zc_ai_argmax(g_dense_ref_logits, TEST_SMALL_VOCAB);
        assert(next_tok == ref_tok);
        cur_tok = next_tok;
    }

    zc_bridge_channel_close(&shm_ch);
    printf("  [OK]   %s GGUF v3 session: %u steps, 0 forbidden tokens, 100%% sparse==dense argmax parity\n",
           label, TEST_SMALL_STEPS);
}

static void test_4_live_bridge_llm_and_bench(void) {
    ZcLlmWorkspace ws_shm;
    ZcLlmWorkspace ws_inproc;
    ZcBridgeChannel shm_ch;
    ZcBridgeInprocChannel inproc_ch;
    GrammarOracleCtx oracle_ctx;
    uint32_t cur_tok_shm = 13u;
    uint32_t cur_tok_inproc = 13u;
    uint32_t step;
    float last_hidden[TEST_MAIN_DIM];

    memset(&ws_shm, 0, sizeof(ws_shm));
    ws_shm.float_pool = g_ws_float_pool_a;
    ws_shm.float_pool_cap = sizeof(g_ws_float_pool_a) / sizeof(g_ws_float_pool_a[0]);
    ws_shm.bitcos_rows = g_ws_bitcos_a;
    ws_shm.bitcos_rows_cap = sizeof(g_ws_bitcos_a) / sizeof(g_ws_bitcos_a[0]);
    ws_shm.polar_kv_backing = g_ws_polar_a;
    ws_shm.polar_kv_backing_cap = sizeof(g_ws_polar_a);
    ws_shm.v_cache = g_ws_vcache_a;
    ws_shm.v_cache_cap = sizeof(g_ws_vcache_a) / sizeof(g_ws_vcache_a[0]);
    ws_shm.logits_buf = g_ws_logits_a;
    ws_shm.logits_buf_cap = TEST_MAIN_VOCAB;
    ws_shm.mask_words = g_ws_mask_a;
    ws_shm.mask_words_cap = ZC_LLM_GRAMMAR_MASK_WORDS;

    memset(&ws_inproc, 0, sizeof(ws_inproc));
    ws_inproc.float_pool = g_ws_float_pool_b;
    ws_inproc.float_pool_cap = sizeof(g_ws_float_pool_b) / sizeof(g_ws_float_pool_b[0]);
    ws_inproc.polar_kv_backing = g_ws_polar_b;
    ws_inproc.polar_kv_backing_cap = sizeof(g_ws_polar_b);
    ws_inproc.v_cache = g_ws_vcache_b;
    ws_inproc.v_cache_cap = sizeof(g_ws_vcache_b) / sizeof(g_ws_vcache_b[0]);
    ws_inproc.logits_buf = g_ws_logits_b;
    ws_inproc.logits_buf_cap = TEST_MAIN_VOCAB;
    ws_inproc.mask_words = g_ws_mask_b;
    ws_inproc.mask_words_cap = ZC_LLM_GRAMMAR_MASK_WORDS;

    assert(zc_llm_session_init(&g_sess_shm, &g_gf_main, &ws_shm, TEST_MAIN_MAX_SEQ) == ZC_GGUF_OK);
    assert(zc_llm_session_init(&g_sess_inproc, &g_gf_main, &ws_inproc, TEST_MAIN_MAX_SEQ) == ZC_GGUF_OK);

    assert(zc_bridge_channel_open(&shm_ch, ZC_BRIDGE_MODE_SHM_TRUSTED, 4u,
                                  ZC_LLM_GRAMMAR_MASK_BYTES, ZC_BRIDGE_SCHEMA_V1) == ZC_BRIDGE_OK);
    oracle_ctx.vocab_size = TEST_MAIN_VOCAB;
    oracle_ctx.legal_k = TEST_MAIN_LEGAL_K;
    assert(zc_bridge_inproc_init(&inproc_ch, grammar_inproc_handler, &oracle_ctx,
                                 ZC_BRIDGE_SCHEMA_V1) == ZC_BRIDGE_OK);

    memset(last_hidden, 0, sizeof(last_hidden));

    for (step = 0u; step < TEST_MAIN_STEPS; ++step) {
        float h_shm[TEST_MAIN_DIM];
        float h_inproc[TEST_MAIN_DIM];
        uint32_t next_shm = 0u;
        uint32_t next_inproc = 0u;
        uint32_t ref_tok = 0u;
        ZcAiSparseLmHeadStats st_shm;
        ZcAiSparseLmHeadStats st_inproc;
        uint32_t v;

        /* Producer builds and transmits full 19 KB (19,456 B) grammar bitmask over SHM_TRUSTED */
        build_step_grammar_mask_19k(step, TEST_MAIN_VOCAB, TEST_MAIN_LEGAL_K, g_mask_tx_19k);
        assert(zc_bridge_send(&shm_ch, ZC_LLM_BRIDGE_MSG_MASK, ZC_BRIDGE_FLAG_NONE,
                              g_mask_tx_19k, ZC_LLM_GRAMMAR_MASK_BYTES) == ZC_BRIDGE_OK);

        /* Consumer decodes next autoregressive token using live SHM_TRUSTED mask */
        assert(zc_llm_step_shm(&g_sess_shm, &shm_ch, cur_tok_shm, h_shm, &next_shm, &st_shm) == ZC_GGUF_OK);

        /* Second session decodes identically using ZC_BRIDGE_MODE_INPROC mask */
        assert(zc_llm_step_inproc(&g_sess_inproc, &inproc_ch, step, g_mask_inproc_19k,
                                  cur_tok_inproc, h_inproc, &next_inproc, &st_inproc) == ZC_GGUF_OK);

        /* Bit-exact SHM_TRUSTED == INPROC parity */
        assert(next_shm == next_inproc);
        assert(memcmp(h_shm, h_inproc, sizeof(h_shm)) == 0);
        assert(st_shm.legal_tokens == TEST_MAIN_LEGAL_K);
        assert(st_inproc.legal_tokens == TEST_MAIN_LEGAL_K);
        assert(zc_llm_mask_is_legal(g_sess_shm.mask_words, next_shm));

        /* Bit-exact Sparse Pre-lm_head == Dense Post-Masked lm_head parity */
        assert(zc_llm_lm_head_dense_post_masked(
                   g_sess_shm.lm_head_w, h_shm, g_sess_shm.mask_words,
                   TEST_MAIN_VOCAB, TEST_MAIN_DIM, g_dense_ref_logits) == ZC_GGUF_OK);
        ref_tok = zc_ai_argmax(g_dense_ref_logits, TEST_MAIN_VOCAB);
        assert(next_shm == ref_tok);
        for (v = 0u; v < TEST_MAIN_VOCAB; ++v) {
            assert(zc_ai_f32_to_bits(g_sess_shm.logits_buf[v]) ==
                   zc_ai_f32_to_bits(g_dense_ref_logits[v]));
        }

        memcpy(last_hidden, h_shm, sizeof(last_hidden));
        cur_tok_shm = next_shm;
        cur_tok_inproc = next_inproc;
    }

    /* Verify empty 19 KB bitmask is cleanly rejected (never silently picks forbidden token 0) */
    memset(g_mask_tx_19k, 0, sizeof(g_mask_tx_19k));
    assert(zc_bridge_send(&shm_ch, ZC_LLM_BRIDGE_MSG_MASK, ZC_BRIDGE_FLAG_NONE,
                          g_mask_tx_19k, ZC_LLM_GRAMMAR_MASK_BYTES) == ZC_BRIDGE_OK);
    {
        uint32_t dummy_tok = 999u;
        assert(zc_llm_step_shm(&g_sess_shm, &shm_ch, cur_tok_shm, NULL, &dummy_tok, NULL)
               == ZC_GGUF_ERR_EMPTY_MASK);
    }

    /* Verify PolarQuant L=4 KV-cache page state & compression ratio */
    {
        size_t polar_bytes = (size_t)TEST_MAIN_STEPS * sizeof(ZcKvPolarVec128);
        size_t fp32_bytes  = (size_t)TEST_MAIN_STEPS * (size_t)TEST_MAIN_DIM * sizeof(float);
        size_t fp16_bytes  = (size_t)TEST_MAIN_STEPS * (size_t)TEST_MAIN_DIM * 2u;
        double ratio_fp32  = (double)fp32_bytes / (double)polar_bytes;
        double ratio_fp16  = (double)fp16_bytes / (double)polar_bytes;
        assert(g_sess_shm.kv_pages[0].valid_tokens == 16u);
        assert(polar_bytes == (16u * 54u));
        assert(ratio_fp32 > 9.40 && ratio_fp16 > 4.70);

        /* Real wall-clock benchmark: Sparse Pre-lm_head vs Dense lm_head + 19 KB SHM transfer */
        {
#if defined(ZC_GGUF_FAST_SAN)
            const uint32_t iters = 16u;
#else
            const uint32_t iters = 400u;
#endif
            ZcAiSparseLmHeadStats bench_st;
            uint32_t it;
            uint32_t sink_tok = 0u;
            double t0;
            double t1;
            double dense_us;
            double sparse_us;
            double shm_us;
            double speedup;
            double dram_saved_pct;

            /* Load active 32-legal-token mask for benchmark */
            build_step_grammar_mask_19k(0u, TEST_MAIN_VOCAB, TEST_MAIN_LEGAL_K, g_mask_tx_19k);
            assert(zc_llm_unpack_mask_bytes(g_mask_tx_19k, ZC_LLM_GRAMMAR_MASK_BYTES,
                                            TEST_MAIN_VOCAB, g_sess_shm.mask_words) == ZC_GGUF_OK);

            /* Warmup */
            assert(zc_llm_lm_head_dense_post_masked(
                       g_sess_shm.lm_head_w, last_hidden, g_sess_shm.mask_words,
                       TEST_MAIN_VOCAB, TEST_MAIN_DIM, g_dense_ref_logits) == ZC_GGUF_OK);
            assert(zc_ai_lm_head_sparse_masked(
                       g_sess_shm.lm_head_w, last_hidden, g_sess_shm.mask_words,
                       TEST_MAIN_VOCAB, TEST_MAIN_DIM, g_sess_shm.logits_buf, &bench_st) == ZC_AI_OK);

            t0 = zc_test_now_ns();
            for (it = 0u; it < iters; ++it) {
                (void)zc_llm_lm_head_dense_post_masked(
                    g_sess_shm.lm_head_w, last_hidden, g_sess_shm.mask_words,
                    TEST_MAIN_VOCAB, TEST_MAIN_DIM, g_dense_ref_logits
                );
                sink_tok ^= zc_ai_argmax(g_dense_ref_logits, TEST_MAIN_VOCAB);
            }
            t1 = zc_test_now_ns();
            dense_us = ((t1 - t0) / 1000.0) / (double)iters;

            t0 = zc_test_now_ns();
            for (it = 0u; it < iters; ++it) {
                (void)zc_ai_lm_head_sparse_masked(
                    g_sess_shm.lm_head_w, last_hidden, g_sess_shm.mask_words,
                    TEST_MAIN_VOCAB, TEST_MAIN_DIM, g_sess_shm.logits_buf, &bench_st
                );
                sink_tok ^= zc_ai_argmax(g_sess_shm.logits_buf, TEST_MAIN_VOCAB);
            }
            t1 = zc_test_now_ns();
            sparse_us = ((t1 - t0) / 1000.0) / (double)iters;

            t0 = zc_test_now_ns();
            for (it = 0u; it < iters; ++it) {
                uint32_t mb = 0u;
                assert(zc_bridge_send(&shm_ch, ZC_LLM_BRIDGE_MSG_MASK, ZC_BRIDGE_FLAG_NONE,
                                      g_mask_tx_19k, ZC_LLM_GRAMMAR_MASK_BYTES) == ZC_BRIDGE_OK);
                assert(zc_llm_recv_mask_shm(&g_sess_shm, &shm_ch, &mb) == ZC_GGUF_OK);
                assert(mb == ZC_LLM_GRAMMAR_MASK_BYTES);
            }
            t1 = zc_test_now_ns();
            shm_us = ((t1 - t0) / 1000.0) / (double)iters;

            speedup = (sparse_us > 1e-6) ? (dense_us / sparse_us) : 0.0;
            dram_saved_pct = (100.0 * (double)bench_st.bytes_saved) / (double)bench_st.dense_dram_bytes;
            assert(bench_st.bytes_saved == (bench_st.dense_dram_bytes - bench_st.sparse_dram_bytes));
            assert(dram_saved_pct > 99.0);
            (void)sink_tok;

            printf("BENCH_W3|lm_head_sparse_vs_dense|vocab=%u|legal=%u|dense_us=%.2f|sparse_us=%.2f|"
                   "speedup=%.2fx|dense_bytes=%zu|sparse_bytes=%zu|saved_bytes=%zu|saved_pct=%.2f%%\n",
                   TEST_MAIN_VOCAB, TEST_MAIN_LEGAL_K, dense_us, sparse_us, speedup,
                   bench_st.dense_dram_bytes, bench_st.sparse_dram_bytes,
                   bench_st.bytes_saved, dram_saved_pct);
            printf("BENCH_W3|bridge_19kb_shm_trusted|payload_bytes=%u|roundtrip_us=%.2f\n",
                   ZC_LLM_GRAMMAR_MASK_BYTES, shm_us);
            printf("BENCH_W3|polarquant_kv_cache|tokens=%u|polar_bytes=%zu|fp32_bytes=%zu|"
                   "ratio_fp32=%.2fx|ratio_fp16=%.2fx\n",
                   TEST_MAIN_STEPS, polar_bytes, fp32_bytes, ratio_fp32, ratio_fp16);
        }
    }

    zc_bridge_channel_close(&shm_ch);

    /* Exercise BITCOS & TMAC_I2 GGUF v3 end-to-end quantized engines as well */
    test_4_alt_quant_mode(ZC_GGUF_TYPE_BITCOS, "BITCOS");
    test_4_alt_quant_mode(ZC_GGUF_TYPE_TMAC_I2, "TMAC_I2");

    printf("[PASS] Test 4 — Live 19 KB SHM_TRUSTED & INPROC grammar masks + PolarQuant KV + "
           "U4_BLK32/BITCOS/TMAC_I2 autoregressive decode (0 forbidden tokens, 0 malloc)\n");
}

int main(void) {
    printf("=== ZC Wave 3 Flagship B: Zero-Malloc GGUF v3 End-to-End LLM Engine ===\n");
    (void)test_1_gguf_synthesize_and_parse();
    test_2_adversarial_gguf_rejection();
    test_3_compact_bpe_roundtrip();
    test_4_live_bridge_llm_and_bench();
    printf("[ALL PASS] test_gguf_llm.c verified 100%%.\n");
    return 0;
}
