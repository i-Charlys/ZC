/*
 * 10_kkrieger_64kb_world.c — ZC 0.01% Ultra-Memory Engine Showcase
 *
 * A complete .kkrieger-style procedural 256x256 world running strictly inside
 * ONE static struct `ZcWorld64K` proven at compile time to fit in <= 64 KiB RAM:
 *
 *   _Static_assert(sizeof(ZcWorld64K) <= 65536u, ...);
 *
 * Strict Portability & Zero-Allocation Guarantees:
 *   - 0 malloc / calloc / realloc / free
 *   - 0 <stdlib.h>, 0 <math.h>, 0 POSIX-only headers, 0 __int128
 *   - Strict ISO C11 (-O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
 *     -Wstrict-prototypes) and ASan+UBSan (-fno-sanitize-recover=all) clean.
 *
 * Six Ultra-Memory Techniques Working Together Inside < 32 KiB Static RAM:
 *   1. Procedural 256x256 terrain (65,536 tiles, 0 B terrain RAM) + 2 KiB sparse deltas
 *   2. 1,024 bit-packed 5-byte entities (ZcPackedEntity5 = 5,120 B vs 16,384 B naive)
 *   3. 10,000-node LOUDS succinct scene tree (2,977 B payload vs 320,000 B pointer tree)
 *   4. 4,096 skewed entity-stat values in ZcFor64Array (~2.2 KiB vs 16,384 B u32[])
 *   5. 16 KiB Phase-Overlaid Scratchpad (union reused across Init / Physics / Raster / Bipolar)
 *   6. Catalytic borrow_dirty pass borrowing 100% of entities (5,120 B, 0 B clean RAM),
 *      verified bit-for-bit restored via memcmp == 0!
 */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../csrc/zcvid_ultra_mem.h"

/* ============================================================================
 * World Constants & Compile-Time Sizing
 * ============================================================================ */

#define ZC_WORLD_DIM          256u
#define ZC_WORLD_TILES        (ZC_WORLD_DIM * ZC_WORLD_DIM) /* 65,536 tiles */
#define ZC_WORLD_MAX_DELTAS   256u
#define ZC_WORLD_ENTITIES     1024u
#define ZC_WORLD_SCENE_NODES  10000u
#define ZC_WORLD_STAT_COUNT   4096u
#define ZC_WORLD_FOR64_BLOCKS 64u   /* 4096 / 64 */
#define ZC_WORLD_FOR64_WORDS  256u  /* 2,048 B bitstream capacity */
#define ZC_WORLD_SCRATCH_SIZE 16384u

/* Exact LOUDS sizing for 10,000 nodes: 2*10000 + 1 = 20,001 bits. */
#define ZC_LOUDS_10K_WORDS    313u  /* (20001 + 63) / 64 */
#define ZC_LOUDS_10K_SBS      40u   /* (20001 + 511) / 512 */

/* Tile biomes & features */
enum {
    ZC_BIOME_WATER    = 0,
    ZC_BIOME_SAND     = 1,
    ZC_BIOME_PLAINS   = 2,
    ZC_BIOME_FOREST   = 3,
    ZC_BIOME_MOUNTAIN = 4,
    ZC_BIOME_SNOW     = 5
};

enum {
    ZC_FEAT_NONE = 0,
    ZC_FEAT_TREE = 1,
    ZC_FEAT_ROCK = 2,
    ZC_FEAT_RUIN = 3,
    ZC_FEAT_ROAD = 4,
    ZC_FEAT_PIT  = 5
};

enum {
    ZC_DELTA_CHOP_TREE  = 1,
    ZC_DELTA_DIG_PIT    = 2,
    ZC_DELTA_BUILD_ROAD = 3,
    ZC_DELTA_PLANT_TREE = 4
};

typedef struct ZcTile {
    uint8_t height;
    uint8_t biome;
    uint8_t feature;
    uint8_t moisture;
} ZcTile;

/* Compact 8-byte sparse terrain delta: 256 slots = 2,048 B total. */
typedef struct ZcWorldDelta {
    uint16_t tile_idx;    /* y * 256 + x */
    uint8_t  op;
    uint8_t  new_height;
    uint8_t  new_biome;
    uint8_t  new_feature;
    uint16_t tick;
} ZcWorldDelta;

_Static_assert(sizeof(ZcWorldDelta) == 8u, "ZcWorldDelta must be strictly 8 bytes");

/* Entity bank union: strict-aliasing and bounds-safe view as packed structs or raw bytes. */
typedef union ZcEntityBank {
    ZcPackedEntity5 items[ZC_WORLD_ENTITIES];
    uint8_t         raw[ZC_WORLD_ENTITIES * 5u];
} ZcEntityBank;

_Static_assert(sizeof(ZcEntityBank) == 5120u, "1,024 packed entities must be strictly 5,120 bytes");

/* Phase-Overlaid 16 KiB Scratchpad:
 * Non-overlapping execution phases reuse the EXACT same 16,384 bytes! */
typedef struct ZcPhysicsScratch {
    uint16_t cell_head[256];              /* 512 B: 16x16 coarse spatial grid */
    uint16_t entity_next[ZC_WORLD_ENTITIES]; /* 2,048 B: intrusive grid chains */
    int16_t  vel_x[ZC_WORLD_ENTITIES];    /* 2,048 B: signed Q8.4 velocity x */
    int16_t  vel_y[ZC_WORLD_ENTITIES];    /* 2,048 B: signed Q8.4 velocity y */
    uint32_t pair_hits[ZC_WORLD_ENTITIES]; /* 4,096 B: proximity pair counts */
} ZcPhysicsScratch;

typedef struct ZcRasterScratch {
    uint8_t framebuffer[128u * 128u];     /* 16,384 B: 128x128 viewport raster */
} ZcRasterScratch;

/* Properly typed phase-overlay workspaces (zero uint8_t* -> T* casts: strict-aliasing safe). */
typedef struct ZcLoudsSubScratch {
    uint32_t degrees[1024];               /* 4,096 B */
    uint64_t bits[33];                    /*   264 B */
    uint32_t sb[5];                       /*    20 B */
    uint8_t  blk[33];                     /*    33 B */
} ZcLoudsSubScratch;

typedef struct ZcCatDagScratch {
    uint8_t  entity_snap[ZC_WORLD_ENTITIES * 5u]; /* 5,120 B */
    uint32_t edge_src[256];                       /* 1,024 B */
    uint32_t edge_dst[256];                       /* 1,024 B */
    uint8_t  edge_w[256];                         /*   256 B */
    uint8_t  ref_dp[1024];                        /* 1,024 B */
} ZcCatDagScratch;

typedef struct ZcCatFoldScratch {
    uint8_t  entity_snap[ZC_WORLD_ENTITIES * 5u]; /*  5,120 B */
    uint64_t events[1280];                        /* 10,240 B (total 15,360 B <= 16 KiB) */
} ZcCatFoldScratch;

typedef struct ZcSchorrWaiteScratch {
    int32_t left[256];                    /* 1,024 B */
    int32_t right[256];                   /* 1,024 B */
    int64_t val[256];                     /* 2,048 B */
    uint8_t tag[256];                     /*   256 B */
} ZcSchorrWaiteScratch;

typedef union ZcPhaseScratch16K {
    uint32_t             init_stats_u32[ZC_WORLD_STAT_COUNT]; /* Phase 0: 16,384 B */
    ZcLoudsSubScratch    louds_sub;                           /* Phase 0b: 4,424 B */
    ZcPhysicsScratch     physics;                             /* Phase 1: 10,752 B */
    ZcRasterScratch      raster;                              /* Phase 2: 16,384 B */
    ZcCatDagScratch      cat_dag;                             /* Phase 3a: 8,448 B */
    ZcCatFoldScratch     cat_fold;                            /* Phase 3b: 15,360 B */
    ZcSchorrWaiteScratch sw_tree;                             /* Phase 3c: 4,352 B */
    uint8_t              bipolar_mem[ZC_WORLD_SCRATCH_SIZE];  /* Phase 3d: 16,384 B */
} ZcPhaseScratch16K;

_Static_assert(sizeof(ZcPhaseScratch16K) == ZC_WORLD_SCRATCH_SIZE,
               "Phase scratchpad union must be strictly 16 KiB");

/* ============================================================================
 * THE ENTIRE PROCEDURAL WORLD IN ONE STATIC <= 64 KiB STRUCT
 * ============================================================================ */

typedef struct ZcWorld64K {
    /* Control metadata (16 B) */
    uint32_t world_seed;
    uint32_t sim_tick;
    uint16_t delta_count;
    uint16_t entity_count;
    uint32_t scene_node_count;

    /* 1. Sparse terrain deltas (2,048 B vs 262,144 B naive 256x256 terrain) */
    ZcWorldDelta deltas[ZC_WORLD_MAX_DELTAS];

    /* 2. 1,024 5-byte bit-packed entities (5,120 B vs 16,384 B naive) */
    ZcEntityBank entities;

    /* 3. 10,000-node LOUDS succinct scene tree (2,977 B payload vs 320,000 B naive) */
    ZcLoudsTree scene_tree;
    uint64_t    louds_bits[ZC_LOUDS_10K_WORDS];
    uint32_t    louds_sb[ZC_LOUDS_10K_SBS];
    uint8_t     louds_blk[ZC_LOUDS_10K_WORDS];

    /* 4. 4,096 skewed entity stats in ZcFor64Array (2,560 B storage vs 16,384 B naive) */
    ZcFor64Array     entity_stats;
    ZcFor64BlockMeta for64_blocks[ZC_WORLD_FOR64_BLOCKS];
    uint64_t         for64_bitstream[ZC_WORLD_FOR64_WORDS];

    /* 5. 16 KiB Phase-Overlaid Scratchpad (reused across Init/Physics/Raster/Bipolar) */
    ZcPhaseScratch16K scratch;
} ZcWorld64K;

_Static_assert(sizeof(ZcWorld64K) <= 65536u,
               "Entire procedural world must fit in <= 64 KiB RAM!");

/* Single static world instance: 0 heap allocations, minimal stack. */
static ZcWorld64K g_world;

/* Helper that keeps assertions active even if built with -DNDEBUG. */
static bool zc_check(bool cond, const char *what) {
    assert(cond);
    if (!cond) {
        fprintf(stderr, "CHECK FAILED: %s\n", what);
        return false;
    }
    return true;
}

/* ============================================================================
 * 1. Procedural 256x256 Terrain Recipe (0 Bytes Stored, Pure Integer Math)
 * ============================================================================ */

static uint32_t zc_mix32(uint32_t h) {
    h ^= h >> 16u;
    h *= 0x7FEB352Du;
    h ^= h >> 15u;
    h *= 0x846CA68Bu;
    h ^= h >> 16u;
    return h;
}

static uint32_t zc_hash2d(uint32_t seed, uint32_t gx, uint32_t gy) {
    uint32_t h = seed ^ (gx * 0x9E3779B1u) ^ (gy * 0x85EBCA77u);
    return zc_mix32(h);
}

/* Pure integer bilinear value noise in [0..255] with grid cell size (1 << shift). */
static uint32_t zc_value_noise_2d(uint32_t seed, uint32_t x, uint32_t y, uint32_t shift) {
    uint32_t gx = x >> shift;
    uint32_t gy = y >> shift;
    uint32_t mask = (1u << shift) - 1u;
    uint32_t fx = ((x & mask) << 8u) >> shift; /* 0..255 */
    uint32_t fy = ((y & mask) << 8u) >> shift; /* 0..255 */

    uint32_t v00 = zc_hash2d(seed, gx,      gy)      & 0xFFu;
    uint32_t v10 = zc_hash2d(seed, gx + 1u, gy)      & 0xFFu;
    uint32_t v01 = zc_hash2d(seed, gx,      gy + 1u) & 0xFFu;
    uint32_t v11 = zc_hash2d(seed, gx + 1u, gy + 1u) & 0xFFu;

    uint32_t top = (v00 * (256u - fx) + v10 * fx) >> 8u;
    uint32_t bot = (v01 * (256u - fx) + v11 * fx) >> 8u;
    return (top * (256u - fy) + bot * fy) >> 8u;
}

/* Compute any of the 65,536 terrain tiles on the fly in 0 bytes of tile RAM. */
static ZcTile zc_procedural_tile(uint32_t seed, uint8_t x, uint8_t y) {
    uint32_t n_coarse = zc_value_noise_2d(seed,           (uint32_t)x, (uint32_t)y, 5u);
    uint32_t n_mid    = zc_value_noise_2d(seed ^ 0x1357u, (uint32_t)x, (uint32_t)y, 3u);
    uint32_t n_fine   = zc_value_noise_2d(seed ^ 0x2468u, (uint32_t)x, (uint32_t)y, 1u);
    uint32_t moist    = zc_value_noise_2d(seed ^ 0x9999u, (uint32_t)x, (uint32_t)y, 4u);

    uint32_t h = (n_coarse * 4u + n_mid * 3u + n_fine) >> 3u;
    uint32_t roll = zc_hash2d(seed ^ 0xBEEFu, (uint32_t)x, (uint32_t)y) & 0xFFu;

    ZcTile t;
    t.height = (uint8_t)h;
    t.moisture = (uint8_t)moist;
    t.feature = ZC_FEAT_NONE;

    if (h < 56u) {
        t.biome = ZC_BIOME_WATER;
    } else if (h < 72u) {
        t.biome = ZC_BIOME_SAND;
    } else if (h < 168u) {
        if (moist >= 120u) {
            t.biome = ZC_BIOME_FOREST;
            if (roll < 150u) {
                t.feature = ZC_FEAT_TREE;
            }
        } else {
            t.biome = ZC_BIOME_PLAINS;
            if (roll < 24u) {
                t.feature = ZC_FEAT_TREE;
            } else if (roll == 250u) {
                t.feature = ZC_FEAT_RUIN;
            }
        }
    } else if (h < 216u) {
        t.biome = ZC_BIOME_MOUNTAIN;
        if (roll < 80u) {
            t.feature = ZC_FEAT_ROCK;
        }
    } else {
        t.biome = ZC_BIOME_SNOW;
    }
    return t;
}

static bool zc_world_apply_delta(ZcWorld64K *w, uint8_t x, uint8_t y, uint8_t op,
                                 uint8_t new_h, uint8_t new_biome, uint8_t new_feat) {
    uint16_t idx = (uint16_t)(((uint16_t)y << 8u) | (uint16_t)x);
    for (uint16_t i = 0u; i < w->delta_count; ++i) {
        if (w->deltas[i].tile_idx == idx) {
            w->deltas[i].op = op;
            w->deltas[i].new_height = new_h;
            w->deltas[i].new_biome = new_biome;
            w->deltas[i].new_feature = new_feat;
            w->deltas[i].tick = (uint16_t)(w->sim_tick & 0xFFFFu);
            return true;
        }
    }
    if (w->delta_count >= ZC_WORLD_MAX_DELTAS) {
        return false;
    }
    ZcWorldDelta *d = &w->deltas[w->delta_count++];
    d->tile_idx = idx;
    d->op = op;
    d->new_height = new_h;
    d->new_biome = new_biome;
    d->new_feature = new_feat;
    d->tick = (uint16_t)(w->sim_tick & 0xFFFFu);
    return true;
}

static ZcTile zc_world_sample_tile(const ZcWorld64K *w, uint8_t x, uint8_t y) {
    ZcTile t = zc_procedural_tile(w->world_seed, x, y);
    uint16_t idx = (uint16_t)(((uint16_t)y << 8u) | (uint16_t)x);
    for (uint16_t i = 0u; i < w->delta_count; ++i) {
        if (w->deltas[i].tile_idx == idx) {
            t.height = w->deltas[i].new_height;
            t.biome = w->deltas[i].new_biome;
            t.feature = w->deltas[i].new_feature;
            break;
        }
    }
    return t;
}

/* ============================================================================
 * 2. Streaming 10,000-Node LOUDS Scene Tree Builder (0 B Temp Degree Array!)
 * ============================================================================ */

/* Deterministic BFS degree rule for a 10,000-node world scene hierarchy:
 *   root (0) -> 16 sectors -> 256 chunks -> buildings -> rooms -> props.
 * Stateful cursor tracks `assigned` edges so sum(degrees) == n_nodes - 1
 * and BFS frontier never empties before the final node. */
static uint32_t zc_scene_next_degree(uint32_t u, uint32_t n_nodes, uint32_t *assigned) {
    uint32_t rem = (n_nodes - 1u) - *assigned;
    if (rem == 0u) {
        return 0u;
    }
    uint32_t want;
    if (u == 0u) {
        want = 16u;
    } else if (u <= 16u) {
        want = 16u;
    } else if ((u % 7u) == 0u) {
        want = 0u; /* leaf prop */
    } else {
        want = 1u + (zc_mix32(u * 0x9E3779B1u + 0x517CC1B7u) % 4u);
    }
    /* Never let BFS frontier drop to 0 while remaining nodes exist. */
    if ((u + 1u) < n_nodes && (1u + *assigned + want) < (u + 2u)) {
        want = (u + 2u) - (1u + *assigned);
    }
    if (want > rem) {
        want = rem;
    }
    *assigned += want;
    return want;
}

/* Stream-build a 10,000-node ZcLoudsTree directly into caller buffers using
 * 0 bytes of temporary degree storage (identical encoding to zc_louds_build_from_degrees). */
static bool zc_world_build_louds_10k(ZcWorld64K *w) {
    const size_t n_nodes = ZC_WORLD_SCENE_NODES;
    const size_t n_bits  = 2u * n_nodes + 1u;
    const size_t n_words = zc_louds_bits_words(n_nodes);
    const size_t n_sb    = zc_louds_superblock_count(n_nodes);

    if (n_words != ZC_LOUDS_10K_WORDS || n_sb != ZC_LOUDS_10K_SBS) {
        return false;
    }

    memset(w->louds_bits, 0, sizeof(w->louds_bits));
    /* Super-root: '1', '0' at bit positions 0 and 1. */
    w->louds_bits[0] |= 1ULL;
    size_t bit_pos = 2u;

    uint32_t assigned = 0u;
    for (uint32_t u = 0u; u < ZC_WORLD_SCENE_NODES; ++u) {
        uint32_t deg = zc_scene_next_degree(u, ZC_WORLD_SCENE_NODES, &assigned);
        for (uint32_t c = 0u; c < deg; ++c) {
            w->louds_bits[bit_pos >> 6u] |= (1ULL << (bit_pos & 63u));
            bit_pos += 1u;
        }
        /* Terminating '0' bit is already 0 from memset; advance past it. */
        bit_pos += 1u;
    }

    if (assigned != (ZC_WORLD_SCENE_NODES - 1u) || bit_pos != n_bits) {
        return false;
    }

    uint32_t running_ones = 0u;
    for (size_t wi = 0u; wi < n_words; ++wi) {
        if ((wi & 7u) == 0u) {
            w->louds_sb[wi >> 3u] = running_ones;
        }
        uint32_t pc = zc_umem_popcount64(w->louds_bits[wi]);
        w->louds_blk[wi] = (uint8_t)pc;
        running_ones += pc;
    }

    if (running_ones != ZC_WORLD_SCENE_NODES) {
        return false;
    }

    w->scene_tree.bits          = w->louds_bits;
    w->scene_tree.superblocks   = w->louds_sb;
    w->scene_tree.blocks        = w->louds_blk;
    w->scene_tree.n_nodes       = n_nodes;
    w->scene_tree.n_bits        = n_bits;
    w->scene_tree.n_words       = n_words;
    w->scene_tree.n_superblocks = n_sb;
    w->scene_node_count         = ZC_WORLD_SCENE_NODES;
    return true;
}

/* Exhaustively verify ALL 10,000 nodes' degree, first_child, and parent
 * directly on the compressed LOUDS bitstream without decompressing! */
static bool zc_world_verify_louds_10k(const ZcWorld64K *w, uint64_t *out_checksum) {
    uint32_t assigned = 0u;
    uint32_t next_child_id = 1u;
    uint64_t h = 1469598103934665603ULL;

    if (!zc_check(zc_louds_parent(&w->scene_tree, 0u) == ZC_LOUDS_NONE,
                  "LOUDS root parent == NONE")) {
        return false;
    }

    for (uint32_t u = 0u; u < ZC_WORLD_SCENE_NODES; ++u) {
        uint32_t exp_deg = zc_scene_next_degree(u, ZC_WORLD_SCENE_NODES, &assigned);
        uint32_t got_deg = zc_louds_degree(&w->scene_tree, u);
        if (!zc_check(got_deg == exp_deg, "LOUDS degree exact match")) {
            return false;
        }
        int32_t got_fc = zc_louds_first_child(&w->scene_tree, u);
        if (exp_deg == 0u) {
            if (!zc_check(got_fc == ZC_LOUDS_NONE, "LOUDS leaf first_child == NONE")) {
                return false;
            }
        } else {
            if (!zc_check(got_fc == (int32_t)next_child_id,
                          "LOUDS first_child exact match")) {
                return false;
            }
            for (uint32_t c = 0u; c < exp_deg; ++c) {
                uint32_t cid = next_child_id + c;
                int32_t got_parent = zc_louds_parent(&w->scene_tree, cid);
                if (!zc_check(got_parent == (int32_t)u, "LOUDS parent exact match")) {
                    return false;
                }
                h = (h ^ (uint64_t)cid ^ ((uint64_t)u << 16u)) * 1099511628211ULL;
            }
            next_child_id += exp_deg;
        }
    }

    if (!zc_check(next_child_id == ZC_WORLD_SCENE_NODES,
                  "LOUDS total children discovered == 10,000")) {
        return false;
    }
    *out_checksum = h;
    return true;
}

/* Cross-check zc_louds_build_from_degrees() from zcvid_ultra_mem.h on a 1,024-node
 * sub-tree built inside the 16 KiB phase-overlaid scratchpad (0 heap, 0 pointer casts). */
static bool zc_world_crosscheck_louds_builder(ZcWorld64K *w) {
    enum { SUB_N = 1024u };
    ZcLoudsSubScratch *ls = &w->scratch.louds_sub;

    uint32_t assigned = 0u;
    for (uint32_t u = 0u; u < SUB_N; ++u) {
        ls->degrees[u] = zc_scene_next_degree(u, SUB_N, &assigned);
    }

    ZcLoudsTree sub = zc_louds_empty();
    if (!zc_check(zc_louds_build_from_degrees(&sub, ls->degrees, SUB_N,
                                              ls->bits, ls->sb, ls->blk),
                  "zc_louds_build_from_degrees(1024)")) {
        return false;
    }

    /* Verify parent/first_child across all 1,024 nodes. */
    uint32_t next_c = 1u;
    for (uint32_t u = 0u; u < SUB_N; ++u) {
        uint32_t d = ls->degrees[u];
        if (!zc_check(zc_louds_degree(&sub, u) == d, "sub LOUDS degree")) {
            return false;
        }
        if (d > 0u) {
            if (!zc_check(zc_louds_first_child(&sub, u) == (int32_t)next_c,
                          "sub LOUDS first_child")) {
                return false;
            }
            if (!zc_check(zc_louds_parent(&sub, next_c) == (int32_t)u,
                          "sub LOUDS parent")) {
                return false;
            }
            next_c += d;
        }
    }
    return zc_check(next_c == SUB_N, "sub LOUDS node count == 1024");
}

/* ============================================================================
 * 3. Phase 0 (Init): Entities + Sparse Deltas + 4,096 Skewed FOR64 Stats
 * ============================================================================ */

static bool zc_world_init(ZcWorld64K *w, uint32_t seed) {
    memset(w, 0, sizeof(*w));
    w->world_seed = seed;
    w->sim_tick = 1u;

    /* A. Build 10,000-node LOUDS scene tree (0 B temp storage) + crosscheck builder. */
    if (!zc_check(zc_world_build_louds_10k(w), "build 10,000-node LOUDS scene tree")) {
        return false;
    }
    if (!zc_check(zc_world_crosscheck_louds_builder(w), "crosscheck zc_louds_build_from_degrees")) {
        return false;
    }

    /* B. Populate 1,024 bit-packed 5-byte entities & verify exact round-trip. */
    w->entity_count = ZC_WORLD_ENTITIES;
    for (uint32_t i = 0u; i < ZC_WORLD_ENTITIES; ++i) {
        uint32_t r = zc_mix32(seed ^ (i * 0x45D9F3Bu + 17u));
        ZcEntityFields f;
        f.alive = (uint8_t)((i % 19u) == 0u ? 0u : 1u);
        f.team  = (uint8_t)(i & 3u);
        f.hp    = (uint16_t)(100u + (r % 900u));
        f.state = (uint8_t)((r >> 12u) & 7u);
        f.x     = zc_q8_4_from_parts((uint8_t)((r >> 16u) & 0xFFu), (uint8_t)(r & 0x0Fu));
        f.y     = zc_q8_4_from_parts((uint8_t)((r >> 24u) & 0xFFu), (uint8_t)((r >> 4u) & 0x0Fu));

        w->entities.items[i] = zc_entity5_pack(f);
        ZcEntityFields u = zc_entity5_unpack(w->entities.items[i]);
        if (!zc_check(u.alive == f.alive && u.team == f.team && u.hp == f.hp &&
                      u.state == f.state && u.x.raw == f.x.raw && u.y.raw == f.y.raw,
                      "ZcPackedEntity5 round-trip")) {
            return false;
        }
    }

    /* C. Apply 42 sparse player edits (chopping trees, digging pits, building roads)
     *    inside the 128x128 viewport [64..191] x [64..191]. */
    uint32_t applied = 0u;
    for (uint32_t scan = 0u; scan < 4096u && applied < 42u; ++scan) {
        uint8_t tx = (uint8_t)(64u + ((scan * 37u + 11u) & 127u));
        uint8_t ty = (uint8_t)(64u + ((scan * 73u + 29u) & 127u));
        ZcTile base = zc_procedural_tile(w->world_seed, tx, ty);
        if (applied < 20u && base.feature == ZC_FEAT_TREE) {
            if (!zc_check(zc_world_apply_delta(w, tx, ty, ZC_DELTA_CHOP_TREE,
                                               base.height, ZC_BIOME_PLAINS, ZC_FEAT_NONE),
                          "apply chop-tree delta")) {
                return false;
            }
            applied += 1u;
        } else if (applied >= 20u && applied < 32u && base.biome != ZC_BIOME_WATER) {
            uint8_t dug_h = (base.height > 12u) ? (uint8_t)(base.height - 12u) : 0u;
            if (!zc_check(zc_world_apply_delta(w, tx, ty, ZC_DELTA_DIG_PIT,
                                               dug_h, base.biome, ZC_FEAT_PIT),
                          "apply dig-pit delta")) {
                return false;
            }
            applied += 1u;
        } else if (applied >= 32u && base.biome != ZC_BIOME_WATER) {
            if (!zc_check(zc_world_apply_delta(w, tx, ty, ZC_DELTA_BUILD_ROAD,
                                               base.height, ZC_BIOME_PLAINS, ZC_FEAT_ROAD),
                          "apply build-road delta")) {
                return false;
            }
            applied += 1u;
        }
    }
    if (!zc_check(w->delta_count == 42u, "42 sparse terrain deltas recorded")) {
        return false;
    }

    /* D. Phase 0 Scratchpad: generate 4,096 skewed entity stats into the 16 KiB
     *    scratchpad, pack into ZcFor64Array, and verify 100% O(1) random reads! */
    for (uint32_t b = 0u; b < ZC_WORLD_FOR64_BLOCKS; ++b) {
        uint32_t base_val = 120u + b * 16u;
        for (uint32_t j = 0u; j < 64u; ++j) {
            uint32_t idx = b * 64u + j;
            uint32_t v = base_val + ((idx * 5u + b) & 7u); /* 3-bit deltas (0..7) */
            /* Inject 2 boss/elite outlier blocks (blocks 17 and 53): isolated! */
            if ((b == 17u || b == 53u) && (j == 7u || j == 41u)) {
                v = base_val + 45000u + j * 137u; /* requires 16 bits only in these 2 blocks */
            }
            w->scratch.init_stats_u32[idx] = v;
        }
    }

    if (!zc_check(zc_for64_build(&w->entity_stats,
                                 w->scratch.init_stats_u32,
                                 ZC_WORLD_STAT_COUNT,
                                 w->for64_blocks,
                                 w->for64_bitstream,
                                 ZC_WORLD_FOR64_WORDS),
                  "zc_for64_build(4096)")) {
        return false;
    }

    /* Verify every single one of the 4,096 values via O(1) random read without decompressing. */
    for (uint32_t i = 0u; i < ZC_WORLD_STAT_COUNT; ++i) {
        if (!zc_check(zc_for64_get(&w->entity_stats, i) == w->scratch.init_stats_u32[i],
                      "zc_for64_get exact match")) {
            return false;
        }
    }
    /* Verify outlier isolation: normal block 0 uses 3 bits, boss block 17 uses 16 bits. */
    if (!zc_check(zc_for64_meta_bit_width(w->for64_blocks[0]) == 3u &&
                  zc_for64_meta_bit_width(w->for64_blocks[17]) == 16u &&
                  zc_for64_meta_bit_width(w->for64_blocks[18]) == 3u,
                  "FOR64 outlier isolation")) {
        return false;
    }
    return true;
}

/* ============================================================================
 * 4. Phase 1: Physics & Spatial Hash Grid (Reuses 16 KiB Scratchpad)
 * ============================================================================ */

static uint64_t zc_world_phase1_physics(ZcWorld64K *w, uint32_t *out_pairs) {
    ZcPhysicsScratch *ph = &w->scratch.physics;
    for (uint32_t c = 0u; c < 256u; ++c) {
        ph->cell_head[c] = 0xFFFFu;
    }

    /* Step all 1,024 packed entities using Q8.4 fixed-point math and insert into 16x16 grid. */
    for (uint32_t i = 0u; i < ZC_WORLD_ENTITIES; ++i) {
        ZcEntityFields f = zc_entity5_unpack(w->entities.items[i]);
        uint32_t stat = zc_for64_get(&w->entity_stats, i * 4u); /* O(1) compressed read */
        int16_t vx = (int16_t)((int32_t)(zc_mix32(i + w->sim_tick) % 17u) - 8);
        int16_t vy = (int16_t)((int32_t)(zc_mix32(i * 3u + stat) % 17u) - 8);
        ph->vel_x[i] = vx;
        ph->vel_y[i] = vy;
        ph->pair_hits[i] = 0u;

        if (f.alive != 0u) {
            if (vx >= 0) {
                f.x = zc_q8_4_add(f.x, zc_q8_4_from_raw((uint16_t)vx));
            } else {
                f.x = zc_q8_4_sub(f.x, zc_q8_4_from_raw((uint16_t)(-vx)));
            }
            if (vy >= 0) {
                f.y = zc_q8_4_add(f.y, zc_q8_4_from_raw((uint16_t)vy));
            } else {
                f.y = zc_q8_4_sub(f.y, zc_q8_4_from_raw((uint16_t)(-vy)));
            }

            /* Apply terrain hazard (water slows/chills; road heals slightly). */
            ZcTile tile = zc_world_sample_tile(w, zc_q8_4_int_part(f.x), zc_q8_4_int_part(f.y));
            if (tile.biome == ZC_BIOME_WATER && f.hp > 1u) {
                f.hp = (uint16_t)(f.hp - 1u);
            } else if (tile.feature == ZC_FEAT_ROAD && f.hp < 1023u) {
                f.hp = (uint16_t)(f.hp + 1u);
            }
            w->entities.items[i] = zc_entity5_pack(f);
        }

        uint32_t cx = (uint32_t)(zc_q8_4_int_part(f.x) >> 4u); /* 0..15 */
        uint32_t cy = (uint32_t)(zc_q8_4_int_part(f.y) >> 4u); /* 0..15 */
        uint32_t cell = (cy << 4u) | cx;
        ph->entity_next[i] = ph->cell_head[cell];
        ph->cell_head[cell] = (uint16_t)i;
    }

    /* Count intra-cell entity proximity interactions. */
    uint32_t total_pairs = 0u;
    uint64_t hash = 1469598103934665603ULL;
    for (uint32_t c = 0u; c < 256u; ++c) {
        uint16_t a = ph->cell_head[c];
        while (a != 0xFFFFu) {
            uint16_t b = ph->entity_next[a];
            while (b != 0xFFFFu) {
                ph->pair_hits[a] += 1u;
                ph->pair_hits[b] += 1u;
                total_pairs += 1u;
                b = ph->entity_next[b];
            }
            hash = (hash ^ (uint64_t)ph->pair_hits[a] ^ ((uint64_t)a << 16u)) * 1099511628211ULL;
            a = ph->entity_next[a];
        }
    }
    w->sim_tick += 1u;
    *out_pairs = total_pairs;
    return hash;
}

/* ============================================================================
 * 5. Phase 2: Procedural 128x128 Tile Rasterizer (Overwrites Same 16 KiB!)
 * ============================================================================ */

static uint64_t zc_world_phase2_rasterize(ZcWorld64K *w, uint32_t *out_delta_pixels) {
    uint8_t *fb = w->scratch.raster.framebuffer;
    uint64_t hash = 1469598103934665603ULL;
    uint32_t delta_hits = 0u;

    for (uint32_t vy = 0u; vy < 128u; ++vy) {
        uint8_t wy = (uint8_t)(64u + vy);
        for (uint32_t vx = 0u; vx < 128u; ++vx) {
            uint8_t wx = (uint8_t)(64u + vx);
            ZcTile base = zc_procedural_tile(w->world_seed, wx, wy);
            ZcTile cur  = zc_world_sample_tile(w, wx, wy);
            if (base.height != cur.height || base.biome != cur.biome || base.feature != cur.feature) {
                delta_hits += 1u;
            }
            /* Pack shade(4b) | biome(3b) | feature_bit(1b) into 1 byte per tile. */
            uint8_t px = (uint8_t)(((cur.height >> 4u) << 4u)
                                 | ((cur.biome & 7u) << 1u)
                                 | (cur.feature != ZC_FEAT_NONE ? 1u : 0u));
            fb[vy * 128u + vx] = px;
            hash = (hash ^ (uint64_t)px) * 1099511628211ULL;
        }
    }

    *out_delta_pixels = delta_hits;
    return hash;
}

/* ============================================================================
 * 6. Phase 3: Catalytic borrow_dirty (0 Free Bytes) + Bipolar Arena [ A >>> <<< B ]
 * ============================================================================ */

static bool zc_world_phase3_catalytic_and_bipolar(
    ZcWorld64K *w,
    uint8_t  *out_dag_paths,
    uint64_t *out_prefix_fold,
    int64_t  *out_sw_sum)
{
    /* ---- Phase 3a: Catalytic GF(256) DAG inside dirty entities[0..1024) ---- */
    enum { DAG_NODES = 1024u, DAG_EDGES = 256u };
    ZcCatDagScratch *dg = &w->scratch.cat_dag;
    memcpy(dg->entity_snap, w->entities.raw, sizeof(w->entities.raw));

    /* Deterministic topologically sorted DAG (non-decreasing edge_dst, u < v). */
    for (uint32_t e = 0u; e < DAG_EDGES; ++e) {
        uint32_t v = 4u + e * 4u - 1u; /* 3, 7, 11, ..., 1023 */
        uint32_t u = (e == 0u) ? 0u : ((e >= 3u) ? (v - 4u * (1u + (e % 3u))) : 0u);
        if (u >= v) {
            u = 0u;
        }
        dg->edge_src[e] = u;
        dg->edge_dst[e] = v;
        dg->edge_w[e]   = (uint8_t)(1u + ((e * 37u + 13u) % 251u));
    }

    /* Clean reference DP to cross-verify catalytic GF(256) path count. */
    memset(dg->ref_dp, 0, DAG_NODES);
    dg->ref_dp[0] = 1u;
    for (uint32_t e = 0u; e < DAG_EDGES; ++e) {
        uint8_t prod = zc_cat_gf256_mul(dg->ref_dp[dg->edge_src[e]], dg->edge_w[e]);
        dg->ref_dp[dg->edge_dst[e]] = (uint8_t)(dg->ref_dp[dg->edge_dst[e]] ^ prod);
    }
    uint8_t expected_dag = dg->ref_dp[DAG_NODES - 1u];

    /* Borrow ALREADY-FULL w->entities.raw with 0 clean bytes allocated! */
    ZcCatalyticBorrow cat = zc_cat_borrow_dirty(w->entities.raw, sizeof(w->entities.raw));
    uint8_t cat_dag = 0u;
    if (!zc_check(zc_cat_dag_reach_gf256(&cat, DAG_NODES, dg->edge_src, dg->edge_dst,
                                         dg->edge_w, DAG_EDGES, 0u, DAG_NODES - 1u, &cat_dag),
                  "zc_cat_dag_reach_gf256 on dirty entities")) {
        return false;
    }
    if (!zc_check(cat_dag == expected_dag, "catalytic DAG matches clean GF(256) DP")) {
        return false;
    }
    if (!zc_check(memcmp(w->entities.raw, dg->entity_snap, sizeof(w->entities.raw)) == 0,
                  "entities 100% restored after catalytic DAG (memcmp == 0)")) {
        return false;
    }

    /* ---- Phase 3b: Catalytic Prefix-Fold borrowing ALL 5,120 bytes (640 x u64 lanes!) ---- */
    enum { FOLD_LANES = 640u, FOLD_EVENTS = 1280u }; /* 640 * 8 == 5,120 B = 100% of entities! */
    ZcCatFoldScratch *fs = &w->scratch.cat_fold;
    memcpy(fs->entity_snap, w->entities.raw, sizeof(w->entities.raw));
    for (uint32_t i = 0u; i < FOLD_EVENTS; ++i) {
        fs->events[i] = ((uint64_t)zc_mix32(w->world_seed ^ i) << 32u)
                      | (uint64_t)zc_mix32(i * 0x9E3779B1u + 0x12345u);
    }

    uint64_t cat_fold = 0u;
    if (!zc_check(zc_cat_prefix_fold_dirty(&cat, FOLD_LANES, fs->events, FOLD_EVENTS, &cat_fold),
                  "zc_cat_prefix_fold_dirty over all 5,120 dirty entity bytes")) {
        return false;
    }

    /* Exact independent O(1)-RAM reference fold across the 640 lanes. */
    uint64_t ref_fold = 0u;
    for (uint32_t lane = 0u; lane < FOLD_LANES; ++lane) {
        uint64_t running = 0u;
        for (uint32_t idx = lane; idx < FOLD_EVENTS; idx += FOLD_LANES) {
            running += fs->events[idx];
            ref_fold += running;
        }
    }
    if (!zc_check(cat_fold == ref_fold, "catalytic prefix-fold matches exact reference")) {
        return false;
    }
    if (!zc_check(memcmp(w->entities.raw, fs->entity_snap, sizeof(w->entities.raw)) == 0,
                  "entities 100% restored after 640-lane catalytic fold (memcmp == 0)")) {
        return false;
    }

    /* ---- Phase 3c: Zero-Stack Schorr-Waite Tree Traversal (0 B recursion stack) ---- */
    enum { SW_N = 256u };
    ZcSchorrWaiteScratch *sw = &w->scratch.sw_tree;
    int64_t exp_sw_sum = 0;
    for (uint32_t i = 0u; i < SW_N; ++i) {
        uint32_t lc = 2u * i + 1u;
        uint32_t rc = 2u * i + 2u;
        sw->left[i]  = (lc < SW_N) ? (int32_t)lc : ZC_SW_NONE;
        sw->right[i] = (rc < SW_N) ? (int32_t)rc : ZC_SW_NONE;
        sw->val[i]   = (int64_t)(i + 1u) * 3;
        sw->tag[i]   = 0u;
        exp_sw_sum  += sw->val[i];
    }
    int64_t got_sw_sum = zc_schorr_waite_tree_sum(sw->left, sw->right, sw->val, sw->tag, SW_N, 0);
    if (!zc_check(got_sw_sum == exp_sw_sum, "Schorr-Waite 0-stack sum exact match")) {
        return false;
    }
    for (uint32_t i = 0u; i < SW_N; ++i) {
        uint32_t lc = 2u * i + 1u;
        uint32_t rc = 2u * i + 2u;
        int32_t el = (lc < SW_N) ? (int32_t)lc : ZC_SW_NONE;
        int32_t er = (rc < SW_N) ? (int32_t)rc : ZC_SW_NONE;
        if (!zc_check(sw->left[i] == el && sw->right[i] == er && sw->tag[i] == 0u,
                      "Schorr-Waite links & tags restored")) {
            return false;
        }
    }

    /* ---- Phase 3d: Bipolar Opposing Arena [ A >>>   <<< B ] on exact same 16 KiB ---- */
    ZcBipolarArena arena = zc_bipolar_empty();
    if (!zc_check(zc_bipolar_init(&arena, w->scratch.bipolar_mem, ZC_WORLD_SCRATCH_SIZE),
                  "init Phase 3d Bipolar Arena")) {
        return false;
    }
    /* Allocate entity backup from LEFT (5,120 B) and packet staging from RIGHT (8,192 B). */
    uint8_t *left_a  = zc_bipolar_alloc_left(&arena, sizeof(w->entities.raw), 8u);
    uint8_t *right_b = zc_bipolar_alloc_right(&arena, 8192u, 16u);
    uint8_t *left_c  = zc_bipolar_alloc_left(&arena, 2048u, 8u);
    if (!zc_check(left_a != NULL && right_b != NULL && left_c != NULL,
                  "bipolar opposing allocations [ A >>> <<< B ]")) {
        return false;
    }
    /* Prove strict disjointness & overflow rejection (only 1,024 B left in the middle). */
    if (!zc_check(arena.left_used + arena.right_used <= arena.cap &&
                  zc_bipolar_free_bytes(&arena) == 1024u &&
                  zc_bipolar_alloc_left(&arena, 1025u, 1u) == NULL &&
                  zc_bipolar_alloc_right(&arena, 1025u, 1u) == NULL,
                  "bipolar strict disjointness & boundary guard")) {
        return false;
    }
    /* Pure byte-level strict-aliasing-safe writes on both opposing ends. */
    memcpy(left_a, w->entities.raw, sizeof(w->entities.raw));
    zc_umem_store_le64(left_c, cat_fold);
    zc_umem_store_le64(right_b, (uint64_t)got_sw_sum);
    if (!zc_check(memcmp(left_a, w->entities.raw, sizeof(w->entities.raw)) == 0 &&
                  zc_umem_load_le64(left_c) == cat_fold &&
                  zc_umem_load_le64(right_b) == (uint64_t)got_sw_sum,
                  "bipolar opposing ends zero-clobber verification")) {
        return false;
    }
    zc_bipolar_reset_right(&arena);
    if (!zc_check(zc_bipolar_free_bytes(&arena) == (ZC_WORLD_SCRATCH_SIZE - arena.left_used),
                  "bipolar independent right reset preserves left")) {
        return false;
    }
    zc_bipolar_reset_all(&arena);
    if (!zc_check(zc_bipolar_free_bytes(&arena) == ZC_WORLD_SCRATCH_SIZE,
                  "bipolar full reset restores 16 KiB")) {
        return false;
    }

    *out_dag_paths = cat_dag;
    *out_prefix_fold = cat_fold;
    *out_sw_sum = got_sw_sum;
    return true;
}

/* ============================================================================
 * Main Showcase Entrypoint
 * ============================================================================ */

int main(void) {
    /* 1. Initialize the entire world inside static ZcWorld64K (0 heap allocations). */
    if (!zc_world_init(&g_world, 0xC0FFEE42u)) {
        return 1;
    }

    /* 2. Verify all 10,000 LOUDS scene tree nodes directly on compressed bits. */
    uint64_t louds_checksum = 0u;
    if (!zc_world_verify_louds_10k(&g_world, &louds_checksum)) {
        return 1;
    }

    /* 3. Prove all execution phases share the EXACT same 16 KiB scratchpad address. */
    const void *p_init    = (const void *)&g_world.scratch.init_stats_u32[0];
    const void *p_physics = (const void *)&g_world.scratch.physics;
    const void *p_raster  = (const void *)&g_world.scratch.raster.framebuffer[0];
    const void *p_bipolar = (const void *)&g_world.scratch.bipolar_mem[0];
    if (!zc_check(p_init == p_physics && p_physics == p_raster && p_raster == p_bipolar,
                  "all 4 scratchpad phases share exact same base address")) {
        return 1;
    }

    /* 4. Run Phase 1 (Physics) -> Phase 2 (128x128 Rasterizer) -> Phase 3 (Catalytic+Bipolar). */
    uint32_t physics_pairs = 0u;
    uint64_t physics_hash  = zc_world_phase1_physics(&g_world, &physics_pairs);

    uint32_t delta_pixels = 0u;
    uint64_t raster_hash  = zc_world_phase2_rasterize(&g_world, &delta_pixels);
    if (!zc_check(delta_pixels == 42u, "all 42 sparse deltas visible in rasterized frame")) {
        return 1;
    }

    uint8_t  dag_paths   = 0u;
    uint64_t prefix_fold = 0u;
    int64_t  sw_sum      = 0;
    if (!zc_world_phase3_catalytic_and_bipolar(&g_world, &dag_paths, &prefix_fold, &sw_sum)) {
        return 1;
    }

    /* 5. Exact byte-by-byte memory comparison vs naive C/Rust layout. */
    const unsigned long actual_total     = (unsigned long)sizeof(ZcWorld64K);
    const unsigned long actual_deltas    = (unsigned long)sizeof(g_world.deltas);
    const unsigned long actual_entities  = (unsigned long)sizeof(g_world.entities);
    const unsigned long actual_louds_pay = (unsigned long)zc_louds_bytes_used(&g_world.scene_tree);
    const unsigned long actual_for64_use = (unsigned long)zc_for64_bytes_used(&g_world.entity_stats);
    const unsigned long actual_for64_res = (unsigned long)(sizeof(g_world.for64_blocks) +
                                                           sizeof(g_world.for64_bitstream));
    const unsigned long actual_scratch   = (unsigned long)sizeof(g_world.scratch);

    const unsigned long naive_terrain    = (unsigned long)ZC_WORLD_TILES * 4u;        /* 262,144 B */
    const unsigned long naive_entities   = (unsigned long)ZC_WORLD_ENTITIES * 16u;    /*  16,384 B */
    const unsigned long naive_scene_tree = (unsigned long)ZC_WORLD_SCENE_NODES * 32u; /* 320,000 B */
    const unsigned long naive_stats      = (unsigned long)ZC_WORLD_STAT_COUNT * 4u;   /*  16,384 B */
    const unsigned long naive_phases     = (unsigned long)sizeof(ZcPhysicsScratch)
                                         + (unsigned long)sizeof(ZcRasterScratch)
                                         + (unsigned long)ZC_WORLD_SCRATCH_SIZE;      /*  43,520 B */
    const unsigned long naive_catalytic  = 1024u + 5120u;                             /*   6,144 B */
    const unsigned long naive_total      = naive_terrain + naive_entities + naive_scene_tree
                                         + naive_stats + naive_phases + naive_catalytic;

    /* Integer-scaled ratios (tenths, e.g. 227 -> 22.7x) with 0 floating-point math. */
    const unsigned long total_ratio_x10  = (naive_total * 10u) / actual_total;
    const unsigned long louds_ratio_x10  = (naive_scene_tree * 10u) / actual_louds_pay;
    const unsigned long for64_ratio_x10  = (naive_stats * 10u) / actual_for64_use;

    if (!zc_check(actual_total <= 65536u, "sizeof(ZcWorld64K) <= 65,536 B")) {
        return 1;
    }
    if (!zc_check(total_ratio_x10 >= 150u, "total RAM reduction >= 15.0x")) {
        return 1;
    }

    printf("========================================================================\n");
    printf(" ZC 0.01%% Ultra-Memory Showcase: .kkrieger-Style < 64 KiB World\n");
    printf("========================================================================\n");
    printf(" Compile-time proof : _Static_assert(sizeof(ZcWorld64K) <= 65536)\n");
    printf(" Actual static RAM  : %lu bytes (<= 65,536 B budget; %lu B headroom)\n",
           actual_total, 65536ul - actual_total);
    printf(" Naive C/Rust RAM   : %lu bytes\n", naive_total);
    printf(" Total RAM reduction: %lu.%lux smaller (0 malloc, 0 floats, 0 <math.h>)\n",
           total_ratio_x10 / 10u, total_ratio_x10 % 10u);
    printf("------------------------------------------------------------------------\n");
    printf(" %-34s | %10s | %10s | %s\n", "Subsystem", "Naive C", "ZC 64K", "Notes");
    printf("------------------------------------------------------------------------\n");
    printf(" %-34s | %8lu B | %8lu B | 0 B tiles + %u/256 deltas\n",
           "256x256 Terrain (65,536 tiles)", naive_terrain, actual_deltas,
           (unsigned)g_world.delta_count);
    printf(" %-34s | %8lu B | %8lu B | 5 B vs 16 B (3.2x)\n",
           "1,024 Packed Entities", naive_entities, actual_entities);
    printf(" %-34s | %8lu B | %8lu B | %lu.%lux smaller (direct bits)\n",
           "10,000-Node LOUDS Scene Tree", naive_scene_tree, actual_louds_pay,
           louds_ratio_x10 / 10u, louds_ratio_x10 % 10u);
    printf(" %-34s | %8lu B | %8lu B | %lu.%lux (res %lu B, 2 boss blks)\n",
           "4,096 Skewed Stats (ZcFor64)", naive_stats, actual_for64_use,
           for64_ratio_x10 / 10u, for64_ratio_x10 % 10u, actual_for64_res);
    printf(" %-34s | %8lu B | %8lu B | 4 phases share 1 union\n",
           "Phase-Overlaid Scratchpad", naive_phases, actual_scratch);
    printf(" %-34s | %8lu B | %8lu B | borrows 5,120 B entities\n",
           "Catalytic DAG + 640-Lane Fold", naive_catalytic, 0ul);
    printf("------------------------------------------------------------------------\n");
    printf(" Verified Checksums & Invariants (ALL PASS):\n");
    printf("   LOUDS 10k scene tree : 10,000/10,000 nodes exact (hash=0x%016llx)\n",
           (unsigned long long)louds_checksum);
    printf("   Phase 1 physics      : %u proximity pairs (hash=0x%016llx)\n",
           (unsigned)physics_pairs, (unsigned long long)physics_hash);
    printf("   Phase 2 128x128 frame: %u/42 sparse deltas rasterized (hash=0x%016llx)\n",
           (unsigned)delta_pixels, (unsigned long long)raster_hash);
    printf("   Phase 3 catalytic    : GF(256) DAG=%u, 640-lane fold=0x%016llx, memcmp==0\n",
           (unsigned)dag_paths, (unsigned long long)prefix_fold);
    printf("   Phase 3 Schorr-Waite : 256-node 0-stack tree sum=%lld (links restored)\n",
           (long long)sw_sum);
    printf("========================================================================\n");
    return 0;
}
