#ifndef ZCVID_TABLE_STATE_H
#define ZCVID_TABLE_STATE_H

/**
 * @file zc_table_state.h
 * @brief ZC 2.0 — State-Partitioned SoA Table, Generational Handles,
 *        Dirty-Mask Bitsets, and First-Class Time (Snapshot/Diff/Patch/Fork).
 *
 * Strictly portable ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (no malloc/calloc/realloc/free, no <stdlib.h>)
 *   - ZERO binary floating-point types or literals (exact integer ratios only)
 *   - ZERO POSIX-only headers (portable GCC/Clang, macOS ARM64, Windows MSVC/MinGW)
 *   - Strict-aliasing safe under -O3 -Wall -Wextra -Werror -Wpedantic & UBSan+ASan
 *     (all heterogeneous column reads/writes use memcpy)
 *
 * Formally certified invariants in `lean4/ZcDbspAlgebra.lean`:
 *   - `state_partition_transition_conserves_total`: O(1) swap-remove `move_state`
 *     conserves total row count across all state partitions.
 *   - `snapshot_diff_patch_roundtrip`: `apply_patch(base, diff(base, cur)) == cur`.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(_MSC_VER) && !defined(__clang__)
#  include <intrin.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Constants & Portable Helpers
 * ========================================================================= */

#ifndef ZC_TABLE_UNUSED
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_TABLE_UNUSED __attribute__((unused))
#  else
#    define ZC_TABLE_UNUSED
#  endif
#endif

#define ZC_TABLE_MAX_STATES          8u
#define ZC_TABLE_MAX_COLS            16u
#define ZC_TABLE_MAX_ELEM_BYTES      64u
#define ZC_TABLE_INVALID_SLOT        UINT32_MAX

/* Exact integer 35% dirty-ratio threshold for automatic dense scan fallback */
#define ZC_TABLE_DENSE_THRESH_NUM    35u
#define ZC_TABLE_DENSE_THRESH_DEN    100u

#define ZC_TABLE_SCAN_SPARSE         0
#define ZC_TABLE_SCAN_DENSE          1

/* Return codes */
#define ZC_TABLE_OK                  0
#define ZC_TABLE_ERR_ARG             (-1)
#define ZC_TABLE_ERR_FULL            (-2)
#define ZC_TABLE_ERR_INVALID_HANDLE  (-3)
#define ZC_TABLE_ERR_BOUNDS          (-4)
#define ZC_TABLE_ERR_LAYOUT_MISMATCH (-5)
#define ZC_TABLE_ERR_WRONG_BASE      (-6)

/*
 * Which contents a table holds. A number names one state of one table: taking a
 * snapshot or a diff gives the table one, copies keep it, and any write drops it
 * (0). A patch leads from one number to another and applies to no other.
 */
static uint64_t zc_table_last_content_id ZC_TABLE_UNUSED;

static inline uint64_t zc_table_new_content_id(void) {
#if (defined(__GNUC__) || defined(__clang__)) && !defined(__COMPCERT__)
    return __atomic_add_fetch(&zc_table_last_content_id, UINT64_C(1), __ATOMIC_RELAXED);
#else
    return ++zc_table_last_content_id;
#endif
}

static inline size_t zc_table_align_up(size_t n, size_t align) {
    return (n + (align - 1u)) & ~(align - 1u);
}

static inline uint32_t zc_table_ctz64(uint64_t x) {
    if (x == 0u) {
        return 64u;
    }
#if defined(__GNUC__) || defined(__clang__)
    return (uint32_t)__builtin_ctzll(x);
#elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_ARM64))
    {
        unsigned long idx = 0u;
        (void)_BitScanForward64(&idx, x);
        return (uint32_t)idx;
    }
#else
    {
        uint32_t c = 0u;
        while ((x & UINT64_C(1)) == 0u) {
            x >>= 1u;
            c++;
        }
        return c;
    }
#endif
}

/* =========================================================================
 * Core Types: Generational Handles, Partitioned SoA, Snapshot, Diff/Patch
 * ========================================================================= */

typedef struct ZcRowHandle {
    uint32_t slot;
    uint32_t gen;
} ZcRowHandle;

typedef struct ZcSlotMeta {
    uint32_t gen;
    uint32_t dense_idx;
    uint8_t  state;
    uint8_t  alive;
    uint8_t  pad[2];
} ZcSlotMeta;

typedef struct ZcColDesc {
    uint32_t elem_size;
    uint32_t elem_align;
} ZcColDesc;

/* Offset of a column in its arena: a cache line, so that no vector load of an
 * aligned arena straddles two. */
#define ZC_TABLE_COL_ALIGN ((size_t)64u)

typedef struct ZcStatePartition {
    uint32_t count;
    uint32_t cap;
    size_t   dense_to_slot_off;
    size_t   col_data_off[ZC_TABLE_MAX_COLS];
    size_t   dirty_bits_off[ZC_TABLE_MAX_COLS];
    uint32_t dirty_count[ZC_TABLE_MAX_COLS];
    uint32_t marked[ZC_TABLE_MAX_COLS]; /* rows `0..marked` are known dirty */
} ZcStatePartition;

typedef struct ZcStateTable {
    uint32_t         max_rows;
    uint32_t         num_states;
    uint32_t         num_cols;
    uint32_t         total_live;
    uint32_t         free_count;
    uint32_t         dirty_words;
    uint64_t         dirty_epoch;
    uint64_t         content_id; /* 0: written since it was last named */
    ZcColDesc        cols[ZC_TABLE_MAX_COLS];
    ZcSlotMeta      *slots;
    uint32_t        *free_stack;
    ZcStatePartition states[ZC_TABLE_MAX_STATES];
    uint8_t         *arena_base;
    size_t           arena_bytes;
#ifdef ZC_TABLE_LAZY
    struct ZcTableLazy *lazy; /* rows whose current values live in situations */
#endif
} ZcStateTable;

typedef struct ZcTableSnapshot {
    uint32_t  max_rows;
    uint32_t  num_states;
    uint32_t  num_cols;
    uint32_t  total_live;
    uint32_t  free_count;
    uint32_t  dirty_words;
    uint64_t  dirty_epoch;
    uint64_t  content_id;
    uint32_t  state_counts[ZC_TABLE_MAX_STATES];
    uint32_t  state_dirty_counts[ZC_TABLE_MAX_STATES][ZC_TABLE_MAX_COLS];
    ZcColDesc cols[ZC_TABLE_MAX_COLS];
    uint8_t  *data;
    size_t    data_bytes;
    /* Relative byte offsets into `data` for zero-pointer-fixup diffing */
    size_t    slots_off;
    size_t    free_stack_off;
    size_t    dense_to_slot_off[ZC_TABLE_MAX_STATES];
    size_t    col_data_off[ZC_TABLE_MAX_STATES][ZC_TABLE_MAX_COLS];
} ZcTableSnapshot;

typedef struct ZcTableSlotDelta {
    uint32_t   slot;
    ZcSlotMeta meta;
} ZcTableSlotDelta;

typedef struct ZcTableU32Delta {
    uint32_t index;
    uint32_t value;
} ZcTableU32Delta;

typedef struct ZcTableCellDelta {
    uint8_t  state;
    uint8_t  col;
    uint16_t elem_size;
    uint32_t dense_idx;
    uint8_t  bytes[ZC_TABLE_MAX_ELEM_BYTES];
} ZcTableCellDelta;

typedef struct ZcTablePatch {
    uint64_t          base_id;   /* contents it was diffed from */
    uint64_t          result_id; /* contents it leads to */
    uint32_t          max_rows;
    uint32_t          num_states;
    uint32_t          num_cols;
    uint32_t          new_total_live;
    uint32_t          new_free_count;
    uint32_t          new_state_counts[ZC_TABLE_MAX_STATES];
    ZcTableSlotDelta *slot_deltas;
    uint32_t          slot_delta_count;
    uint32_t          slot_delta_cap;
    ZcTableU32Delta  *free_deltas;
    uint32_t          free_delta_count;
    uint32_t          free_delta_cap;
    ZcTableU32Delta  *dense_map_deltas;
    uint32_t          dense_map_delta_count[ZC_TABLE_MAX_STATES];
    uint32_t          dense_map_delta_cap;
    ZcTableCellDelta *cell_deltas;
    uint32_t          cell_delta_count;
    uint32_t          cell_delta_cap;
} ZcTablePatch;

typedef void (*ZcTableDirtyVisitorFn)(
    uint32_t state,
    uint32_t col,
    uint32_t dense_idx,
    ZcRowHandle handle,
    void *ctx
);

static inline uint32_t *zc_table_dense_to_slot_ptr(
    ZcStateTable *tbl,
    uint32_t state
) {
    return (uint32_t *)(void *)(tbl->arena_base + tbl->states[state].dense_to_slot_off);
}

static inline const uint32_t *zc_table_dense_to_slot_cptr(
    const ZcStateTable *tbl,
    uint32_t state
) {
    return (const uint32_t *)(const void *)(tbl->arena_base + tbl->states[state].dense_to_slot_off);
}

/*
 * Rows left untouched: while `tbl->lazy` is set, the columns of `group` in one
 * state are not current in the table. Row `i` has the values of row `ids[i]` of
 * `shadow`, a table of the same layout holding one row per distinct situation.
 * A loop that depends only on those columns runs over `shadow` alone.
 * Anything else that needs the real columns first writes them back ("settle").
 */
typedef struct ZcTableLazy {
    ZcStateTable *shadow;   /* its dirty bits say which columns each situation wrote */
    uint32_t     *ids;      /* row -> situation, `shadow->max_rows`-independent */
    uint32_t     *index;    /* scratch hash, `index_len` entries, a power of two */
    uint32_t      index_len;
    uint32_t      ids_len;
    uint32_t      limit;    /* most distinct situations worth grouping */
    uint64_t      group;    /* columns held by situation */
    uint32_t      state;
    uint32_t      rows;     /* rows when grouped */
    uint32_t      base;     /* situations when grouped */
    uint32_t      uses;     /* loops served since grouping, beyond the first */
    uint32_t      need;     /* loops a grouping must serve to pay for itself */
    uint32_t      penalty;  /* calls to skip after a grouping that did not pay */
    uint32_t      backoff;
} ZcTableLazy;

/* The type stays visible without the flag: `cimport` reads every declaration. */
#ifdef ZC_TABLE_LAZY
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_TABLE_RARELY(x) __builtin_expect(!!(x), 0)
#  else
#    define ZC_TABLE_RARELY(x) (x)
#  endif
static inline void zc_table_settle(ZcStateTable *tbl);
static inline int zc_table_set_dense_col(
    ZcStateTable *tbl, uint32_t state, uint32_t col, uint32_t dense_idx, const void *val_ptr);
static inline int zc_table_get_dense_col(
    const ZcStateTable *tbl, uint32_t state, uint32_t col, uint32_t dense_idx, void *out_val_ptr);

static inline bool zc_table_is_lazy(const ZcStateTable *tbl, uint32_t state, uint32_t col) {
    return ZC_TABLE_RARELY(tbl->lazy != NULL) && tbl->lazy->state == state && ((tbl->lazy->group >> col) & 1u) != 0u;
}
#  define ZC_TABLE_SETTLE(t)            do { if ((t) != NULL && (t)->lazy != NULL) { zc_table_settle((ZcStateTable *)(t)); } } while (0)
#  define ZC_TABLE_SETTLE_COL(t, s, c)  do { if (zc_table_is_lazy((t), (s), (c))) { zc_table_settle((ZcStateTable *)(t)); } } while (0)
#else
#  define ZC_TABLE_SETTLE(t)            ((void)0)
#  define ZC_TABLE_SETTLE_COL(t, s, c)  ((void)0)
#endif

/* True while some columns of `tbl` are held by situation: read them through the getters. */
static inline bool zc_table_has_situations(const ZcStateTable *tbl) {
#ifdef ZC_TABLE_LAZY
    return tbl->lazy != NULL;
#else
    (void)tbl;
    return false;
#endif
}

static inline uint8_t *zc_table_col_bytes_ptr(
    ZcStateTable *tbl,
    uint32_t state,
    uint32_t col
) {
    ZC_TABLE_SETTLE_COL(tbl, state, col);
    tbl->content_id = 0u; /* the caller may write */
    return tbl->arena_base + tbl->states[state].col_data_off[col];
}

static inline const uint8_t *zc_table_col_bytes_cptr(
    const ZcStateTable *tbl,
    uint32_t state,
    uint32_t col
) {
    ZC_TABLE_SETTLE_COL(tbl, state, col);
    return tbl->arena_base + tbl->states[state].col_data_off[col];
}

static inline uint64_t *zc_table_dirty_bits_ptr(
    ZcStateTable *tbl,
    uint32_t state,
    uint32_t col
) {
    return (uint64_t *)(void *)(tbl->arena_base + tbl->states[state].dirty_bits_off[col]);
}

static inline const uint64_t *zc_table_dirty_bits_cptr(
    const ZcStateTable *tbl,
    uint32_t state,
    uint32_t col
) {
    return (const uint64_t *)(const void *)(tbl->arena_base + tbl->states[state].dirty_bits_off[col]);
}

static inline ZcRowHandle zc_row_handle_null(void) {
    ZcRowHandle h;
    h.slot = ZC_TABLE_INVALID_SLOT;
    h.gen  = 0u;
    return h;
}

/* =========================================================================
 * Layout Sizing & Zero-Malloc Initialization
 * ========================================================================= */

static inline size_t zc_table_required_bytes(
    uint32_t max_rows,
    uint32_t num_states,
    uint32_t num_cols,
    const ZcColDesc *cols
) {
    size_t   off = 0u;
    uint32_t dwords;
    uint32_t s;
    uint32_t c;

    if (max_rows == 0u || num_states == 0u || num_states > ZC_TABLE_MAX_STATES ||
        num_cols == 0u || num_cols > ZC_TABLE_MAX_COLS || cols == NULL) {
        return 0u;
    }

    dwords = (max_rows + 63u) / 64u;

    /* slots */
    off = zc_table_align_up(off, 8u) + (size_t)max_rows * sizeof(ZcSlotMeta);
    /* free_stack */
    off = zc_table_align_up(off, 4u) + (size_t)max_rows * sizeof(uint32_t);

    for (s = 0u; s < num_states; ++s) {
        off = zc_table_align_up(off, 4u) + (size_t)max_rows * sizeof(uint32_t);
        for (c = 0u; c < num_cols; ++c) {
            size_t al = (cols[c].elem_align >= 1u) ? (size_t)cols[c].elem_align : 1u;
            if (al < ZC_TABLE_COL_ALIGN) {
                al = ZC_TABLE_COL_ALIGN;
            }
            off = zc_table_align_up(off, al) + (size_t)max_rows * (size_t)cols[c].elem_size;
        }
        for (c = 0u; c < num_cols; ++c) {
            off = zc_table_align_up(off, 8u) + (size_t)dwords * sizeof(uint64_t);
        }
    }
    off = zc_table_align_up(off, 8u) + 8u; /* alignment headroom */
    return off;
}

static inline int zc_table_init(
    ZcStateTable *tbl,
    uint32_t max_rows,
    uint32_t num_states,
    uint32_t num_cols,
    const ZcColDesc *cols,
    uint8_t *backing,
    size_t backing_bytes
) {
    size_t    req;
    size_t    arena_sz;
    size_t    off = 0u;
    uintptr_t raw_addr;
    size_t    align_pad;
    uint8_t  *abuf;
    uint32_t  dwords;
    uint32_t  s;
    uint32_t  c;
    uint32_t  i;

    if (tbl == NULL || backing == NULL || cols == NULL ||
        max_rows == 0u || num_states == 0u || num_states > ZC_TABLE_MAX_STATES ||
        num_cols == 0u || num_cols > ZC_TABLE_MAX_COLS) {
        return ZC_TABLE_ERR_ARG;
    }

    for (c = 0u; c < num_cols; ++c) {
        /* size 0: the values live outside the table (block columns, zc_col.h) */
        if (cols[c].elem_size > ZC_TABLE_MAX_ELEM_BYTES) {
            return ZC_TABLE_ERR_ARG;
        }
    }

    req = zc_table_required_bytes(max_rows, num_states, num_cols, cols);
    if (req == 0u || backing_bytes < req) {
        return ZC_TABLE_ERR_BOUNDS;
    }

    raw_addr  = (uintptr_t)backing;
    align_pad = (size_t)(((raw_addr + 7u) & ~(uintptr_t)7u) - raw_addr);
    abuf      = backing + align_pad;
    arena_sz  = req - 8u;

    memset(tbl, 0, sizeof(*tbl));
    memset(abuf, 0, arena_sz);

    dwords = (max_rows + 63u) / 64u;

    tbl->max_rows    = max_rows;
    tbl->num_states  = num_states;
    tbl->num_cols    = num_cols;
    tbl->total_live  = 0u;
    tbl->free_count  = max_rows;
    tbl->dirty_words = dwords;
    tbl->dirty_epoch = UINT64_C(1);
    tbl->arena_base  = abuf;
    tbl->arena_bytes = arena_sz;

    for (c = 0u; c < num_cols; ++c) {
        tbl->cols[c] = cols[c];
    }

    off = zc_table_align_up(off, 8u);
    tbl->slots = (ZcSlotMeta *)(void *)(abuf + off);
    off += (size_t)max_rows * sizeof(ZcSlotMeta);

    off = zc_table_align_up(off, 4u);
    tbl->free_stack = (uint32_t *)(void *)(abuf + off);
    off += (size_t)max_rows * sizeof(uint32_t);

    /* Push slots in reverse so first spawn gets slot 0 */
    for (i = 0u; i < max_rows; ++i) {
        tbl->free_stack[i] = (max_rows - 1u) - i;
    }

    for (s = 0u; s < num_states; ++s) {
        ZcStatePartition *p = &tbl->states[s];
        p->count = 0u;
        p->cap   = max_rows;

        off = zc_table_align_up(off, 4u);
        p->dense_to_slot_off = off;
        off += (size_t)max_rows * sizeof(uint32_t);

        for (c = 0u; c < num_cols; ++c) {
            size_t al = (cols[c].elem_align >= 1u) ? (size_t)cols[c].elem_align : 1u;
            if (al < ZC_TABLE_COL_ALIGN) {
                al = ZC_TABLE_COL_ALIGN;
            }
            off = zc_table_align_up(off, al);
            p->col_data_off[c] = off;
            off += (size_t)max_rows * (size_t)cols[c].elem_size;
        }
        for (c = 0u; c < num_cols; ++c) {
            off = zc_table_align_up(off, 8u);
            p->dirty_bits_off[c] = off;
            p->dirty_count[c]    = 0u;
            off += (size_t)dwords * sizeof(uint64_t);
        }
    }

    return ZC_TABLE_OK;
}

/* =========================================================================
 * Dirty-Mask Helpers (ctz64 Sparse Scan + >35% Dense Scan Fallback)
 * ========================================================================= */

static inline void zc_table_mark_dirty(
    ZcStateTable *tbl,
    uint32_t state,
    uint32_t col,
    uint32_t dense_idx
) {
    uint32_t word_idx;
    uint64_t bit;
    uint64_t *words;

    if (tbl == NULL || state >= tbl->num_states || col >= tbl->num_cols ||
        dense_idx >= tbl->max_rows) {
        return;
    }
    tbl->content_id = 0u;
    word_idx = dense_idx >> 6u;
    bit      = UINT64_C(1) << (dense_idx & 63u);
    words    = zc_table_dirty_bits_ptr(tbl, state, col);
    if ((words[word_idx] & bit) == 0u) {
        words[word_idx] |= bit;
        tbl->states[state].dirty_count[col]++;
    }
}

/* Mark rows `0..n` of a column at once: what a loop that writes it directly does
 * when it ends. Marking a row that kept its value costs a diff one comparison. */
static inline void zc_table_mark_dirty_range(
    ZcStateTable *tbl,
    uint32_t state,
    uint32_t col,
    uint32_t n
) {
    uint64_t *words;
    uint32_t w;
    uint32_t added = 0u;

    if (tbl == NULL || state >= tbl->num_states || col >= tbl->num_cols || n > tbl->max_rows) {
        return;
    }
    if (n != 0u) {
        tbl->content_id = 0u;
    }
    /* A loop run again and again marks the same rows: look only past them. */
    if (tbl->states[state].marked[col] >= n) {
        return;
    }
    words = zc_table_dirty_bits_ptr(tbl, state, col);
    for (w = tbl->states[state].marked[col] / 64u; w < (n + 63u) / 64u; ++w) {
        uint64_t want = (w < n / 64u) ? UINT64_MAX : (UINT64_C(1) << (n & 63u)) - UINT64_C(1);
        uint64_t fresh = want & ~words[w];
        words[w] |= want;
        for (; fresh != 0u; fresh &= fresh - UINT64_C(1)) {
            ++added;
        }
    }
    tbl->states[state].dirty_count[col] += added;
    tbl->states[state].marked[col] = n;
}

static inline void zc_table_unmark_dirty(
    ZcStateTable *tbl,
    uint32_t state,
    uint32_t col,
    uint32_t dense_idx
) {
    uint32_t word_idx;
    uint64_t bit;
    uint64_t *words;

    if (tbl == NULL || state >= tbl->num_states || col >= tbl->num_cols ||
        dense_idx >= tbl->max_rows) {
        return;
    }
    word_idx = dense_idx >> 6u;
    bit      = UINT64_C(1) << (dense_idx & 63u);
    words    = zc_table_dirty_bits_ptr(tbl, state, col);
    if ((words[word_idx] & bit) != 0u) {
        words[word_idx] &= ~bit;
        if (tbl->states[state].marked[col] > dense_idx) {
            tbl->states[state].marked[col] = dense_idx;
        }
        if (tbl->states[state].dirty_count[col] > 0u) {
            tbl->states[state].dirty_count[col]--;
        }
    }
}

static inline void zc_table_clear_dirty_col(
    ZcStateTable *tbl,
    uint32_t state,
    uint32_t col
) {
    ZC_TABLE_SETTLE(tbl);
    if (tbl == NULL || state >= tbl->num_states || col >= tbl->num_cols) {
        return;
    }
    memset(
        zc_table_dirty_bits_ptr(tbl, state, col),
        0,
        (size_t)tbl->dirty_words * sizeof(uint64_t)
    );
    tbl->states[state].dirty_count[col] = 0u;
    tbl->states[state].marked[col] = 0u;
    tbl->dirty_epoch++;
}

static inline void zc_table_clear_all_dirty(ZcStateTable *tbl) {
    uint32_t s;
    uint32_t c;
    ZC_TABLE_SETTLE(tbl);
    if (tbl == NULL) {
        return;
    }
    for (s = 0u; s < tbl->num_states; ++s) {
        for (c = 0u; c < tbl->num_cols; ++c) {
            memset(
                zc_table_dirty_bits_ptr(tbl, s, c),
                0,
                (size_t)tbl->dirty_words * sizeof(uint64_t)
            );
            tbl->states[s].dirty_count[c] = 0u;
            tbl->states[s].marked[c] = 0u;
        }
    }
    tbl->dirty_epoch++;
}

static inline bool zc_table_should_dense_scan(
    const ZcStateTable *tbl,
    uint32_t state,
    uint32_t col
) {
    uint32_t active;
    uint32_t dirty;
    if (tbl == NULL || state >= tbl->num_states || col >= tbl->num_cols) {
        return true;
    }
    active = tbl->states[state].count;
    dirty  = tbl->states[state].dirty_count[col];
    if (active == 0u) {
        return false;
    }
    /* Exact integer comparison: dirty / active > 35 / 100 */
    return ((uint64_t)dirty * (uint64_t)ZC_TABLE_DENSE_THRESH_DEN) >
           ((uint64_t)active * (uint64_t)ZC_TABLE_DENSE_THRESH_NUM);
}

static inline ZcRowHandle zc_table_dense_handle(
    const ZcStateTable *tbl,
    uint32_t state,
    uint32_t dense_idx
) {
    ZcRowHandle h;
    uint32_t    slot;
    if (tbl == NULL || state >= tbl->num_states || dense_idx >= tbl->states[state].count) {
        return zc_row_handle_null();
    }
    slot   = zc_table_dense_to_slot_cptr(tbl, state)[dense_idx];
    h.slot = slot;
    h.gen  = tbl->slots[slot].gen;
    return h;
}

static inline int zc_table_for_each_dirty(
    const ZcStateTable *tbl,
    uint32_t state,
    uint32_t col,
    ZcTableDirtyVisitorFn visitor,
    void *ctx
) {
    uint32_t active;
    ZC_TABLE_SETTLE(tbl);
    if (tbl == NULL || visitor == NULL || state >= tbl->num_states || col >= tbl->num_cols) {
        return ZC_TABLE_ERR_ARG;
    }
    active = tbl->states[state].count;
    if (active == 0u) {
        return ZC_TABLE_SCAN_SPARSE;
    }

    if (zc_table_should_dense_scan(tbl, state, col)) {
        /* Automatic dense scan fallback (> 35% dirty) */
        uint32_t i;
        for (i = 0u; i < active; ++i) {
            visitor(state, col, i, zc_table_dense_handle(tbl, state, i), ctx);
        }
        return ZC_TABLE_SCAN_DENSE;
    } else {
        /* Sparse ctz64 bitset iteration (<= 35% dirty) */
        const uint64_t *words = zc_table_dirty_bits_cptr(tbl, state, col);
        uint32_t        w;
        uint32_t        nwords = (active + 63u) / 64u;
        for (w = 0u; w < nwords; ++w) {
            uint64_t bits = words[w];
            while (bits != 0u) {
                uint32_t bit = zc_table_ctz64(bits);
                uint32_t idx = (w << 6u) + bit;
                bits &= (bits - UINT64_C(1));
                if (idx < active) {
                    visitor(state, col, idx, zc_table_dense_handle(tbl, state, idx), ctx);
                }
            }
        }
        return ZC_TABLE_SCAN_SPARSE;
    }
}

/* =========================================================================
 * Row Lifecycle: Validation, Spawn, Despawn, O(1) Swap-Remove Move State
 * ========================================================================= */

static inline bool zc_table_is_valid(
    const ZcStateTable *tbl,
    ZcRowHandle h
) {
    if (tbl == NULL || h.slot >= tbl->max_rows || h.gen == 0u) {
        return false;
    }
    return (tbl->slots[h.slot].alive != 0u) && (tbl->slots[h.slot].gen == h.gen);
}

static inline uint32_t zc_table_state_count(
    const ZcStateTable *tbl,
    uint32_t state
) {
    if (tbl == NULL || state >= tbl->num_states) {
        return 0u;
    }
    return tbl->states[state].count;
}

static inline int32_t zc_table_get_state(
    const ZcStateTable *tbl,
    ZcRowHandle h
) {
    if (!zc_table_is_valid(tbl, h)) {
        return -1;
    }
    return (int32_t)tbl->slots[h.slot].state;
}

static inline uint32_t zc_table_get_dense_idx(
    const ZcStateTable *tbl,
    ZcRowHandle h
) {
    if (!zc_table_is_valid(tbl, h)) {
        return ZC_TABLE_INVALID_SLOT;
    }
    return tbl->slots[h.slot].dense_idx;
}

static inline void *zc_table_col_ptr(
    ZcStateTable *tbl,
    uint32_t state,
    uint32_t col
) {
    if (tbl == NULL || state >= tbl->num_states || col >= tbl->num_cols) {
        return NULL;
    }
    return (void *)zc_table_col_bytes_ptr(tbl, state, col);
}

static inline const void *zc_table_col_cptr(
    const ZcStateTable *tbl,
    uint32_t state,
    uint32_t col
) {
    if (tbl == NULL || state >= tbl->num_states || col >= tbl->num_cols) {
        return NULL;
    }
    return (const void *)zc_table_col_bytes_cptr(tbl, state, col);
}

static inline uint32_t zc_table_next_gen(uint32_t g) {
    uint32_t ng = g + 1u;
    return (ng == 0u) ? 1u : ng;
}

/* A cell of the usual sizes is one store; `memset` of an unknown size is a call. */
static inline void zc_table_zero_cell(uint8_t *cell, size_t esz) {
    uint64_t zero = UINT64_C(0);
    switch (esz) {
        case 1u: *cell = 0u; break;
        case 2u: memcpy(cell, &zero, 2u); break;
        case 4u: memcpy(cell, &zero, 4u); break;
        case 8u: memcpy(cell, &zero, 8u); break;
        default: memset(cell, 0, esz); break;
    }
}

static inline int zc_table_spawn(
    ZcStateTable *tbl,
    uint32_t state,
    ZcRowHandle *out_handle
) {
    uint32_t          slot;
    uint32_t          didx;
    uint32_t          c;
    ZcStatePartition *part;
    ZcSlotMeta       *meta;

    ZC_TABLE_SETTLE(tbl);
    if (tbl == NULL || out_handle == NULL || state >= tbl->num_states) {
        return ZC_TABLE_ERR_ARG;
    }
    if (tbl->free_count == 0u) {
        return ZC_TABLE_ERR_FULL;
    }
    part = &tbl->states[state];
    if (part->count >= part->cap) {
        return ZC_TABLE_ERR_FULL;
    }

    slot = tbl->free_stack[--tbl->free_count];
    didx = part->count++;
    meta = &tbl->slots[slot];

    meta->gen       = zc_table_next_gen(meta->gen);
    meta->dense_idx = didx;
    meta->state     = (uint8_t)state;
    meta->alive     = 1u;

    zc_table_dense_to_slot_ptr(tbl, state)[didx] = slot;

    for (c = 0u; c < tbl->num_cols; ++c) {
        size_t esz = (size_t)tbl->cols[c].elem_size;
        zc_table_zero_cell(zc_table_col_bytes_ptr(tbl, state, c) + (size_t)didx * esz, esz);
        zc_table_mark_dirty(tbl, state, c, didx);
    }

    tbl->total_live++;
    out_handle->slot = slot;
    out_handle->gen  = meta->gen;
    return ZC_TABLE_OK;
}

static inline void zc_table_swap_remove_from_partition(
    ZcStateTable *tbl,
    uint32_t state,
    uint32_t remove_idx
) {
    ZcStatePartition *part     = &tbl->states[state];
    uint32_t          last_idx = --part->count;
    uint32_t          c;

    tbl->content_id = 0u;
    if (remove_idx != last_idx) {
        uint32_t *d2s        = zc_table_dense_to_slot_ptr(tbl, state);
        uint32_t  moved_slot = d2s[last_idx];
        d2s[remove_idx]                     = moved_slot;
        tbl->slots[moved_slot].dense_idx    = remove_idx;
        for (c = 0u; c < tbl->num_cols; ++c) {
            size_t   esz = (size_t)tbl->cols[c].elem_size;
            uint8_t *col = zc_table_col_bytes_ptr(tbl, state, c);
            memcpy(
                col + (size_t)remove_idx * esz,
                col + (size_t)last_idx * esz,
                esz
            );
            zc_table_mark_dirty(tbl, state, c, remove_idx);
        }
    }
    for (c = 0u; c < tbl->num_cols; ++c) {
        zc_table_unmark_dirty(tbl, state, c, last_idx);
    }
}

static inline int zc_table_despawn(
    ZcStateTable *tbl,
    ZcRowHandle h
) {
    ZcSlotMeta *meta;
    uint32_t    st;
    uint32_t    didx;

    ZC_TABLE_SETTLE(tbl);
    if (!zc_table_is_valid(tbl, h)) {
        return ZC_TABLE_ERR_INVALID_HANDLE;
    }

    meta = &tbl->slots[h.slot];
    st   = (uint32_t)meta->state;
    didx = meta->dense_idx;

    zc_table_swap_remove_from_partition(tbl, st, didx);

    meta->alive     = 0u;
    meta->gen       = zc_table_next_gen(meta->gen);
    meta->dense_idx = ZC_TABLE_INVALID_SLOT;
    meta->state     = 0u;

    tbl->free_stack[tbl->free_count++] = h.slot;
    tbl->total_live--;
    return ZC_TABLE_OK;
}

/**
 * O(1) swap-remove state partition transition:
 *   - Copies all columns from `src_state[src_idx]` to `dst_state[dst_idx]`
 *   - Swap-removes `src_idx` in `src_state`, updating `dense_to_slot` & `slots[moved].dense_idx`
 *   - Keeps `h` valid with the same `(slot, gen)` and conserves `total_live`!
 */
static inline int zc_table_move_state(
    ZcStateTable *tbl,
    ZcRowHandle h,
    uint32_t dst_state
) {
    ZcSlotMeta       *meta;
    uint32_t          src_state;
    uint32_t          src_idx;
    uint32_t          dst_idx;
    uint32_t          c;
    ZcStatePartition *src_part;
    ZcStatePartition *dst_part;

    ZC_TABLE_SETTLE(tbl);
    if (tbl == NULL || dst_state >= tbl->num_states) {
        return ZC_TABLE_ERR_ARG;
    }
    if (!zc_table_is_valid(tbl, h)) {
        return ZC_TABLE_ERR_INVALID_HANDLE;
    }

    meta      = &tbl->slots[h.slot];
    src_state = (uint32_t)meta->state;
    if (src_state == dst_state) {
        return ZC_TABLE_OK;
    }

    src_part = &tbl->states[src_state];
    dst_part = &tbl->states[dst_state];
    if (dst_part->count >= dst_part->cap) {
        return ZC_TABLE_ERR_FULL;
    }

    src_idx = meta->dense_idx;
    dst_idx = dst_part->count++;
    zc_table_dense_to_slot_ptr(tbl, dst_state)[dst_idx] = h.slot;

    for (c = 0u; c < tbl->num_cols; ++c) {
        size_t esz = (size_t)tbl->cols[c].elem_size;
        memcpy(
            zc_table_col_bytes_ptr(tbl, dst_state, c) + (size_t)dst_idx * esz,
            zc_table_col_bytes_cptr(tbl, src_state, c) + (size_t)src_idx * esz,
            esz
        );
        zc_table_mark_dirty(tbl, dst_state, c, dst_idx);
    }
    (void)src_part;

    zc_table_swap_remove_from_partition(tbl, src_state, src_idx);

    meta->state     = (uint8_t)dst_state;
    meta->dense_idx = dst_idx;
    return ZC_TABLE_OK;
}

/* =========================================================================
 * Strict-Aliasing Safe Column Read / Write Accessors (memcpy-only)
 * ========================================================================= */

static inline int zc_table_set_col(
    ZcStateTable *tbl,
    ZcRowHandle h,
    uint32_t col,
    const void *val_ptr
) {
    const ZcSlotMeta *meta;
    size_t            esz;

    if (tbl == NULL || val_ptr == NULL || col >= tbl->num_cols) {
        return ZC_TABLE_ERR_ARG;
    }
    if (!zc_table_is_valid(tbl, h)) {
        return ZC_TABLE_ERR_INVALID_HANDLE;
    }
    meta = &tbl->slots[h.slot];
    esz  = (size_t)tbl->cols[col].elem_size;
#ifdef ZC_TABLE_LAZY
    if (zc_table_is_lazy(tbl, (uint32_t)meta->state, col)) {
        return zc_table_set_dense_col(tbl, (uint32_t)meta->state, col, meta->dense_idx, val_ptr);
    }
#endif
    memcpy(
        zc_table_col_bytes_ptr(tbl, (uint32_t)meta->state, col) + (size_t)meta->dense_idx * esz,
        val_ptr,
        esz
    );
    zc_table_mark_dirty(tbl, (uint32_t)meta->state, col, meta->dense_idx);
    return ZC_TABLE_OK;
}

static inline int zc_table_get_col(
    const ZcStateTable *tbl,
    ZcRowHandle h,
    uint32_t col,
    void *out_val_ptr
) {
    const ZcSlotMeta *meta;
    size_t            esz;

    if (tbl == NULL || out_val_ptr == NULL || col >= tbl->num_cols) {
        return ZC_TABLE_ERR_ARG;
    }
    if (!zc_table_is_valid(tbl, h)) {
        return ZC_TABLE_ERR_INVALID_HANDLE;
    }
    meta = &tbl->slots[h.slot];
    esz  = (size_t)tbl->cols[col].elem_size;
#ifdef ZC_TABLE_LAZY
    if (zc_table_is_lazy(tbl, (uint32_t)meta->state, col)) {
        return zc_table_get_dense_col(tbl, (uint32_t)meta->state, col, meta->dense_idx, out_val_ptr);
    }
#endif
    memcpy(
        out_val_ptr,
        zc_table_col_bytes_cptr(tbl, (uint32_t)meta->state, col) + (size_t)meta->dense_idx * esz,
        esz
    );
    return ZC_TABLE_OK;
}

/* Dense access for code that knows `tbl` holds no situations. */
static inline int zc_table_set_raw_sized(
    ZcStateTable *tbl, uint32_t state, uint32_t col, uint32_t dense_idx, const void *val_ptr, size_t esz
) {
    if (tbl == NULL || val_ptr == NULL || state >= tbl->num_states ||
        col >= tbl->num_cols || dense_idx >= tbl->states[state].count) {
        return ZC_TABLE_ERR_ARG;
    }
    memcpy(tbl->arena_base + tbl->states[state].col_data_off[col] + (size_t)dense_idx * esz, val_ptr, esz);
    zc_table_mark_dirty(tbl, state, col, dense_idx);
    return ZC_TABLE_OK;
}

static inline int zc_table_set_dense_raw(
    ZcStateTable *tbl, uint32_t state, uint32_t col, uint32_t dense_idx, const void *val_ptr
) {
    if (tbl == NULL || col >= tbl->num_cols) {
        return ZC_TABLE_ERR_ARG;
    }
    return zc_table_set_raw_sized(tbl, state, col, dense_idx, val_ptr, (size_t)tbl->cols[col].elem_size);
}

static inline int zc_table_get_raw_sized(
    const ZcStateTable *tbl, uint32_t state, uint32_t col, uint32_t dense_idx, void *out_val_ptr, size_t esz
) {
    if (tbl == NULL || out_val_ptr == NULL || state >= tbl->num_states ||
        col >= tbl->num_cols || dense_idx >= tbl->states[state].count) {
        return ZC_TABLE_ERR_ARG;
    }
    memcpy(out_val_ptr, tbl->arena_base + tbl->states[state].col_data_off[col] + (size_t)dense_idx * esz, esz);
    return ZC_TABLE_OK;
}

static inline int zc_table_get_dense_raw(
    const ZcStateTable *tbl, uint32_t state, uint32_t col, uint32_t dense_idx, void *out_val_ptr
) {
    if (tbl == NULL || col >= tbl->num_cols) {
        return ZC_TABLE_ERR_ARG;
    }
    return zc_table_get_raw_sized(tbl, state, col, dense_idx, out_val_ptr, (size_t)tbl->cols[col].elem_size);
}

#ifdef ZC_TABLE_LAZY
/* A row changed on its own moves to a situation of its own. */
static inline bool zc_table_lazy_split(
    ZcStateTable *tbl, uint32_t col, uint32_t dense_idx, const void *val_ptr
) {
    ZcTableLazy  *lz = tbl->lazy;
    ZcStateTable *sh = lz->shadow;
    uint32_t      st = lz->state;
    uint32_t      from = lz->ids[dense_idx];
    uint32_t      to = sh->states[st].count;
    uint32_t      c;
    if (to >= sh->max_rows) {
        zc_table_settle(tbl);
        return false;
    }
    for (c = 0u; c < sh->num_cols; ++c) {
        if (((lz->group >> c) & 1u) != 0u) {
            size_t   esz = (size_t)sh->cols[c].elem_size;
            uint8_t *data = zc_table_col_bytes_ptr(sh, st, c);
            memcpy(data + (size_t)to * esz, data + (size_t)from * esz, esz);
            if ((zc_table_dirty_bits_cptr(sh, st, c)[from >> 6u] >> (from & 63u)) & 1u) {
                zc_table_mark_dirty(sh, st, c, to);
            } else {
                zc_table_unmark_dirty(sh, st, c, to);
            }
        }
    }
    memcpy(zc_table_col_bytes_ptr(sh, st, col) + (size_t)to * (size_t)sh->cols[col].elem_size,
           val_ptr, (size_t)sh->cols[col].elem_size);
    zc_table_mark_dirty(sh, st, col, to);
    sh->states[st].count = to + 1u;
    lz->ids[dense_idx] = to;
    return true;
}
#endif

/* `esz` is the column's element size. Generated accessors know it when they are
 * compiled, and a cell is then a store and not a call to memcpy. */
static inline int zc_table_set_dense_sized(
    ZcStateTable *tbl,
    uint32_t state,
    uint32_t col,
    uint32_t dense_idx,
    const void *val_ptr,
    size_t esz
) {
    if (tbl == NULL || val_ptr == NULL || state >= tbl->num_states ||
        col >= tbl->num_cols || dense_idx >= tbl->states[state].count) {
        return ZC_TABLE_ERR_ARG;
    }
#ifdef ZC_TABLE_LAZY
    if (zc_table_is_lazy(tbl, state, col) && zc_table_lazy_split(tbl, col, dense_idx, val_ptr)) {
        return ZC_TABLE_OK;
    }
#endif
    memcpy(tbl->arena_base + tbl->states[state].col_data_off[col] + (size_t)dense_idx * esz, val_ptr, esz);
    zc_table_mark_dirty(tbl, state, col, dense_idx);
    return ZC_TABLE_OK;
}

static inline int zc_table_set_dense_col(
    ZcStateTable *tbl,
    uint32_t state,
    uint32_t col,
    uint32_t dense_idx,
    const void *val_ptr
) {
    if (tbl == NULL || col >= tbl->num_cols) {
        return ZC_TABLE_ERR_ARG;
    }
    return zc_table_set_dense_sized(tbl, state, col, dense_idx, val_ptr, (size_t)tbl->cols[col].elem_size);
}

static inline int zc_table_get_dense_sized(
    const ZcStateTable *tbl,
    uint32_t state,
    uint32_t col,
    uint32_t dense_idx,
    void *out_val_ptr,
    size_t esz
) {
    if (tbl == NULL || out_val_ptr == NULL || state >= tbl->num_states ||
        col >= tbl->num_cols || dense_idx >= tbl->states[state].count) {
        return ZC_TABLE_ERR_ARG;
    }
#ifdef ZC_TABLE_LAZY
    if (zc_table_is_lazy(tbl, state, col)) {
        const ZcTableLazy *lz = tbl->lazy;
        memcpy(out_val_ptr,
               zc_table_col_bytes_cptr(lz->shadow, state, col) + (size_t)lz->ids[dense_idx] * esz, esz);
        return ZC_TABLE_OK;
    }
#endif
    memcpy(out_val_ptr, tbl->arena_base + tbl->states[state].col_data_off[col] + (size_t)dense_idx * esz, esz);
    return ZC_TABLE_OK;
}

static inline int zc_table_get_dense_col(
    const ZcStateTable *tbl,
    uint32_t state,
    uint32_t col,
    uint32_t dense_idx,
    void *out_val_ptr
) {
    if (tbl == NULL || col >= tbl->num_cols) {
        return ZC_TABLE_ERR_ARG;
    }
    return zc_table_get_dense_sized(tbl, state, col, dense_idx, out_val_ptr, (size_t)tbl->cols[col].elem_size);
}

static inline int zc_table_set_i64(
    ZcStateTable *tbl, ZcRowHandle h, uint32_t col, int64_t val
) {
    return zc_table_set_col(tbl, h, col, &val);
}

static inline int zc_table_get_i64(
    const ZcStateTable *tbl, ZcRowHandle h, uint32_t col, int64_t *out_val
) {
    return zc_table_get_col(tbl, h, col, out_val);
}

static inline int zc_table_set_dense_i64(
    ZcStateTable *tbl, uint32_t state, uint32_t col, uint32_t dense_idx, int64_t val
) {
    return zc_table_set_dense_col(tbl, state, col, dense_idx, &val);
}

static inline int64_t zc_table_get_dense_i64(
    const ZcStateTable *tbl, uint32_t state, uint32_t col, uint32_t dense_idx
) {
    int64_t v = 0;
    (void)zc_table_get_dense_col(tbl, state, col, dense_idx, &v);
    return v;
}

static inline int zc_table_set_u64(
    ZcStateTable *tbl, ZcRowHandle h, uint32_t col, uint64_t val
) {
    return zc_table_set_col(tbl, h, col, &val);
}

static inline int zc_table_get_u64(
    const ZcStateTable *tbl, ZcRowHandle h, uint32_t col, uint64_t *out_val
) {
    return zc_table_get_col(tbl, h, col, out_val);
}

static inline int zc_table_set_i32(
    ZcStateTable *tbl, ZcRowHandle h, uint32_t col, int32_t val
) {
    return zc_table_set_col(tbl, h, col, &val);
}

static inline int zc_table_get_i32(
    const ZcStateTable *tbl, ZcRowHandle h, uint32_t col, int32_t *out_val
) {
    return zc_table_get_col(tbl, h, col, out_val);
}

/* =========================================================================
 * First-Class Time: Snapshot, Restore, Diff, Apply Patch, Fork, Equality
 * ========================================================================= */

static inline bool zc_table_layout_matches_snap(
    const ZcStateTable *tbl,
    const ZcTableSnapshot *snap
) {
    uint32_t c;
    if (tbl == NULL || snap == NULL) {
        return false;
    }
    if (tbl->max_rows != snap->max_rows ||
        tbl->num_states != snap->num_states ||
        tbl->num_cols != snap->num_cols ||
        tbl->arena_bytes != snap->data_bytes) {
        return false;
    }
    for (c = 0u; c < tbl->num_cols; ++c) {
        if (tbl->cols[c].elem_size != snap->cols[c].elem_size ||
            tbl->cols[c].elem_align != snap->cols[c].elem_align) {
            return false;
        }
    }
    return true;
}

/* The number of what `tbl` holds now, giving it one if it has none. */
static inline uint64_t zc_table_name_contents(const ZcStateTable *tbl) {
    ZcStateTable *named = (ZcStateTable *)(uintptr_t)tbl;
    if (named->content_id == 0u) {
        named->content_id = zc_table_new_content_id();
    }
    return named->content_id;
}

static inline int zc_table_snapshot(
    const ZcStateTable *tbl,
    ZcTableSnapshot *snap,
    uint8_t *buf,
    size_t buf_bytes
) {
    uint32_t s;
    uint32_t c;

    ZC_TABLE_SETTLE(tbl);
    if (tbl == NULL || snap == NULL || buf == NULL || tbl->arena_base == NULL) {
        return ZC_TABLE_ERR_ARG;
    }
    if (buf_bytes < tbl->arena_bytes) {
        return ZC_TABLE_ERR_BOUNDS;
    }

    memset(snap, 0, sizeof(*snap));
    snap->max_rows       = tbl->max_rows;
    snap->num_states     = tbl->num_states;
    snap->num_cols       = tbl->num_cols;
    snap->total_live     = tbl->total_live;
    snap->free_count     = tbl->free_count;
    snap->dirty_words    = tbl->dirty_words;
    snap->dirty_epoch    = tbl->dirty_epoch;
    snap->content_id     = zc_table_name_contents(tbl);
    snap->data           = buf;
    snap->data_bytes     = tbl->arena_bytes;
    snap->slots_off      = (size_t)((const uint8_t *)tbl->slots - tbl->arena_base);
    snap->free_stack_off = (size_t)((const uint8_t *)tbl->free_stack - tbl->arena_base);

    for (c = 0u; c < tbl->num_cols; ++c) {
        snap->cols[c] = tbl->cols[c];
    }
    for (s = 0u; s < tbl->num_states; ++s) {
        snap->state_counts[s]      = tbl->states[s].count;
        snap->dense_to_slot_off[s] = tbl->states[s].dense_to_slot_off;
        for (c = 0u; c < tbl->num_cols; ++c) {
            snap->state_dirty_counts[s][c] = tbl->states[s].dirty_count[c];
            snap->col_data_off[s][c]       = tbl->states[s].col_data_off[c];
        }
    }

    memcpy(buf, tbl->arena_base, tbl->arena_bytes);
    return ZC_TABLE_OK;
}

static inline int zc_table_snapshot_and_clear_dirty(
    ZcStateTable *tbl,
    ZcTableSnapshot *snap,
    uint8_t *buf,
    size_t buf_bytes
) {
    if (tbl == NULL) {
        return ZC_TABLE_ERR_ARG;
    }
    zc_table_clear_all_dirty(tbl);
    return zc_table_snapshot(tbl, snap, buf, buf_bytes);
}

static inline int zc_table_restore(
    ZcStateTable *tbl,
    const ZcTableSnapshot *snap
) {
    uint32_t s;
    uint32_t c;

    ZC_TABLE_SETTLE(tbl);
    if (tbl == NULL || snap == NULL || snap->data == NULL || tbl->arena_base == NULL) {
        return ZC_TABLE_ERR_ARG;
    }
    if (!zc_table_layout_matches_snap(tbl, snap)) {
        return ZC_TABLE_ERR_LAYOUT_MISMATCH;
    }

    memcpy(tbl->arena_base, snap->data, tbl->arena_bytes);
    tbl->total_live  = snap->total_live;
    tbl->free_count  = snap->free_count;
    tbl->dirty_epoch = snap->dirty_epoch;
    tbl->content_id  = snap->content_id;

    for (s = 0u; s < tbl->num_states; ++s) {
        tbl->states[s].count = snap->state_counts[s];
        for (c = 0u; c < tbl->num_cols; ++c) {
            tbl->states[s].dirty_count[c] = snap->state_dirty_counts[s][c];
            tbl->states[s].marked[c] = 0u;
        }
    }
    return ZC_TABLE_OK;
}

static inline int zc_table_fork(
    const ZcStateTable *src_tbl,
    ZcStateTable *dst_tbl
) {
    uint32_t s;
    uint32_t c;

    ZC_TABLE_SETTLE(src_tbl);
    ZC_TABLE_SETTLE(dst_tbl);
    if (src_tbl == NULL || dst_tbl == NULL ||
        src_tbl->arena_base == NULL || dst_tbl->arena_base == NULL) {
        return ZC_TABLE_ERR_ARG;
    }
    if (src_tbl == dst_tbl) {
        return ZC_TABLE_OK;
    }
    if (src_tbl->max_rows != dst_tbl->max_rows ||
        src_tbl->num_states != dst_tbl->num_states ||
        src_tbl->num_cols != dst_tbl->num_cols ||
        src_tbl->arena_bytes != dst_tbl->arena_bytes) {
        return ZC_TABLE_ERR_LAYOUT_MISMATCH;
    }
    for (c = 0u; c < src_tbl->num_cols; ++c) {
        if (src_tbl->cols[c].elem_size != dst_tbl->cols[c].elem_size ||
            src_tbl->cols[c].elem_align != dst_tbl->cols[c].elem_align) {
            return ZC_TABLE_ERR_LAYOUT_MISMATCH;
        }
    }

    memcpy(dst_tbl->arena_base, src_tbl->arena_base, src_tbl->arena_bytes);
    dst_tbl->total_live  = src_tbl->total_live;
    dst_tbl->free_count  = src_tbl->free_count;
    dst_tbl->dirty_epoch = src_tbl->dirty_epoch;
    dst_tbl->content_id  = zc_table_name_contents(src_tbl);

    for (s = 0u; s < src_tbl->num_states; ++s) {
        dst_tbl->states[s].count = src_tbl->states[s].count;
        for (c = 0u; c < src_tbl->num_cols; ++c) {
            dst_tbl->states[s].dirty_count[c] = src_tbl->states[s].dirty_count[c];
            dst_tbl->states[s].marked[c] = src_tbl->states[s].marked[c];
        }
    }
    return ZC_TABLE_OK;
}

static inline size_t zc_table_patch_required_bytes(
    uint32_t max_rows,
    uint32_t num_states,
    uint32_t max_cell_deltas
) {
    size_t off = 0u;
    if (max_rows == 0u || num_states == 0u || num_states > ZC_TABLE_MAX_STATES) {
        return 0u;
    }
    off = zc_table_align_up(off, 8u) + (size_t)max_rows * sizeof(ZcTableSlotDelta);
    off = zc_table_align_up(off, 4u) + (size_t)max_rows * sizeof(ZcTableU32Delta);
    off = zc_table_align_up(off, 4u) +
          (size_t)num_states * (size_t)max_rows * sizeof(ZcTableU32Delta);
    off = zc_table_align_up(off, 8u) + (size_t)max_cell_deltas * sizeof(ZcTableCellDelta);
    off = zc_table_align_up(off, 8u) + 8u; /* alignment headroom */
    return off;
}

static inline int zc_table_patch_init(
    ZcTablePatch *patch,
    uint32_t max_rows,
    uint32_t num_states,
    uint32_t max_cell_deltas,
    uint8_t *backing,
    size_t backing_bytes
) {
    size_t    req;
    size_t    off = 0u;
    uintptr_t raw_addr;
    size_t    align_pad;
    uint8_t  *abuf;
    uint32_t  s;

    if (patch == NULL || backing == NULL || max_rows == 0u ||
        num_states == 0u || num_states > ZC_TABLE_MAX_STATES) {
        return ZC_TABLE_ERR_ARG;
    }
    req = zc_table_patch_required_bytes(max_rows, num_states, max_cell_deltas);
    if (req == 0u || backing_bytes < req) {
        return ZC_TABLE_ERR_BOUNDS;
    }

    raw_addr  = (uintptr_t)backing;
    align_pad = (size_t)(((raw_addr + 7u) & ~(uintptr_t)7u) - raw_addr);
    abuf      = backing + align_pad;

    memset(patch, 0, sizeof(*patch));
    patch->max_rows            = max_rows;
    patch->num_states          = num_states;
    patch->slot_delta_cap      = max_rows;
    patch->free_delta_cap      = max_rows;
    patch->dense_map_delta_cap = max_rows;
    patch->cell_delta_cap      = max_cell_deltas;

    off = zc_table_align_up(off, 8u);
    patch->slot_deltas = (ZcTableSlotDelta *)(void *)(abuf + off);
    off += (size_t)max_rows * sizeof(ZcTableSlotDelta);

    off = zc_table_align_up(off, 4u);
    patch->free_deltas = (ZcTableU32Delta *)(void *)(abuf + off);
    off += (size_t)max_rows * sizeof(ZcTableU32Delta);

    off = zc_table_align_up(off, 4u);
    patch->dense_map_deltas = (ZcTableU32Delta *)(void *)(abuf + off);
    off += (size_t)num_states * (size_t)max_rows * sizeof(ZcTableU32Delta);
    (void)s;

    off = zc_table_align_up(off, 8u);
    patch->cell_deltas = (ZcTableCellDelta *)(void *)(abuf + off);
    return ZC_TABLE_OK;
}

static inline int zc_table_diff_emit_cell(
    ZcTablePatch *out_patch,
    uint32_t state,
    uint32_t col,
    uint32_t dense_idx,
    const uint8_t *cur_ptr,
    size_t esz
) {
    ZcTableCellDelta *cd;
    if (out_patch->cell_delta_count >= out_patch->cell_delta_cap) {
        return ZC_TABLE_ERR_FULL;
    }
    cd            = &out_patch->cell_deltas[out_patch->cell_delta_count++];
    cd->state     = (uint8_t)state;
    cd->col       = (uint8_t)col;
    cd->elem_size = (uint16_t)esz;
    cd->dense_idx = dense_idx;
    memset(cd->bytes, 0, sizeof(cd->bytes));
    memcpy(cd->bytes, cur_ptr, esz);
    return ZC_TABLE_OK;
}

/**
 * Compute compact exact diff `base_snap -> cur_tbl` into `out_patch`.
 * Uses per-column `dirty_bits` (`ctz64`) when valid (with automatic dense fallback
 * or full compare when `dirty_valid == 0`), guaranteeing:
 *   apply_patch(base, diff(base, cur)) == cur  (bit-exact across spawns, despawns,
 *   state transitions, and column updates!).
 */
static inline int zc_table_diff(
    const ZcTableSnapshot *base_snap,
    const ZcStateTable *cur_tbl,
    ZcTablePatch *out_patch
) {
    uint32_t i;
    uint32_t s;
    uint32_t c;
    const uint8_t *base_slots_raw;
    const uint8_t *base_free_raw;

    ZC_TABLE_SETTLE(cur_tbl);
    if (base_snap == NULL || cur_tbl == NULL || out_patch == NULL) {
        return ZC_TABLE_ERR_ARG;
    }
    if (!zc_table_layout_matches_snap(cur_tbl, base_snap)) {
        return ZC_TABLE_ERR_LAYOUT_MISMATCH;
    }
    if (out_patch->max_rows < cur_tbl->max_rows ||
        out_patch->num_states < cur_tbl->num_states) {
        return ZC_TABLE_ERR_BOUNDS;
    }

    out_patch->base_id          = base_snap->content_id;
    out_patch->result_id        = zc_table_name_contents(cur_tbl);
    out_patch->num_cols         = cur_tbl->num_cols;
    out_patch->new_total_live   = cur_tbl->total_live;
    out_patch->new_free_count   = cur_tbl->free_count;
    out_patch->slot_delta_count = 0u;
    out_patch->free_delta_count = 0u;
    out_patch->cell_delta_count = 0u;

    base_slots_raw = base_snap->data + base_snap->slots_off;
    base_free_raw  = base_snap->data + base_snap->free_stack_off;

    /* 1. Changed slot metadata */
    for (i = 0u; i < cur_tbl->max_rows; ++i) {
        ZcSlotMeta bmeta;
        memcpy(&bmeta, base_slots_raw + (size_t)i * sizeof(ZcSlotMeta), sizeof(ZcSlotMeta));
        if (bmeta.gen != cur_tbl->slots[i].gen ||
            bmeta.dense_idx != cur_tbl->slots[i].dense_idx ||
            bmeta.state != cur_tbl->slots[i].state ||
            bmeta.alive != cur_tbl->slots[i].alive) {
            if (out_patch->slot_delta_count >= out_patch->slot_delta_cap) {
                return ZC_TABLE_ERR_FULL;
            }
            out_patch->slot_deltas[out_patch->slot_delta_count].slot = i;
            out_patch->slot_deltas[out_patch->slot_delta_count].meta = cur_tbl->slots[i];
            out_patch->slot_delta_count++;
        }
    }

    /* 2. Changed active free_stack entries */
    for (i = 0u; i < cur_tbl->free_count; ++i) {
        uint32_t bval = 0u;
        memcpy(&bval, base_free_raw + (size_t)i * sizeof(uint32_t), sizeof(uint32_t));
        if (i >= base_snap->free_count || bval != cur_tbl->free_stack[i]) {
            if (out_patch->free_delta_count >= out_patch->free_delta_cap) {
                return ZC_TABLE_ERR_FULL;
            }
            out_patch->free_deltas[out_patch->free_delta_count].index = i;
            out_patch->free_deltas[out_patch->free_delta_count].value = cur_tbl->free_stack[i];
            out_patch->free_delta_count++;
        }
    }

    /* 3. Per-state dense_to_slot & column cell deltas */
    for (s = 0u; s < cur_tbl->num_states; ++s) {
        uint32_t       cur_cnt  = cur_tbl->states[s].count;
        uint32_t       base_cnt = base_snap->state_counts[s];
        const uint8_t *base_d2s = base_snap->data + base_snap->dense_to_slot_off[s];

        out_patch->new_state_counts[s]      = cur_cnt;
        out_patch->dense_map_delta_count[s] = 0u;

        const uint32_t *cur_d2s = zc_table_dense_to_slot_cptr(cur_tbl, s);
        ZcTableU32Delta *s_dmap = out_patch->dense_map_deltas +
                                  (size_t)s * (size_t)out_patch->dense_map_delta_cap;
        for (i = 0u; i < cur_cnt; ++i) {
            uint32_t bslot = 0u;
            memcpy(&bslot, base_d2s + (size_t)i * sizeof(uint32_t), sizeof(uint32_t));
            if (i >= base_cnt || bslot != cur_d2s[i]) {
                if (out_patch->dense_map_delta_count[s] >= out_patch->dense_map_delta_cap) {
                    return ZC_TABLE_ERR_FULL;
                }
                s_dmap[out_patch->dense_map_delta_count[s]].index = i;
                s_dmap[out_patch->dense_map_delta_count[s]].value = cur_d2s[i];
                out_patch->dense_map_delta_count[s]++;
            }
        }

        for (c = 0u; c < cur_tbl->num_cols; ++c) {
            size_t         esz      = (size_t)cur_tbl->cols[c].elem_size;
            const uint8_t *base_col = base_snap->data + base_snap->col_data_off[s][c];
            const uint8_t *cur_col  = zc_table_col_bytes_cptr(cur_tbl, s, c);

            if (cur_tbl->dirty_epoch == base_snap->dirty_epoch &&
                !zc_table_should_dense_scan(cur_tbl, s, c)) {
                /* Sparse ctz64 scan over dirty bits */
                const uint64_t *words  = zc_table_dirty_bits_cptr(cur_tbl, s, c);
                uint32_t        nwords = (cur_cnt + 63u) / 64u;
                uint32_t        w;
                for (w = 0u; w < nwords; ++w) {
                    uint64_t bits = words[w];
                    while (bits != 0u) {
                        uint32_t bit = zc_table_ctz64(bits);
                        uint32_t idx = (w << 6u) + bit;
                        bits &= (bits - UINT64_C(1));
                        if (idx < cur_cnt) {
                            const uint8_t *cp = cur_col + (size_t)idx * esz;
                            const uint8_t *bp = base_col + (size_t)idx * esz;
                            if (idx >= base_cnt || memcmp(cp, bp, esz) != 0) {
                                int rc = zc_table_diff_emit_cell(out_patch, s, c, idx, cp, esz);
                                if (rc != ZC_TABLE_OK) {
                                    return rc;
                                }
                            }
                        }
                    }
                }
            } else {
                /* Dense scan fallback (>35% dirty or dirty_valid == 0) */
                for (i = 0u; i < cur_cnt; ++i) {
                    const uint8_t *cp = cur_col + (size_t)i * esz;
                    const uint8_t *bp = base_col + (size_t)i * esz;
                    if (i >= base_cnt || memcmp(cp, bp, esz) != 0) {
                        int rc = zc_table_diff_emit_cell(out_patch, s, c, i, cp, esz);
                        if (rc != ZC_TABLE_OK) {
                            return rc;
                        }
                    }
                }
            }
        }
    }

    return ZC_TABLE_OK;
}

static inline int zc_table_apply_patch(
    ZcStateTable *tbl,
    const ZcTablePatch *patch
) {
    uint32_t i;
    uint32_t s;

    ZC_TABLE_SETTLE(tbl);
    if (tbl == NULL || patch == NULL) {
        return ZC_TABLE_ERR_ARG;
    }
    if (patch->num_states != tbl->num_states || patch->num_cols != tbl->num_cols ||
        patch->max_rows != tbl->max_rows) {
        return ZC_TABLE_ERR_LAYOUT_MISMATCH;
    }
    /* A patch lists what changed: on other rows than its own it would leave some
     * twice and lose others. Refused before anything is written. */
    if (tbl->content_id == 0u || tbl->content_id != patch->base_id) {
        return ZC_TABLE_ERR_WRONG_BASE;
    }

    tbl->content_id = 0u; /* half written, should the patch be bad */
    tbl->total_live = patch->new_total_live;
    tbl->free_count = patch->new_free_count;

    for (i = 0u; i < patch->slot_delta_count; ++i) {
        uint32_t sl = patch->slot_deltas[i].slot;
        if (sl >= tbl->max_rows) {
            return ZC_TABLE_ERR_BOUNDS;
        }
        tbl->slots[sl] = patch->slot_deltas[i].meta;
    }

    for (i = 0u; i < patch->free_delta_count; ++i) {
        uint32_t idx = patch->free_deltas[i].index;
        if (idx >= tbl->max_rows) {
            return ZC_TABLE_ERR_BOUNDS;
        }
        tbl->free_stack[idx] = patch->free_deltas[i].value;
    }

    for (s = 0u; s < tbl->num_states; ++s) {
        const ZcTableU32Delta *s_dmap = patch->dense_map_deltas +
                                        (size_t)s * (size_t)patch->dense_map_delta_cap;
        uint32_t *d2s = zc_table_dense_to_slot_ptr(tbl, s);
        tbl->states[s].count = patch->new_state_counts[s];
        for (i = 0u; i < patch->dense_map_delta_count[s]; ++i) {
            uint32_t idx = s_dmap[i].index;
            if (idx >= tbl->states[s].cap) {
                return ZC_TABLE_ERR_BOUNDS;
            }
            d2s[idx] = s_dmap[i].value;
        }
    }

    for (i = 0u; i < patch->cell_delta_count; ++i) {
        const ZcTableCellDelta *cd = &patch->cell_deltas[i];
        size_t                  esz;
        if (cd->state >= tbl->num_states || cd->col >= tbl->num_cols ||
            cd->dense_idx >= tbl->states[cd->state].count) {
            return ZC_TABLE_ERR_BOUNDS;
        }
        esz = (size_t)tbl->cols[cd->col].elem_size;
        if ((size_t)cd->elem_size != esz) {
            return ZC_TABLE_ERR_LAYOUT_MISMATCH;
        }
        memcpy(
            zc_table_col_bytes_ptr(tbl, (uint32_t)cd->state, (uint32_t)cd->col) +
                (size_t)cd->dense_idx * esz,
            cd->bytes,
            esz
        );
        zc_table_mark_dirty(tbl, (uint32_t)cd->state, (uint32_t)cd->col, cd->dense_idx);
    }

    tbl->content_id = patch->result_id;
    return ZC_TABLE_OK;
}

static inline bool zc_table_equal(
    const ZcStateTable *a,
    const ZcStateTable *b
) {
    uint32_t i;
    uint32_t s;
    uint32_t c;

    ZC_TABLE_SETTLE(a);
    ZC_TABLE_SETTLE(b);
    if (a == NULL || b == NULL) {
        return false;
    }
    if (a->max_rows != b->max_rows ||
        a->num_states != b->num_states ||
        a->num_cols != b->num_cols ||
        a->total_live != b->total_live ||
        a->free_count != b->free_count) {
        return false;
    }
    for (c = 0u; c < a->num_cols; ++c) {
        if (a->cols[c].elem_size != b->cols[c].elem_size) {
            return false;
        }
    }
    for (i = 0u; i < a->max_rows; ++i) {
        if (a->slots[i].gen != b->slots[i].gen ||
            a->slots[i].dense_idx != b->slots[i].dense_idx ||
            a->slots[i].state != b->slots[i].state ||
            a->slots[i].alive != b->slots[i].alive) {
            return false;
        }
    }
    for (i = 0u; i < a->free_count; ++i) {
        if (a->free_stack[i] != b->free_stack[i]) {
            return false;
        }
    }
    for (s = 0u; s < a->num_states; ++s) {
        uint32_t cnt = a->states[s].count;
        if (cnt != b->states[s].count) {
            return false;
        }
        if (cnt > 0u) {
            if (memcmp(
                    zc_table_dense_to_slot_cptr(a, s),
                    zc_table_dense_to_slot_cptr(b, s),
                    (size_t)cnt * sizeof(uint32_t)
                ) != 0) {
                return false;
            }
            for (c = 0u; c < a->num_cols; ++c) {
                size_t esz = (size_t)a->cols[c].elem_size;
                if (memcmp(
                        zc_table_col_bytes_cptr(a, s, c),
                        zc_table_col_bytes_cptr(b, s, c),
                        (size_t)cnt * esz
                    ) != 0) {
                    return false;
                }
            }
        }
    }
    return true;
}

#ifdef ZC_TABLE_LAZY
/* Write every situation back to its rows and forget the grouping. */
static inline void zc_table_settle(ZcStateTable *tbl) {
    ZcTableLazy  *lz = tbl->lazy;
    ZcStateTable *sh;
    uint32_t      st;
    uint32_t      c;
    uint32_t      i;
    if (lz == NULL) {
        return;
    }
    tbl->lazy = NULL;
    sh = lz->shadow;
    st = lz->state;
    for (c = 0u; c < tbl->num_cols; ++c) {
        const uint64_t *wrote;
        const uint8_t  *from;
        uint8_t        *to;
        size_t          esz;
        if (((lz->group >> c) & 1u) == 0u) {
            continue;
        }
        wrote = zc_table_dirty_bits_cptr(sh, st, c);
        from  = zc_table_col_bytes_cptr(sh, st, c);
        to    = zc_table_col_bytes_ptr(tbl, st, c);
        esz   = (size_t)tbl->cols[c].elem_size;
        for (i = 0u; i < lz->rows; ++i) {
            uint32_t s = lz->ids[i];
            if ((wrote[s >> 6u] >> (s & 63u)) & 1u) {
                memcpy(to + (size_t)i * esz, from + (size_t)s * esz, esz);
                zc_table_mark_dirty(tbl, st, c, i);
            }
        }
    }
    if (lz->uses < lz->need) {
        lz->penalty = lz->penalty > 254u ? 1023u : lz->penalty * 4u + 3u;
    } else {
        lz->penalty = 0u;
    }
    lz->backoff = lz->penalty;
}

/*
 * Before a loop that depends only on the `group` columns of `state`: the
 * situations to run it over, or NULL to run it over the rows. `lz` belongs to
 * the calling loop; a grouping made by another loop that already holds its
 * columns is used as it is.
 */
static inline ZcTableLazy *zc_table_lazy_enter(ZcTableLazy *lz, ZcStateTable *tbl, uint32_t state) {
    ZcTableLazy  *cur = tbl->lazy;
    ZcStateTable *sh;
    uint32_t      n;
    uint32_t      count = 0u;
    uint32_t      mask = lz->index_len - 1u;
    uint32_t      c;
    uint32_t      i;

    if (cur != NULL && cur->state == state && (cur->group & lz->group) == lz->group) {
        /* Rows split off one at a time are merged again by regrouping, once
         * they have doubled the situations and passed half the shadow. */
        uint32_t held = cur->shadow->states[state].count;
        if (held <= cur->base * 2u + 64u || held <= cur->shadow->max_rows / 2u) {
            ++cur->uses;
            return cur;
        }
    } else if (cur != NULL && cur->state == state) {
        lz->group |= cur->group; /* two loops taking turns: hold both sets */
    }
    zc_table_settle(tbl);
    sh = lz->shadow;
    n = tbl->states[state].count;
    if (lz->backoff != 0u) {
        --lz->backoff;
        return NULL;
    }
    if (n < 64u || n > lz->ids_len) {
        return NULL;
    }
    memset(lz->index, 0, (size_t)lz->index_len * sizeof(uint32_t));
    for (i = 0u; i < n; ++i) {
        uint64_t h = UINT64_C(0);
        uint32_t at;
        uint32_t found = 0u;
        for (c = 0u; c < tbl->num_cols; ++c) {
            if (((lz->group >> c) & 1u) != 0u) {
                uint64_t v = UINT64_C(0);
                size_t   esz = (size_t)tbl->cols[c].elem_size;
                memcpy(&v, zc_table_col_bytes_cptr(tbl, state, c) + (size_t)i * esz, esz);
                h = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15);
                h ^= h >> 32;
            }
        }
        at = (uint32_t)(h >> 16) & mask;
        while (lz->index[at] != 0u && found == 0u) {
            uint32_t s = lz->index[at] - 1u;
            found = s + 1u;
            for (c = 0u; c < tbl->num_cols; ++c) {
                if (((lz->group >> c) & 1u) != 0u) {
                    size_t esz = (size_t)tbl->cols[c].elem_size;
                    if (memcmp(zc_table_col_bytes_cptr(sh, state, c) + (size_t)s * esz,
                               zc_table_col_bytes_cptr(tbl, state, c) + (size_t)i * esz, esz) != 0) {
                        found = 0u;
                        break;
                    }
                }
            }
            if (found == 0u) {
                at = (at + 1u) & mask;
            }
        }
        if (found == 0u) {
            if (count == lz->limit) {
                lz->penalty = lz->penalty > 254u ? 1023u : lz->penalty * 4u + 3u;
                lz->backoff = lz->penalty;
                return NULL;
            }
            for (c = 0u; c < tbl->num_cols; ++c) {
                if (((lz->group >> c) & 1u) != 0u) {
                    size_t esz = (size_t)tbl->cols[c].elem_size;
                    memcpy(zc_table_col_bytes_ptr(sh, state, c) + (size_t)count * esz,
                           zc_table_col_bytes_cptr(tbl, state, c) + (size_t)i * esz, esz);
                }
            }
            lz->index[at] = ++count;
            found = count;
        }
        lz->ids[i] = found - 1u;
    }
    for (c = 0u; c < tbl->num_cols; ++c) {
        if (((lz->group >> c) & 1u) != 0u) {
            zc_table_clear_dirty_col(sh, state, c);
        }
    }
    sh->states[state].count = count;
    lz->state = state;
    lz->rows = n;
    lz->base = count;
    lz->uses = 0u;
    tbl->lazy = lz;
    return lz;
}
#endif /* ZC_TABLE_LAZY */

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_TABLE_STATE_H */
