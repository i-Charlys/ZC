// etages.c - essai : entiers u64 logiques, trois rangements.
//   plat64 : colonne u64 ordinaire
//   plat8  : colonne u8 ordinaire (valable seulement si tout tient sur 8 bits)
//   etages : 8 plans d'un octet reserves, masque des plans occupes par bloc
//   blocs  : reserve u64 par bloc, chaque bloc range base + ecarts a la plus
//            petite largeur (0,1,2,4,8 octets), elargi sur place
//
// usage : etages <rangement> <cas> <lignes_log2> [thp]
//   cas : constant | petit | base | negatif | moyen | rare1m | rare10k | rare100 | grand
//   thp : applique MADV_HUGEPAGE partout (sinon : colonnes plates et plan 0
//         en grandes pages, le reste en MADV_NOHUGEPAGE)
#define _GNU_SOURCE
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

#ifndef BLK
#define BLK 4096u
#endif
#define NPLAN 8
#define REP 7

typedef uint16_t __attribute__((may_alias)) a16;
typedef uint32_t __attribute__((may_alias)) a32;
typedef uint64_t __attribute__((may_alias)) a64;

enum { PLAT64, PLAT8, ETAGES, BLOCS };
static int mode, thp_partout;
static size_t N, NB;

static uint64_t *p64;
static uint8_t *p8;
static uint8_t *plan[NPLAN];
static uint8_t *masque;  // etages : bit k = plan k non nul dans le bloc
static uint8_t *bdata;   // blocs  : BLK*8 octets reserves par bloc
typedef struct { int64_t base; uint64_t masque; uint8_t w, dec, rec; } Meta;  // w = octets : 0,1,2,4,8
static Meta *meta;
static size_t rempli;    // nombre de lignes existantes

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e9 + t.tv_nsec;
}

static uint64_t rng_s = 0x9E3779B97F4A7C15ull;
static inline uint64_t rng(void) {
    rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17;
    return rng_s;
}

static void *reserve(size_t n, int huge) {
    size_t al = 2u << 20, len = (n + al - 1) & ~(al - 1);
    uint8_t *m = mmap(NULL, len + al, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(1); }
    m = (uint8_t *)(((uintptr_t)m + al - 1) & ~(al - 1));
    madvise(m, len, (huge || thp_partout) ? MADV_HUGEPAGE : MADV_NOHUGEPAGE);
    return m;
}

static long proc_kb(const char *cle) {
    FILE *f = fopen("/proc/self/status", "r");
    char l[256]; long v = -1;
    while (f && fgets(l, sizeof l, f))
        if (!strncmp(l, cle, strlen(cle))) v = atol(l + strlen(cle) + 1);
    if (f) fclose(f);
    return v;
}

// ---------------------------------------------------------------- acces point
// PG = une page par bloc en largeur 1.
#define PG ((size_t)BLK)
#ifdef PLANS
// plans de pages : la page k du bloc b est dans la region k. La region 0,
// toujours utilisee, est donc contigue comme une colonne u8.
static inline uint8_t *at(size_t b, size_t off) {
    return bdata + (off / PG) * (NB * PG) + b * PG + off % PG;
}
#else
static inline uint8_t *at(size_t b, size_t off) { return bdata + b * PG * 8 + off; }
#endif
static inline uint64_t masque_w(int w) { return w >= 8 ? ~0ull : (1ull << (8 * w)) - 1; }

static inline uint64_t bloc_get(size_t i) {
    const Meta *m = &meta[i / BLK];
    uint64_t x;
    memcpy(&x, at(i / BLK, (i % BLK) << m->dec), 8);  // sans branche
    return (uint64_t)m->base + (x & m->masque);
}

static inline uint64_t lire_ecart(const uint8_t *d, int w, size_t j) {
    switch (w) {
    case 1: return d[j];
    case 2: return ((const a16 *)d)[j];
    case 4: return ((const a32 *)d)[j];
    case 8: return ((const a64 *)d)[j];
    default: return 0;
    }
}
static inline void ecrire_ecart(uint8_t *d, int w, size_t j, uint64_t x) {
    switch (w) {
    case 1: d[j] = (uint8_t)x; break;
    case 2: ((a16 *)d)[j] = (uint16_t)x; break;
    case 4: ((a32 *)d)[j] = (uint32_t)x; break;
    case 8: ((a64 *)d)[j] = x; break;
    default: break;
    }
}

// Change la base et la largeur (jamais plus etroite) du bloc b, sur place,
// de la fin vers le debut.
static void recoder(size_t b, int nw, int64_t nbase, size_t n) {
    Meta *m = &meta[b];
    int w = m->w;
    uint64_t delta = (uint64_t)m->base - (uint64_t)nbase;
    long i = (long)n;
    // cas courants en SIMD quand le bloc est plein et change de largeur
    if (n == BLK && w == 1 && nw == 2) {
        __m256i vd = _mm256_set1_epi16((short)delta);
        for (i = BLK - 16; i >= 0; i -= 16) {
            __m256i v = _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)at(b, i)));
            _mm256_storeu_si256((__m256i *)at(b, 2 * i), _mm256_add_epi16(v, vd));
        }
    } else if (n == BLK && w == 2 && nw == 4) {
        __m256i vd = _mm256_set1_epi32((int)delta);
        for (i = BLK - 8; i >= 0; i -= 8) {
            __m256i v = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)at(b, 2 * i)));
            _mm256_storeu_si256((__m256i *)at(b, 4 * i), _mm256_add_epi32(v, vd));
        }
    } else {
        while (--i >= 0) ecrire_ecart(at(b, (size_t)i * nw), nw, 0, lire_ecart(at(b, (size_t)i * w), w, 0) + delta);
    }
    m->w = (uint8_t)nw;
    m->dec = (uint8_t)(nw ? __builtin_ctz(nw) : 0);
    m->masque = masque_w(nw);
    m->base = nbase;
}

// minimum et maximum exacts des n premieres lignes du bloc
__attribute__((noinline)) static void bornes(size_t b, size_t n, int64_t *lo, int64_t *hi) {
    int w = meta[b].w;
    int64_t base = meta[b].base, mn = INT64_MAX, mx = INT64_MIN;
    for (size_t i = 0; i < n; i++) {
        int64_t v = (int64_t)((uint64_t)base + lire_ecart(at(b, i * w), w, 0));
        if (v < mn) mn = v;
        if (v > mx) mx = v;
    }
    *lo = mn; *hi = mx;
}

static unsigned long long nb_recodages;

// v ne tient pas dans le bloc : nouvelles bornes, nouvelle base, nouvelle largeur.
__attribute__((noinline)) static void recoder_pour(size_t b, int64_t v, size_t n) {
    int64_t lo = v, hi = v;
    if (n) {
        bornes(b, n, &lo, &hi);
        if (v < lo) lo = v;
        if (v > hi) hi = v;
    }
    nb_recodages++;
    uint64_t etendue = (uint64_t)hi - (uint64_t)lo;
    int w = meta[b].w;
    if (n == 0) { recoder(b, w, v, 0); return; }   // premiere ligne : bloc constant
    if (w == 0) w = 1;
    int ancien = w;
    while (w < 8 && etendue > masque_w(w)) w *= 2;
    // apres 8 recodages a la meme largeur, exiger 1/8 de marge : sinon une
    // fenetre qui derive recoderait a chaque pas
    if (w == ancien && meta[b].rec >= 8 && w < 8 && etendue > masque_w(w) - masque_w(w) / 8) w *= 2;
    if (w != ancien) meta[b].rec = 0; else if (meta[b].rec < 255) meta[b].rec++;
    int64_t nbase = 0;
    if (w < 8) {
        uint64_t marge = (masque_w(w) - etendue) / 2;
        nbase = (int64_t)((uint64_t)lo - marge);
        if (nbase > lo) nbase = INT64_MIN;
        if (nbase > INT64_MAX - (int64_t)masque_w(w)) nbase = INT64_MAX - (int64_t)masque_w(w);
    }
    recoder(b, w, nbase, n);
}

static inline void bloc_set(size_t i, uint64_t v) {
    size_t b = i / BLK, j = i % BLK;
    Meta *m = &meta[b];
    if (__builtin_expect(v - (uint64_t)m->base > m->masque, 0)) {
        size_t n = rempli > b * BLK ? rempli - b * BLK : 0;
        recoder_pour(b, (int64_t)v, n > BLK ? BLK : n);
    }
    ecrire_ecart(at(b, j << m->dec), m->w, 0, v - (uint64_t)m->base);
}

static inline uint64_t et_get(size_t i) {
    unsigned m = masque[i / BLK];
    uint64_t v = 0;
    while (m) {
        int k = __builtin_ctz(m);
        v |= (uint64_t)plan[k][i] << (8 * k);
        m &= m - 1;
    }
    return v;
}

static inline void et_set(size_t i, uint64_t v) {
    size_t b = i / BLK;
    unsigned nz = 0;
    for (int k = 0; k < NPLAN; k++)
        if ((v >> (8 * k)) & 0xFF) nz |= 1u << k;
    unsigned m = masque[b] | nz;
    masque[b] = (uint8_t)m;
    while (m) {
        int k = __builtin_ctz(m);
        plan[k][i] = (uint8_t)(v >> (8 * k));
        m &= m - 1;
    }
}

// Ajout a une case : la retenue monte d'etage en etage.
static inline void et_add(size_t i, uint64_t d) {
    size_t b = i / BLK;
    unsigned c = 0;
    for (int k = 0; k < NPLAN && (d || c); k++, d >>= 8) {
        unsigned add = (unsigned)(d & 0xFF) + c;
        if (!add) continue;
        unsigned m = masque[b];
        unsigned old = (m >> k & 1) ? plan[k][i] : 0;
        unsigned s = old + add;
        plan[k][i] = (uint8_t)s;
        masque[b] = (uint8_t)(m | 1u << k);
        c = s >> 8;
    }
}

static inline void bloc_add(size_t i, uint64_t d) { bloc_set(i, bloc_get(i) + d); }

// ---------------------------------------------------------------- noyaux
static inline uint64_t h256(__m256i a) {
    uint64_t t[4];
    _mm256_storeu_si256((__m256i *)t, a);
    return t[0] + t[1] + t[2] + t[3];
}

__attribute__((noinline)) static uint64_t somme_u8(const uint8_t *p, size_t n) {
    __m256i a = _mm256_setzero_si256(), b = a, z = a;
    for (size_t i = 0; i < n; i += 64) {
        a = _mm256_add_epi64(a, _mm256_sad_epu8(_mm256_loadu_si256((const void *)(p + i)), z));
        b = _mm256_add_epi64(b, _mm256_sad_epu8(_mm256_loadu_si256((const void *)(p + i + 32)), z));
    }
    return h256(_mm256_add_epi64(a, b));
}

__attribute__((noinline)) static uint64_t somme_u64(const uint64_t *p, size_t n) {
    __m256i a = _mm256_setzero_si256(), b = a;
    for (size_t i = 0; i < n; i += 8) {
        a = _mm256_add_epi64(a, _mm256_loadu_si256((const void *)(p + i)));
        b = _mm256_add_epi64(b, _mm256_loadu_si256((const void *)(p + i + 4)));
    }
    return h256(_mm256_add_epi64(a, b));
}

__attribute__((noinline)) static uint64_t somme_u16(const uint8_t *p, size_t n) {
    __m256i a = _mm256_setzero_si256(), b = a, z = a;
    for (size_t i = 0; i < n; i += 16) {
        __m256i v = _mm256_loadu_si256((const void *)(p + 2 * i));
        a = _mm256_add_epi32(a, _mm256_unpacklo_epi16(v, z));
        b = _mm256_add_epi32(b, _mm256_unpackhi_epi16(v, z));
    }
    uint32_t t[8], u[8]; uint64_t s = 0;
    _mm256_storeu_si256((void *)t, a); _mm256_storeu_si256((void *)u, b);
    for (int k = 0; k < 8; k++) s += (uint64_t)t[k] + u[k];
    return s;
}

__attribute__((noinline)) static uint64_t somme_u32(const uint8_t *p, size_t n) {
    __m256i a = _mm256_setzero_si256(), b = a, z = a;
    for (size_t i = 0; i < n; i += 8) {
        __m256i v = _mm256_loadu_si256((const void *)(p + 4 * i));
        a = _mm256_add_epi64(a, _mm256_unpacklo_epi32(v, z));
        b = _mm256_add_epi64(b, _mm256_unpackhi_epi32(v, z));
    }
    return h256(_mm256_add_epi64(a, b));
}

static inline uint64_t somme_ecarts(size_t b, int w) {
    uint64_t s = 0;
    for (int k = 0; k < w; k++) {
        const uint8_t *d = at(b, (size_t)k * PG);
        s += w == 1 ? somme_u8(d, PG) : w == 2 ? somme_u16(d, PG / 2) : w == 4 ? somme_u32(d, PG / 4)
           : somme_u64((const uint64_t *)d, PG / 8);
    }
    return s;
}

static uint64_t somme(void) {
    uint64_t s = 0;
    switch (mode) {
    case PLAT64: return somme_u64(p64, N);
    case PLAT8: return somme_u8(p8, N);
    case ETAGES:
        for (size_t b = 0; b < NB; b++) {
            unsigned m = masque[b];
            while (m) {
                int k = __builtin_ctz(m);
                s += somme_u8(plan[k] + b * BLK, BLK) << (8 * k);
                m &= m - 1;
            }
        }
        return s;
    default:
        for (size_t b = 0; b < NB; b++) {
            int w = meta[b].w;
            s += (uint64_t)meta[b].base * BLK + somme_ecarts(b, w);
        }
        return s;
    }
}

// Somme signee qui signale le debordement, comme ZC l'exige.
// plat64 : un controle par ligne. blocs : un controle par bloc, la somme des
// ecarts d'un bloc de largeur <= 4 ne pouvant pas deborder.
__attribute__((noinline)) static int64_t somme_verifiee(int *deb) {
    int64_t s = 0;
    *deb = 0;
    if (mode == PLAT64) {
        for (size_t i = 0; i < N; i++)
            if (__builtin_add_overflow(s, (int64_t)p64[i], &s)) { *deb = 1; return s; }
    } else if (mode == BLOCS) {
        for (size_t b = 0; b < NB; b++) {
            int w = meta[b].w;
            if (w == 8) {
                for (int k = 0; k < 8; k++) {
                    const a64 *q = (const a64 *)at(b, (size_t)k * PG);
                    for (size_t i = 0; i < PG / 8; i++)
                        if (__builtin_add_overflow(s, (int64_t)q[i], &s)) { *deb = 1; return s; }
                }
                continue;
            }
            int64_t t;
            uint64_t e = somme_ecarts(b, w);
            if (__builtin_mul_overflow(meta[b].base, (int64_t)BLK, &t) ||
                __builtin_add_overflow(t, (int64_t)e, &t) ||
                __builtin_add_overflow(s, t, &s)) { *deb = 1; return s; }
        }
    }
    return s;
}

// compte v > t (non signe)
#define CMPGT(bits, x, t) \
    _mm256_xor_si256(_mm256_cmpeq_epi##bits(_mm256_max_epu##bits(x, t), t), _mm256_set1_epi8(-1))

__attribute__((noinline)) static uint64_t filtre_u8(const uint8_t *p, size_t n, uint8_t t) {
    __m256i vt = _mm256_set1_epi8((char)t), a = _mm256_setzero_si256(), z = a, un = _mm256_set1_epi8(1);
    for (size_t i = 0; i < n; i += 32) {
        __m256i x = _mm256_loadu_si256((const void *)(p + i));
        __m256i g = _mm256_and_si256(CMPGT(8, x, vt), un);
        a = _mm256_add_epi64(a, _mm256_sad_epu8(g, z));
    }
    return h256(a);
}
__attribute__((noinline)) static uint64_t filtre_u16(const uint8_t *p, size_t n, uint16_t t) {
    __m256i vt = _mm256_set1_epi16((short)t);
    uint64_t c = 0;
    for (size_t i = 0; i < n; i += 16) {
        __m256i x = _mm256_loadu_si256((const void *)(p + 2 * i));
        c += __builtin_popcount(_mm256_movemask_epi8(CMPGT(16, x, vt)));
    }
    return c / 2;
}
__attribute__((noinline)) static uint64_t filtre_u32(const uint8_t *p, size_t n, uint32_t t) {
    __m256i vt = _mm256_set1_epi32((int)t);
    uint64_t c = 0;
    for (size_t i = 0; i < n; i += 8) {
        __m256i x = _mm256_loadu_si256((const void *)(p + 4 * i));
        c += __builtin_popcount(_mm256_movemask_ps(_mm256_castsi256_ps(CMPGT(32, x, vt))));
    }
    return c;
}
__attribute__((noinline)) static uint64_t filtre_u64(const uint64_t *p, size_t n, uint64_t t) {
    __m256i vt = _mm256_set1_epi64x((long long)t), a = _mm256_setzero_si256();
    for (size_t i = 0; i < n; i += 4) {
        __m256i x = _mm256_loadu_si256((const void *)(p + i));
        a = _mm256_sub_epi64(a, _mm256_cmpgt_epi64(x, vt));
    }
    return h256(a);
}

// Filtre sur etages : comparaison lexicographique du plan haut vers le bas,
// arret des qu'aucune case n'est plus indecise (idee de ByteSlice).
static uint64_t filtre_etages_bloc(size_t b, uint64_t t) {
    unsigned m = masque[b];
    for (int k = NPLAN - 1; k >= 0; k--)  // seuil plus grand que tout le bloc
        if (!(m >> k & 1) && ((t >> (8 * k)) & 0xFF)) {
            if (!(m >> k >> 1)) return 0;
        }
    if (m == 1 && t <= 0xFF) return filtre_u8(plan[0] + b * BLK, BLK, (uint8_t)t);
    uint64_t c = 0;
    for (size_t i = b * BLK; i < (b + 1) * BLK; i += 32) {
        __m256i gt = _mm256_setzero_si256(), eq = _mm256_set1_epi8(-1);
        for (int k = NPLAN - 1; k >= 0; k--) {
            __m256i vt = _mm256_set1_epi8((char)(t >> (8 * k)));
            __m256i x = (m >> k & 1) ? _mm256_loadu_si256((const void *)(plan[k] + i))
                                     : _mm256_setzero_si256();
            if (k == NPLAN - 1) {  // octet de poids fort : ordre signe
                x = _mm256_xor_si256(x, _mm256_set1_epi8((char)0x80));
                vt = _mm256_xor_si256(vt, _mm256_set1_epi8((char)0x80));
            }
            __m256i g = CMPGT(8, x, vt);
            gt = _mm256_or_si256(gt, _mm256_and_si256(eq, g));
            eq = _mm256_and_si256(eq, _mm256_cmpeq_epi8(x, vt));
            if (_mm256_testz_si256(eq, eq)) break;
        }
        c += __builtin_popcount(_mm256_movemask_epi8(gt));
    }
    return c;
}

static uint64_t filtre(uint64_t t) {
    uint64_t c = 0;
    switch (mode) {
    case PLAT64: return filtre_u64(p64, N, t);
    case PLAT8: return t > 255 ? 0 : filtre_u8(p8, N, (uint8_t)t);
    case ETAGES:
        for (size_t b = 0; b < NB; b++) c += filtre_etages_bloc(b, t);
        return c;
    default:
        for (size_t b = 0; b < NB; b++) {
            int w = meta[b].w;
            uint64_t u = t;
            if (w < 8) {
                if ((int64_t)t < meta[b].base) { c += BLK; continue; }
                u = t - (uint64_t)meta[b].base;
                if (u >= meta[b].masque) continue;          // bloc decide sans le lire
            }
            for (int k = 0; k < w; k++) {
                const uint8_t *d = at(b, (size_t)k * PG);
                c += w == 1 ? filtre_u8(d, PG, (uint8_t)u) : w == 2 ? filtre_u16(d, PG / 2, (uint16_t)u)
                   : w == 4 ? filtre_u32(d, PG / 4, (uint32_t)u) : filtre_u64((const uint64_t *)d, PG / 8, u);
            }
        }
        return c;
    }
}

// mises a jour denses. "chaque" : v[i] += y[i], y valant 0 ou 1.
// "tout" : +1 sur toute la colonne.
static uint8_t Y[BLK];

__attribute__((noinline)) static void add_u8(uint8_t *p, const uint8_t *y, size_t n) {
    for (size_t i = 0; i < n; i += 32)
        _mm256_storeu_si256((void *)(p + i), _mm256_add_epi8(_mm256_loadu_si256((void *)(p + i)),
                                                            _mm256_loadu_si256((const void *)(y + i))));
}
__attribute__((noinline)) static void add_u64(uint8_t *p, const uint8_t *y, size_t n) {
    for (size_t i = 0; i < n; i += 4) {
        int x; memcpy(&x, y + i, 4);
        _mm256_storeu_si256((void *)(p + 8 * i), _mm256_add_epi64(_mm256_loadu_si256((void *)(p + 8 * i)),
            _mm256_cvtepu8_epi64(_mm_cvtsi32_si128(x))));
    }
}
// Ajoute y aux n ecarts et dit si l'un d'eux a deborde (s < ancien).
#define NOYAUX(bits, pas, charge_y)                                                          \
__attribute__((noinline)) static int ajoute_u##bits(uint8_t *p, const uint8_t *y, size_t n) { \
    __m256i ok = _mm256_set1_epi8(-1);                                                       \
    for (size_t i = 0; i < n; i += pas) {                                                    \
        __m256i o = _mm256_loadu_si256((const void *)(p + i * (bits / 8)));                  \
        __m256i r = _mm256_add_epi##bits(o, charge_y);                                       \
        ok = _mm256_and_si256(ok, _mm256_cmpeq_epi##bits(_mm256_max_epu##bits(r, o), r));    \
        _mm256_storeu_si256((void *)(p + i * (bits / 8)), r);                                \
    }                                                                                        \
    return _mm256_movemask_epi8(ok) != -1;                                                   \
}                                                                                            \
__attribute__((noinline)) static void retire_u##bits(uint8_t *p, const uint8_t *y, size_t n) { \
    for (size_t i = 0; i < n; i += pas)                                                      \
        _mm256_storeu_si256((void *)(p + i * (bits / 8)), _mm256_sub_epi##bits(              \
            _mm256_loadu_si256((const void *)(p + i * (bits / 8))), charge_y));              \
}
NOYAUX(8, 32, _mm256_loadu_si256((const void *)(y + i)))
NOYAUX(16, 16, _mm256_cvtepu8_epi16(_mm_loadu_si128((const void *)(y + i))))
NOYAUX(32, 8, _mm256_cvtepu8_epi32(_mm_loadl_epi64((const void *)(y + i))))

static inline int ajoute_morceau(uint8_t *d, const uint8_t *y, int w) {
    return w == 1 ? ajoute_u8(d, y, PG) : w == 2 ? ajoute_u16(d, y, PG / 2) : ajoute_u32(d, y, PG / 4);
}
static inline void retire_morceau(uint8_t *d, const uint8_t *y, int w) {
    if (w == 1) retire_u8(d, y, PG); else if (w == 2) retire_u16(d, y, PG / 2); else retire_u32(d, y, PG / 4);
}

static void blocs_ajoute(size_t b) {
    Meta *m = &meta[b];
    for (;;) {
        int w = m->w;
        if (w == 0) { recoder_pour(b, m->base + 1, BLK); continue; }
        if (w == 8) {
            for (int k = 0; k < 8; k++) add_u64(at(b, (size_t)k * PG), Y + (size_t)k * (PG / 8), PG / 8);
            return;
        }
        int k = 0, deb = 0;
        for (; k < w && !deb; k++) deb = ajoute_morceau(at(b, (size_t)k * PG), Y + (size_t)k * (PG / w), w);
        if (!deb) return;
        while (k--) retire_morceau(at(b, (size_t)k * PG), Y + (size_t)k * (PG / w), w);
        recoder_pour(b, (int64_t)((uint64_t)m->base + m->masque + 1), BLK);
    }
}

static void etages_add_bloc(size_t b) {
    uint8_t *p0 = plan[0] + b * BLK;
    unsigned m = masque[b] | 1;
    masque[b] = (uint8_t)m;
    __m256i z = _mm256_setzero_si256();
    for (size_t o = 0; o < BLK; o += 32) {
        __m256i u = _mm256_loadu_si256((const void *)(Y + o));
        __m256i old = _mm256_loadu_si256((void *)(p0 + o));
        __m256i s = _mm256_add_epi8(old, u);
        _mm256_storeu_si256((void *)(p0 + o), s);
        // 0xFF la ou retenue : s < old en non signe
        __m256i c = _mm256_andnot_si256(_mm256_cmpeq_epi8(_mm256_max_epu8(s, old), s), _mm256_set1_epi8(-1));
        for (int k = 1; k < NPLAN && !_mm256_testz_si256(c, c); k++) {
            uint8_t *q = plan[k] + b * BLK + o;
            __m256i x = (masque[b] >> k & 1) ? _mm256_loadu_si256((void *)q) : z;
            __m256i y = _mm256_sub_epi8(x, c);
            _mm256_storeu_si256((void *)q, y);
            masque[b] |= (uint8_t)(1u << k);
            c = _mm256_and_si256(c, _mm256_cmpeq_epi8(y, z));
        }
    }
}

static void maj_chaque(void) {
    for (size_t b = 0; b < NB; b++) {
        switch (mode) {
        case PLAT64: add_u64((uint8_t *)(p64 + b * BLK), Y, BLK); break;
        case PLAT8: add_u8(p8 + b * BLK, Y, BLK); break;
        case ETAGES: etages_add_bloc(b); break;
        default: blocs_ajoute(b);
        }
    }
}

static void maj_tout(void) {
    static uint8_t un[BLK];
    memset(un, 1, BLK);
    if (mode == BLOCS) {
        for (size_t b = 0; b < NB; b++) {
            Meta *m = &meta[b];
            if (m->w < 8 && m->base <= INT64_MAX - (int64_t)m->masque - 1) m->base++;   // une addition par bloc
            else for (int k = 0; k < 8; k++) add_u64(at(b, (size_t)k * PG), un + (size_t)k * (PG / 8), PG / 8);
        }
        return;
    }
    static uint8_t garde[BLK];
    memcpy(garde, Y, BLK); memcpy(Y, un, BLK);
    maj_chaque();
    memcpy(Y, garde, BLK);
}

// ---------------------------------------------------------------- mesure
static int cmpd(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return x < y ? -1 : x > y;
}
static double med(double *t) { qsort(t, REP, sizeof *t, cmpd); return t[REP / 2]; }

static uint64_t valeur(const char *cas) {
    uint64_t r = rng(), gros = (rng() >> 24) | (1ull << 40);
    if (!strcmp(cas, "constant")) return 7;
    if (!strcmp(cas, "base")) return 1000000 + r % 200;
    if (!strcmp(cas, "negatif")) return (uint64_t)((int64_t)(r % 200) - 100);
    if (!strcmp(cas, "moyen")) return r % 60000;
    if (!strcmp(cas, "grand")) return (uint64_t)((int64_t)rng() >> 2);
    if (!strcmp(cas, "rare1m") && (r >> 20) % 1000000 == 0) return gros;
    if (!strcmp(cas, "rare10k") && (r >> 20) % 10000 == 0) return gros;
    if (!strcmp(cas, "rare100") && (r >> 20) % 100 == 0) return gros;
    return r % 200;
}

static void allouer(void) {
    if (mode == PLAT64) p64 = reserve(N * 8, 1);
    if (mode == PLAT8) p8 = reserve(N, 1);
    if (mode == ETAGES) {
        for (int k = 0; k < NPLAN; k++) plan[k] = reserve(N, k == 0);
        masque = calloc(NB, 1);
    }
    if (mode == BLOCS) {
        bdata = reserve(N * 8 + 2 * PG, 0); meta = calloc(NB, sizeof *meta);
#ifdef PLANS
        madvise(bdata, NB * PG, MADV_HUGEPAGE);
#endif
    }
}
static inline void pose(size_t i, uint64_t v) {
    switch (mode) {
    case PLAT64: p64[i] = v; break;
    case PLAT8: p8[i] = (uint8_t)v; break;
    case ETAGES: et_set(i, v); break;
    default: bloc_set(i, v);
    }
}
static inline uint64_t prend(size_t i) {
    switch (mode) {
    case PLAT64: return p64[i];
    case PLAT8: return p8[i];
    case ETAGES: return et_get(i);
    default: return bloc_get(i);
    }
}

// ---------------------------------------------------------------- controle
// Operations au hasard, comparees a un tableau temoin.
static int64_t hasard_i64(void) {
    uint64_t r = rng();
    switch (r % 8) {
    case 0: return (int64_t)((r >> 8) % 200);
    case 1: return (int64_t)((r >> 8) % 70000) - 35000;
    case 2: return 1000000 + (int64_t)((r >> 8) % 300);
    case 3: return (int64_t)(rng() >> 31) - (1ll << 32);
    case 4: return INT64_MAX - (int64_t)((r >> 8) % 3);
    case 5: return INT64_MIN + (int64_t)((r >> 8) % 3);
    case 6: return (int64_t)rng();
    default: return (int64_t)((r >> 8) % 3) - 1;
    }
}
static int controle(int graines) {
    N = (size_t)BLK * 4; NB = 4;
    uint64_t *t = malloc(N * 8);
    mode = BLOCS;
    unsigned long long verifs = 0;
    for (int g = 0; g < graines; g++) {
        int md = g % 3 == 0 ? ETAGES : BLOCS;
        mode = md;
        rng_s = 0x1234567ull * (g + 1) + 1;
        allouer();
        rempli = 0;
        int sorte = rng() % 8;
        for (size_t i = 0; i < N; i++) {
            int64_t v = sorte == 0 ? 5 : sorte == 1 ? (int64_t)(rng() % 200) : sorte == 2 ? 1000000 + (int64_t)(rng() % 100)
                      : sorte == 3 ? (int64_t)(i * 3) : sorte == 4 ? -(int64_t)(i * 7) : sorte == 5 ? hasard_i64() : (int64_t)(rng() % 60000);
            pose(i, (uint64_t)v); t[i] = (uint64_t)v; rempli = i + 1;
        }
        if (md == ETAGES) for (size_t b = 0; b < NB; b++) masque[b] |= 1;
        for (int op = 0; op < 400; op++) {
            size_t i = rng() % N;
            switch (rng() % 8) {
            case 0: { int64_t v = rng() % 20 ? (int64_t)(t[i] + rng() % 100 - 50) : hasard_i64();
                      pose(i, (uint64_t)v); t[i] = (uint64_t)v; } break;
            case 1: for (int k = 0; k < 600; k++) { t[i] -= 1; pose(i, t[i]); } break;   // descente
            case 2: for (int k = 0; k < 600; k++) { t[i] += 1; pose(i, t[i]); } break;   // montee
            case 3: if (rng() % 8 == 0) { for (size_t k = 0; k < BLK; k++) Y[k] = rng() & 1;
                      maj_chaque(); for (size_t k = 0; k < N; k++) t[k] += Y[k % BLK]; } break;
            case 4: if (rng() % 8 == 0) { maj_tout(); for (size_t k = 0; k < N; k++) t[k] += 1; } break;
            case 5: if (md == BLOCS && meta[i / BLK].w < 8) {   // la valeur la plus haute que le bloc sait dire
                        uint64_t v = (uint64_t)meta[i / BLK].base + meta[i / BLK].masque;
                        pose(i, v); t[i] = v;
                        uint64_t c = 0;
                        for (size_t k = 0; k < N; k++) c += (int64_t)t[k] > (int64_t)(v - 1);
                        if (filtre(v - 1) != c) { printf("BORD graine %d op %d\n", g, op); return 1; }
                    } break;
            default: {
                int64_t s = rng() % 2 ? (int64_t)(rng() % 60000) : (int64_t)(1000000 + rng() % 300);
                if (md == BLOCS && rng() % 2) s = hasard_i64();
                if (md == BLOCS && rng() % 2) s = (int64_t)(t[rng() % N] + rng() % 3 - 1);   // autour d'une valeur
                if (md == BLOCS && rng() % 2) { Meta *mm = &meta[rng() % NB];          // autour du bord d'un bloc
                    s = (int64_t)((uint64_t)mm->base + mm->masque + rng() % 5 - 3); }
                uint64_t so = 0, c = 0;
                for (size_t k = 0; k < N; k++) { so += t[k]; c += (int64_t)t[k] > s; }
                if (somme() != so) { printf("SOMME graine %d op %d\n", g, op); return 1; }
                if (filtre((uint64_t)s) != c) { printf("FILTRE graine %d op %d seuil %lld : %llu != %llu\n", g, op,
                        (long long)s, (unsigned long long)filtre((uint64_t)s), (unsigned long long)c); return 1; }
                int d1, d2 = 0; int64_t sv = somme_verifiee(&d1), ref = 0;
                for (size_t k = 0; k < N && !d2; k++) d2 = __builtin_add_overflow(ref, (int64_t)t[k], &ref);
                // le controle par bloc peut passer la ou un total partiel deborde puis revient
                if (md == BLOCS && !d2 && !d1 && sv != ref) { printf("VERIFIEE graine %d\n", g); return 1; }
                verifs++;
            }
            }
            if (prend(i) != t[i]) { printf("CASE graine %d op %d i %zu\n", g, op, i); return 1; }
        }
        for (size_t i = 0; i < N; i++)
            if (prend(i) != t[i]) { printf("FIN graine %d i %zu\n", g, i); return 1; }
    }
    printf("ok : %d graines, %llu controles d'agregats, %llu recodages\n", graines, verifs, nb_recodages);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 2 && !strcmp(argv[1], "controle")) return controle(atoi(argv[2]));
    if (argc < 4) return 2;
    const char *rg = argv[1], *cas = argv[2];
    N = (size_t)1 << atoi(argv[3]);
    NB = N / BLK;
    thp_partout = argc > 4 && !strcmp(argv[4], "thp");
    mode = !strcmp(rg, "plat64") ? PLAT64 : !strcmp(rg, "plat8") ? PLAT8
         : !strcmp(rg, "etages") ? ETAGES : BLOCS;

    long rss0 = proc_kb("VmRSS"), pte0 = proc_kb("VmPTE");
    allouer();
    double t0 = now();
    for (size_t i = 0; i < N; i++) { pose(i, valeur(cas)); rempli = i + 1; }
    double charge = (now() - t0) / N;
    if (mode == ETAGES) for (size_t b = 0; b < NB; b++) masque[b] |= 1;
    long rss = proc_kb("VmRSS") - rss0, pte = proc_kb("VmPTE") - pte0;

    // seuil du filtre : au milieu de la distribution principale
    int64_t seuil = !strcmp(cas, "grand") || !strcmp(cas, "negatif") ? 0 : !strcmp(cas, "moyen") ? 30000
                  : !strcmp(cas, "base") ? 1000100 : 100;
    for (size_t k = 0; k < BLK; k++) Y[k] = k & 1;

    double ts[REP], tv[REP], tf[REP], tu[REP], tt[REP], tl[REP], te[REP];
    uint64_t s = 0, f = 0; int deb = 0; int64_t sv = 0;
    for (int r = 0; r < REP; r++) {
        t0 = now(); s = somme(); ts[r] = (now() - t0) / 1e6;
        t0 = now(); f = filtre((uint64_t)seuil); tf[r] = (now() - t0) / 1e6;
        t0 = now(); sv = somme_verifiee(&deb); tv[r] = (now() - t0) / 1e6;
    }
    // lectures et ecritures au hasard
    size_t M = 1u << 22;
    uint32_t *idx = malloc(M * 4);
    for (size_t j = 0; j < M; j++) idx[j] = (uint32_t)(rng() & (N - 1));
    uint64_t acc = 0;
    for (int r = 0; r < REP; r++) {
        t0 = now();
        for (size_t j = 0; j < M; j++) acc += prend(idx[j]);
        tl[r] = (now() - t0) / M;
        t0 = now();
        for (size_t j = 0; j < M; j++) {
            size_t i = idx[j];
            switch (mode) {
            case PLAT64: p64[i] += 1; break;
            case PLAT8: p8[i] += 1; break;
            case ETAGES: et_add(i, 1); break;
            default: bloc_set(i, bloc_get(i) + 1);
            }
        }
        te[r] = (now() - t0) / M;
    }
    for (int r = 0; r < REP; r++) { t0 = now(); maj_chaque(); tu[r] = (now() - t0) / 1e6; }
    for (int r = 0; r < REP; r++) { t0 = now(); maj_tout(); tt[r] = (now() - t0) / 1e6; }
    uint64_t s2 = somme(), f2 = filtre((uint64_t)seuil);

    printf("%s,%s,%s,%zu,%.1f,%.1f,%.2f,%.2f,%.2f,%.2f,%.2f,%.4f,%.2f,%.2f,%llu,%llu,%llu,%llu,%lld,%llu\n",
           rg, cas, thp_partout ? "thp" : "-", N, rss / 1024.0, pte / 1024.0, charge,
           med(ts), (mode == PLAT64 || mode == BLOCS) && !deb ? med(tv) : -1.0, med(tf), med(tu), med(tt), med(tl), med(te),
           (unsigned long long)s, (unsigned long long)f,
           (unsigned long long)s2, (unsigned long long)f2, (long long)(deb ? -1 : sv), (unsigned long long)(acc & 0xffff));
    return 0;
}
