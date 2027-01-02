// annexes.c - pages jamais ecrites, cout d'un elargissement, deux fils dans un bloc.
#define main banc_main
#include "banc.c"
#undef main
#include <pthread.h>

static double mediane(double *t, int n) { qsort(t, n, sizeof *t, cmpd); return t[n / 2]; }

static void pages(int huge) {
    size_t n = 1ull << 30;
    long r0 = proc_kb("VmRSS"), p0 = proc_kb("VmPTE");
    uint8_t *m = mmap(NULL, n + (2u << 20), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    m = (uint8_t *)(((uintptr_t)m + (2u << 20) - 1) & ~(uintptr_t)((2u << 20) - 1));
    madvise(m, n, huge ? MADV_HUGEPAGE : MADV_NOHUGEPAGE);
    double t0 = now(); uint64_t s = somme_u8(m, n); double froid = (now() - t0) / 1e6;
    t0 = now(); s += somme_u8(m, n); double chaud = (now() - t0) / 1e6;
    printf("1 Gio jamais ecrit, %s : 1re lecture %.1f ms, 2e %.1f ms, RAM %.1f Mo, tables de pages %.1f Mo (somme %llu)\n",
           huge ? "grandes pages" : "pages de 4 Ko", froid, chaud, (proc_kb("VmRSS") - r0) / 1024.0,
           (proc_kb("VmPTE") - p0) / 1024.0, (unsigned long long)s);
    for (size_t i = 0; i < n; i += 2u << 20) m[i] = 1;
    printf("   puis 1 octet ecrit tous les 2 Mo (512 octets utiles) : RAM %.1f Mo\n", (proc_kb("VmRSS") - r0) / 1024.0);
    munmap(m, n);
}

#define NL 2000
static void latences(void) {
    N = (size_t)BLK * NL; NB = NL;
    static double t[NL];
    mode = BLOCS; allouer(); rempli = 0;
    for (size_t i = 0; i < N; i++) { pose(i, i % 200); rempli = i + 1; }
#define MESURE(nom, expr) do { for (size_t b = 0; b < NL; b++) { size_t i = b * BLK + 7; \
        double t0 = now(); expr; t[b] = now() - t0; } printf("   %-44s mediane %7.0f ns\n", nom, mediane(t, NL)); } while (0)
    printf("blocs de %u lignes, une ecriture isolee :\n", BLK);
    MESURE("ecriture ordinaire (bloc 8 bits)", pose(i, 50));
    MESURE("8 -> 16 bits (255 devient 256)", pose(i, 256));
    MESURE("aller-retour 255/256 une fois elargi", { pose(i, 255); pose(i, 256); });
    MESURE("16 -> 32 bits", pose(i, 100000));
    MESURE("32 -> 64 bits", pose(i, 1ull << 40));
    mode = BLOCS; allouer(); rempli = 0;
    for (size_t i = 0; i < N; i++) { pose(i, 1000 + i % 100); rempli = i + 1; }
    MESURE("valeur sous la base (recodage en 8 bits)", pose(i, 950));
    MESURE("valeur loin sous la base (passe en 16 bits)", pose(i, 0));
    unsigned long long avant = nb_recodages;
    mode = BLOCS; allouer(); rempli = 0;
    for (size_t i = 0; i < N; i++) { pose(i, 1000000); rempli = i + 1; }
    avant = nb_recodages;
    for (int k = 1; k <= 100000; k++) pose(5, 1000000 - k);
    printf("   compte a rebours de 100000 dans une case : %llu recodages, largeur finale %d octets\n",
           nb_recodages - avant, meta[0].w);
    mode = ETAGES; allouer();
    for (size_t i = 0; i < N; i++) pose(i, i % 200);
    for (size_t b = 0; b < NB; b++) masque[b] |= 1;
    printf("etages :\n");
    MESURE("ecriture ordinaire", pose(i, 50));
    MESURE("255 devient 256 (1re page de l'etage 2)", pose(i, 256));
    MESURE("aller-retour 255/256 ensuite", { pose(i, 255); pose(i, 256); });
}

// Lecture au hasard : en file (independantes) et en chaine (chacune attend la precedente).
static void lectures(void) {
    N = 1ull << 27; NB = N / BLK;
    size_t M = 1u << 22;
    static uint32_t idx[1u << 22];
    for (size_t j = 0; j < M; j++) idx[j] = (uint32_t)(rng() & (N - 1));
    for (int m = 0; m < 2; m++) {
        mode = m ? BLOCS : PLAT64; allouer(); rempli = 0;
        for (size_t i = 0; i < N; i++) { pose(i, i % 200); rempli = i + 1; }
        double tf[REP], tc[REP]; uint64_t acc = 0;
        for (int r = 0; r < REP; r++) {
            double t0 = now();
            if (m) for (size_t j = 0; j < M; j++) acc += bloc_get(idx[j]);
            else for (size_t j = 0; j < M; j++) acc += p64[idx[j]];
            tf[r] = (now() - t0) / M;
            size_t i = 0;
            t0 = now();
            if (m) for (size_t j = 0; j < M; j++) { uint64_t v = bloc_get(i); acc += v; i = (idx[j] + v) & (N - 1); }
            else for (size_t j = 0; j < M; j++) { uint64_t v = p64[i]; acc += v; i = (idx[j] + v) & (N - 1); }
            tc[r] = (now() - t0) / M;
        }
        printf("lecture au hasard, %s : en file %.1f ns, en chaine %.1f ns (%llu)\n", m ? "blocs" : "plat u64",
               mediane(tf, REP), mediane(tc, REP), (unsigned long long)(acc & 1));
    }
}

// Deux fils, le meme bloc, des lignes differentes.
static pthread_barrier_t ba, bz;
#define NC 20000
static void *fil_large(void *x) {
    (void)x;
    for (int r = 0; r < NC; r++) { pthread_barrier_wait(&ba); bloc_set(1, 300); pthread_barrier_wait(&bz); }
    return NULL;
}
static void course(void) {
    N = BLK; NB = 1; mode = BLOCS; allouer();
    rempli = N;
    pthread_t th; pthread_barrier_init(&ba, NULL, 2); pthread_barrier_init(&bz, NULL, 2);
    pthread_create(&th, NULL, fil_large, NULL);
    long perdues = 0, manches = 0;
    for (int r = 0; r < NC; r++) {
        memset(bdata, 0, BLK * 8); meta[0] = (Meta){0, 0xFF, 1, 0};
        pthread_barrier_wait(&ba);
        for (size_t i = 0; i < BLK; i += 2) bloc_set(i, 1);
        pthread_barrier_wait(&bz);
        long p = 0;
        for (size_t i = 0; i < BLK; i += 2) p += bloc_get(i) != 1;
        perdues += p; manches += p != 0;
    }
    pthread_join(th, NULL);
    printf("deux fils dans un bloc, sans protection : %ld manches sur %d abimees, %ld ecritures fausses\n", manches, NC, perdues);
}

int main(void) { pages(0); pages(1); latences(); lectures(); course(); return 0; }
