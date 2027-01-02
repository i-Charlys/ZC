#include "common.h"
enum { ADD, SUB, MUL, XOR, SHR, CONST, MIN, SKIP, LOAD, STORE };
typedef struct { uint8_t op, d, a, b; int64_t imm; } Instr;
static void run(const char *name, long n, long rounds) {
    Instr *code = malloc(n * sizeof *code);
    for (long i = 0; i < n; i++) {
        code[i].op = next() % 10;
        code[i].d = next() % 16;
        code[i].a = next() % 16;
        code[i].b = next() % 16;
        code[i].imm = next() % 1000;
    }
    uint64_t r[16] = {0}, mem[256] = {0};
    double t = now();
    for (long k = 0; k < rounds; k++) {
        for (long pc = 0; pc < n; pc++) {
            const Instr *in = &code[pc];
            switch (in->op) {
            case ADD: r[in->d] = r[in->a] + r[in->b]; break;
            case SUB: r[in->d] = r[in->a] - r[in->b]; break;
            case MUL: r[in->d] = r[in->a] * (r[in->b] | 1); break;
            case XOR: r[in->d] = r[in->a] ^ r[in->b]; break;
            case SHR: r[in->d] = r[in->a] >> (r[in->b] & 63); break;
            case CONST: r[in->d] = (uint64_t)in->imm + k; break;
            case MIN: r[in->d] = r[in->a] < r[in->b] ? r[in->a] : r[in->b]; break;
            case SKIP: if (r[in->a] & 1) pc += in->imm & 3; break;
            case LOAD: r[in->d] = mem[r[in->a] & 255]; break;
            case STORE: mem[r[in->a] & 255] = r[in->b]; break;
            }
        }
    }
    uint64_t h = 0;
    for (int i = 0; i < 16; i++) h = h * 31 + r[i];
    for (int i = 0; i < 256; i++) h = h * 31 + mem[i];
    report(name, now() - t, (int64_t)h);
    free(code);
}
int main(void) {
    run("interp_petit", 64, 2000000);
    run("interp_grand", 100000, 1000);
}
