#include <math.h>
#include "common.h"
typedef struct { double x, y, z, vx, vy, vz, m; } Body;
static void run(const char *name, int n, int steps) {
    Body *b = malloc(n * sizeof *b);
    for (int i = 0; i < n; i++) {
        b[i].x = (double)(next() % 1000000) / 500000.0 - 1.0;
        b[i].y = (double)(next() % 1000000) / 500000.0 - 1.0;
        b[i].z = (double)(next() % 1000000) / 500000.0 - 1.0;
        b[i].vx = b[i].vy = b[i].vz = 0.0;
        b[i].m = 1.0 / n;
    }
    double dt = 0.0001, t = now();
    for (int s = 0; s < steps; s++) {
        for (int i = 0; i < n; i++) {
            double ax = 0.0, ay = 0.0, az = 0.0;
            for (int j = 0; j < n; j++) {
                double dx = b[j].x - b[i].x, dy = b[j].y - b[i].y, dz = b[j].z - b[i].z;
                double d2 = dx * dx + dy * dy + dz * dz + 0.01;
                double f = b[j].m / (d2 * sqrt(d2));
                ax += dx * f; ay += dy * f; az += dz * f;
            }
            b[i].vx += ax * dt; b[i].vy += ay * dt; b[i].vz += az * dt;
        }
        for (int i = 0; i < n; i++) { b[i].x += b[i].vx * dt; b[i].y += b[i].vy * dt; b[i].z += b[i].vz * dt; }
    }
    double ms = now() - t, e = 0.0;
    for (int i = 0; i < n; i++) {
        e += 0.5 * b[i].m * (b[i].vx * b[i].vx + b[i].vy * b[i].vy + b[i].vz * b[i].vz);
        for (int j = i + 1; j < n; j++) {
            double dx = b[j].x - b[i].x, dy = b[j].y - b[i].y, dz = b[j].z - b[i].z;
            e -= b[i].m * b[j].m / sqrt(dx * dx + dy * dy + dz * dz + 0.01);
        }
    }
    report(name, ms, (int64_t)(e * 1000000.0));
    free(b);
}
int main(void) {
    run("ncorps_petit", 5, 5000000);
    run("ncorps_grand", 2000, 10);
}
