#include "common.h"
enum { CIRCLE, RECT, TRIANGLE, ROCKET };
typedef struct {
    uint8_t kind;
    double x, y, vx, vy;
    union { double radius; struct { double w, h; } rect; double side; double fuel; } u;
} Shape;
static double coord(void) { return (double)(next() % 1000000) / 1000.0; }
static void step(Shape *s) {
    switch (s->kind) {
    case CIRCLE:
        s->x += s->vx; s->y += s->vy;
        if (s->x < s->u.radius || s->x > 1000.0 - s->u.radius) s->vx = -s->vx;
        if (s->y < s->u.radius || s->y > 1000.0 - s->u.radius) s->vy = -s->vy;
        break;
    case RECT:
        s->x += s->vx; s->y += s->vy;
        if (s->x < 0.0 || s->x + s->u.rect.w > 1000.0) s->vx = -s->vx;
        if (s->y < 0.0 || s->y + s->u.rect.h > 1000.0) s->vy = -s->vy;
        break;
    case TRIANGLE:
        s->vy -= 0.25;
        s->x += s->vx; s->y += s->vy;
        if (s->x < 0.0 || s->x > 1000.0) s->vx = -s->vx;
        if (s->y < 0.0) { s->y = -s->y; s->vy = -s->vy; }
        break;
    case ROCKET:
        if (s->u.fuel > 0.0) { s->vy += 0.5; s->u.fuel -= 1.0; } else s->vy -= 0.25;
        s->x += s->vx; s->y += s->vy;
        if (s->x < 0.0 || s->x > 1000.0) s->vx = -s->vx;
        if (s->y < 0.0) { s->y = 0.0; s->vy = 0.0; s->u.fuel = 20.0; }
        break;
    }
}
static double area(const Shape *s) {
    switch (s->kind) {
    case CIRCLE: return 3.0 * s->u.radius * s->u.radius;
    case RECT: return s->u.rect.w * s->u.rect.h;
    case TRIANGLE: return 0.5 * s->u.side * s->u.side;
    default: return 2.0;
    }
}
static void run(const char *name, long n, int steps) {
    Shape *all = malloc(n * sizeof *all);
    for (long i = 0; i < n; i++) {
        Shape *s = &all[i];
        s->kind = next() % 4;
        s->x = coord(); s->y = coord();
        s->vx = (double)(next() % 17) - 8.0; s->vy = (double)(next() % 17) - 8.0;
        if (s->kind == CIRCLE) s->u.radius = 1 + next() % 10;
        else if (s->kind == RECT) { s->u.rect.w = 1 + next() % 20; s->u.rect.h = 1 + next() % 20; }
        else if (s->kind == TRIANGLE) s->u.side = 1 + next() % 20;
        else s->u.fuel = next() % 40;
    }
    double t = now(), sum = 0.0;
    for (int k = 0; k < steps; k++)
        for (long i = 0; i < n; i++) step(&all[i]);
    for (long i = 0; i < n; i++) sum += all[i].x + all[i].y + area(&all[i]);
    report(name, now() - t, (int64_t)sum);
    free(all);
}
int main(void) {
    run("formes_petit", 1000, 20000);
    run("formes_grand", 2000000, 10);
}
