#include <stdio.h>

typedef struct Pair {
    int a;
    int b;
} Pair;

typedef struct Inner {
    int x;
    int y;
} Inner;

typedef struct Outer {
    Inner in;
    int z;
    int arr[4];
} Outer;

typedef struct Trio {
    int a;
    int b;
    int c;
} Trio;

int main(void) {
    Pair p = { .b = 7, .a = 3 };
    Trio t = { .a = 1, 2, 3 };
    Outer o = {
        .arr = { [1] = 6, [3] = 9 },
        .in = { .y = 8, .x = 2 },
        .z = 4,
        .arr[2] = 5
    };
    printf("%d,%d|%d,%d,%d|%d,%d,%d|%d,%d,%d,%d\n",
           p.a, p.b, t.a, t.b, t.c,
           o.in.x, o.in.y, o.z,
           o.arr[0], o.arr[1], o.arr[2], o.arr[3]);
    return 0;
}
