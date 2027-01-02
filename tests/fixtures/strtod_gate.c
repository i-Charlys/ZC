#include <stdio.h>
#include <stdlib.h>

static void check(const char *s, double expected) {
    char *end = NULL;
    double v = strtod(s, &end);
    int negzero = (v == 0.0 && (1.0 / v) < 0.0) ? 1 : 0;
    printf("%d|%d|%lld|%.17g|%.17g\n", v == expected ? 1 : 0, negzero, (long long)(end - s), v, expected);
}

static void short_circuit(const char *s, int evaluate) {
    char *end = (char *)s;
    double v = 0.0;
    int hit = evaluate && ((v = strtod(s, &end)) == 1.0);
    printf("sc=%d|%d|%lld|%.17g\n", hit, evaluate, (long long)(end - s), v);
}

int main(void) {
    check("0.0", 0.0);
    check("-0.0", -0.0);
    check("0.1", 0.1);
    check("0.3", 0.3);
    check("3.141592653589793", 3.141592653589793);
    check("1e-300", 1e-300);
    check("5e-324", 5e-324);
    check("2.2250738585072009e-308", 2.2250738585072009e-308);
    check("1.7976931348623157e308", 1.7976931348623157e308);
    check("9.999999999999999e-5", 9.999999999999999e-5);
    check("2.4703282292062327e-324", 5e-324 / 2.0);
    check("2.4703282292062328e-324", 5e-324 * 0.5000000000000001);
    check("1e-400", 0.0);
    check("1e400", 1.0 / 0.0);
    check("  -12.5e+2xyz", -1250.0);
    check("\v\f -12.5e+2xyz", -1250.0);
    check("1e+", 1.0);
    {
        char long_a[1024];
        char long_inf[1024];
        char long_round[2048];
        int k = 0;
        long_a[k++] = '0';
        long_a[k++] = '.';
        long_a[k++] = '1';
        while (k < 803) long_a[k++] = '0';
        long_a[k++] = '1';
        long_a[k] = 0;
        check(long_a, 0.1);
        k = 0;
        long_inf[k++] = '1';
        while (k < 801) long_inf[k++] = '0';
        long_inf[k] = 0;
        check(long_inf, 1.0 / 0.0);
        k = 0;
        long_round[k++] = '1';
        long_round[k++] = '.';
        while (k < 768) long_round[k++] = '0';
        long_round[k++] = '1';
        while (k < 1569) long_round[k++] = '0';
        long_round[k++] = '1';
        long_round[k] = 0;
        check(long_round, 1.0);
    }
    short_circuit("1.0", 0);
    short_circuit("1.0", 1);
    short_circuit("2.0", 1);
    return 0;
}
