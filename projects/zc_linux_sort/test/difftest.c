/*
 * Run the original lib/sort.c and its ZC translation on the same inputs and
 * require the same calls to cmp and swap, in the same order, and the same bytes.
 */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <linux/sort.h>

void orig_sort_r(void *, size_t, size_t, cmp_r_func_t, swap_r_func_t, const void *);
void orig_sort(void *, size_t, size_t, cmp_func_t, swap_func_t);

static unsigned long long trace, calls;
static unsigned char *base_now;
static size_t size_now;
static const int cookie = 0x5a43;

static void note(int kind, const void *a, const void *b, long extra)
{
	unsigned long long v[4] = { kind, (const unsigned char *)a - base_now,
				    (const unsigned char *)b - base_now, extra };
	for (int i = 0; i < 4; ++i)
		trace = (trace ^ v[i]) * 0x100000001b3ULL;
	calls++;
}

static int cmp2(const void *a, const void *b)
{
	note(1, a, b, 0);
	return memcmp(a, b, size_now);
}

static int cmp3(const void *a, const void *b, const void *priv)
{
	assert(priv == &cookie);
	note(2, a, b, 0);
	return memcmp(a, b, size_now);
}

static void swp(unsigned char *a, unsigned char *b, int size)
{
	for (int i = 0; i < size; ++i) {
		unsigned char t = a[i];
		a[i] = b[i];
		b[i] = t;
	}
}

static void swap2(void *a, void *b, int size)
{
	note(3, a, b, size);
	swp(a, b, size);
}

static void swap3(void *a, void *b, int size, const void *priv)
{
	assert(priv == &cookie);
	note(4, a, b, size);
	swp(a, b, size);
}

static void run(int api, int own_swap, int zc, unsigned char *p, size_t n, size_t size)
{
	base_now = p;
	size_now = size;
	trace = 0xcbf29ce484222325ULL;
	calls = 0;
	if (api == 0)
		(zc ? sort : orig_sort)(p, n, size, cmp2, own_swap ? swap2 : NULL);
	else
		(zc ? sort_r : orig_sort_r)(p, n, size, cmp3, own_swap ? swap3 : NULL, &cookie);
}

int main(void)
{
	static const size_t sizes[] = { 0, 1, 2, 3, 4, 5, 7, 8, 12, 16, 20, 24, 31, 32, 64, 100 };
	unsigned long long cases = 0, total = 0;

	srand(1);
	for (size_t s = 0; s < sizeof(sizes) / sizeof(*sizes); ++s)
	for (size_t n = 0; n <= 130; ++n)
	for (int off = 0; off < 8; ++off)		/* every alignment of base */
	for (int api = 0; api < 2; ++api)		/* sort, sort_r */
	for (int own = 0; own < 2; ++own) {		/* built-in or caller swap */
		size_t size = sizes[s], len = n * size + off;
		int distinct = 1 + rand() % 256;	/* few values: many ties */
		/* exact-size buffers so that ASan sees any overrun */
		unsigned char *a = malloc(len ? len : 1), *b = malloc(len ? len : 1);
		unsigned long long t0, c0;

		for (size_t i = 0; i < len; ++i)
			a[i] = b[i] = rand() % distinct;
		run(api, own, 0, a + off, n, size);
		t0 = trace;
		c0 = calls;
		run(api, own, 1, b + off, n, size);
		if (t0 != trace || c0 != calls || memcmp(a, b, len)) {
			printf("DIFF size=%zu n=%zu off=%d api=%d own_swap=%d calls %llu/%llu\n",
			       size, n, off, api, own, c0, calls);
			fflush(stdout);
			return 1;
		}
		cases++;
		total += c0;
		free(a);
		free(b);
	}
	printf("%llu cases, %llu cmp and swap calls, all identical\n", cases, total);
	return 0;
}
