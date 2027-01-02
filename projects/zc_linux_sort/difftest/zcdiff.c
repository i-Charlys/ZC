// SPDX-License-Identifier: GPL-2.0
/*
 * The original C against its ZC translation, in one kernel, on random inputs.
 * The translation keeps the names; the original is compiled beside it with its
 * symbols renamed `zcorig_*` (see difftest.sh).
 */
#include <kunit/test.h>
#include <linux/base64.h>
#include <linux/bcd.h>
#include <linux/bitmap.h>
#include <linux/bitrev.h>
#include <linux/bsearch.h>
#include <linux/ctype.h>
#include <linux/errseq.h>
#include <linux/gcd.h>
#include <linux/int_log.h>
#include <linux/kernel.h>
#include <linux/lcm.h>
#include <linux/list.h>
#include <linux/list_sort.h>
#include <linux/llist.h>
#include <linux/lz4.h>
#include <linux/math64.h>
#include <linux/plist.h>
#include <linux/prandom.h>
#include <linux/rbtree.h>
#include <linux/rbtree_augmented.h>
#include <linux/reciprocal_div.h>
#include <linux/siphash.h>
#include <linux/slab.h>
#include <linux/sort.h>
#include <linux/string.h>
#include <linux/timerqueue.h>
#include <linux/win_minmax.h>
#include <linux/xxhash.h>
#include <linux/crc32.h>
#include <crypto/chacha.h>
#include <crypto/sha2.h>

#define ORIG(name) extern typeof(name) zcorig_##name
ORIG(_bcd2bin); ORIG(_bin2bcd); ORIG(byte_rev_table); ORIG(_ctype);
ORIG(gcd); ORIG(lcm); ORIG(lcm_not_zero); ORIG(int_sqrt); ORIG(int_pow);
ORIG(intlog2); ORIG(intlog10); ORIG(iter_div_u64_rem);
ORIG(reciprocal_value); ORIG(reciprocal_value_adv); ORIG(memweight);
ORIG(__siphash_unaligned); ORIG(siphash_1u64); ORIG(siphash_2u64); ORIG(siphash_3u64);
ORIG(siphash_4u64); ORIG(siphash_1u32); ORIG(siphash_3u32);
ORIG(__hsiphash_unaligned); ORIG(hsiphash_1u32); ORIG(hsiphash_2u32);
ORIG(hsiphash_3u32); ORIG(hsiphash_4u32);
ORIG(xxh32); ORIG(xxh64); ORIG(xxh32_reset); ORIG(xxh32_update); ORIG(xxh32_digest);
ORIG(xxh64_reset); ORIG(xxh64_update); ORIG(xxh64_digest);
ORIG(xxh32_copy_state); ORIG(xxh64_copy_state);
ORIG(crc32_le_base); ORIG(crc32_be_base); ORIG(crc32c_le_base); ORIG(crc32_le_shift);
ORIG(sha256); ORIG(sha256_update); ORIG(sha256_final); ORIG(sha224_final);
ORIG(chacha_block_generic); ORIG(hchacha_block_generic);
ORIG(base64_encode); ORIG(base64_decode);
ORIG(__bitmap_and); ORIG(__bitmap_andnot); ORIG(__bitmap_or); ORIG(__bitmap_xor);
ORIG(__bitmap_equal); ORIG(__bitmap_or_equal); ORIG(__bitmap_intersects);
ORIG(__bitmap_subset); ORIG(__bitmap_complement); ORIG(__bitmap_replace);
ORIG(__bitmap_shift_left); ORIG(__bitmap_shift_right); ORIG(__bitmap_set);
ORIG(__bitmap_clear); ORIG(__bitmap_weight); ORIG(__bitmap_weight_and);
ORIG(__bitmap_weight_andnot); ORIG(bitmap_find_next_zero_area_off);
ORIG(bitmap_from_arr32); ORIG(bitmap_to_arr32); ORIG(bitmap_remap);
ORIG(bitmap_bitremap); ORIG(bitmap_cut);
ORIG(bsearch); ORIG(sort); ORIG(sort_r); ORIG(list_sort);
ORIG(llist_add_batch); ORIG(llist_del_first); ORIG(llist_del_first_this);
ORIG(llist_reverse_order);
ORIG(plist_add); ORIG(plist_del); ORIG(plist_requeue);
ORIG(rb_insert_color); ORIG(rb_erase); ORIG(rb_first); ORIG(rb_last); ORIG(rb_next);
ORIG(rb_prev); ORIG(rb_first_postorder); ORIG(rb_next_postorder);
ORIG(__rb_insert_augmented); ORIG(rb_replace_node);
ORIG(timerqueue_add); ORIG(timerqueue_del); ORIG(timerqueue_iterate_next);
ORIG(prandom_u32_state); ORIG(prandom_seed_full_state); ORIG(prandom_bytes_state);
ORIG(errseq_set); ORIG(errseq_sample); ORIG(errseq_check); ORIG(errseq_check_and_advance);
ORIG(minmax_running_max); ORIG(minmax_running_min);
ORIG(get_option); ORIG(get_options); ORIG(memparse); ORIG(parse_option_str); ORIG(next_arg);
ORIG(argv_split); ORIG(argv_free); ORIG(__memcat_p);
extern char *stpcpy(char *__restrict__ dest, const char *__restrict__ src);
ORIG(bcmp); ORIG(memchr); ORIG(memchr_inv); ORIG(memcmp); ORIG(memscan); ORIG(sized_strscpy);
ORIG(stpcpy); ORIG(strcasecmp); ORIG(strcat); ORIG(strchr); ORIG(strchrnul); ORIG(strcmp);
ORIG(strcpy); ORIG(strcspn); ORIG(strlcat); ORIG(strlen); ORIG(strncasecmp); ORIG(strncat);
ORIG(strnchr); ORIG(strnchrnul); ORIG(strncmp); ORIG(strncpy); ORIG(strnlen); ORIG(strnstr);
ORIG(strpbrk); ORIG(strrchr); ORIG(strsep); ORIG(strspn); ORIG(strstr);
ORIG(hex_to_bin); ORIG(hex2bin); ORIG(bin2hex); ORIG(hex_dump_to_buffer);
ORIG(LZ4_decompress_safe); ORIG(LZ4_decompress_safe_partial); ORIG(LZ4_decompress_fast);
ORIG(LZ4_decompress_safe_usingDict); ORIG(LZ4_decompress_fast_usingDict);
ORIG(LZ4_setStreamDecode); ORIG(LZ4_decompress_safe_continue);
void zcorig_erase_augmented(struct rb_node *node, struct rb_root *root,
			    const struct rb_augment_callbacks *augment);

/* xorshift64*: independent of anything under test. */
static u64 seed;

static u64 rnd(void)
{
	seed ^= seed >> 12;
	seed ^= seed << 25;
	seed ^= seed >> 27;
	return seed * 0x2545f4914f6cdd1dULL;
}

static u32 below(u32 n)
{
	return (u32)(rnd() >> 32) % n;
}

/* Numbers with the interesting shapes: small, near a power of two, any width. */
static u64 num(void)
{
	switch (below(5)) {
	case 0:
		return below(8);
	case 1:
		return (1ULL << below(64)) + below(3) - 1;
	case 2:
		return ~0ULL - below(3);
	default:
		return rnd() >> below(64);
	}
}

static void fill(void *p, size_t n)
{
	u8 *b = p;

	while (n--)
		*b++ = rnd() >> 56;
}

static void text(char *s, size_t n, const char *alphabet)
{
	size_t len = below(n), k = strlen(alphabet);

	while (len--)
		*s++ = alphabet[below(k)];
	*s = 0;
}

static unsigned long checks;

/* Stop a case at its first difference: the rest would repeat it. */
#define SAME(a, b) do {								\
	typeof(a) _a = (a);							\
	typeof(b) _b = (b);							\
	checks++;								\
	if (_a != _b) {								\
		KUNIT_FAIL(test, "line %d, round %d: %s = %lld, original %lld",	\
			   __LINE__, i, #a, (long long)_a, (long long)_b);	\
		return;								\
	}									\
} while (0)

#define SAME_MEM(a, b, n) do {							\
	checks++;								\
	if (memcmp(a, b, n)) {							\
		KUNIT_FAIL(test, "line %d, round %d: %s differs from %s",	\
			   __LINE__, i, #a, #b);				\
		return;								\
	}									\
} while (0)

static void diff_tables(struct kunit *test)
{
	int i;

	for (i = 0; i < 256; i++) {
		SAME(byte_rev_table[i], zcorig_byte_rev_table[i]);
		SAME(_ctype[i], zcorig__ctype[i]);
		SAME(_bcd2bin(i), zcorig__bcd2bin(i));
		SAME(hex_to_bin(i), zcorig_hex_to_bin(i));
	}
	for (i = 0; i < 20000; i++) {
		u32 v = num();

		SAME(_bin2bcd(v), zcorig__bin2bcd(v));
	}
}

static void diff_math(struct kunit *test)
{
	int i;

	for (i = 0; i < 20000; i++) {
		u64 a = num(), b = num(), r1 = 0, r2 = 0;
		u32 d = (u32)num() | 1, e;
		unsigned int exp = below(70);

		SAME(gcd(a, b), zcorig_gcd(a, b));
		SAME(lcm(a, b), zcorig_lcm(a, b));
		SAME(lcm_not_zero(a, b), zcorig_lcm_not_zero(a, b));
		SAME(int_sqrt(a), zcorig_int_sqrt(a));
		SAME(int_pow(a, exp), zcorig_int_pow(a, exp));
		SAME(intlog2(d), zcorig_intlog2(d));
		SAME(intlog10(d), zcorig_intlog10(d));
		/* the quotient is counted by subtraction: keep it small */
		e = d < 2 ? 2 : d;
		a %= (u64)e * 1000;
		SAME(iter_div_u64_rem(a, e, &r1), zcorig_iter_div_u64_rem(a, e, &r2));
		SAME(r1, r2);
	}
	for (i = 0; i < 20000; i++) {
		u32 d = (u32)num();
		u8 prec = 1 + below(32);
		struct reciprocal_value x, y;
		struct reciprocal_value_adv p, q;

		d = d ? d : 1;
		x = reciprocal_value(d);
		y = zcorig_reciprocal_value(d);
		SAME(x.m, y.m);
		SAME(x.sh1, y.sh1);
		SAME(x.sh2, y.sh2);
		if (d > (1U << 31))
			continue;	/* documented as unsupported, and it warns */
		p = reciprocal_value_adv(d, prec);
		q = zcorig_reciprocal_value_adv(d, prec);
		SAME(p.m, q.m);
		SAME(p.sh, q.sh);
		SAME(p.exp, q.exp);
		SAME(p.is_wide_m, q.is_wide_m);
	}
}

static void diff_hashes(struct kunit *test)
{
	static u8 buf[640], o1[64], o2[64];
	int i;

	for (i = 0; i < 3000; i++) {
		unsigned int off = below(16), len = below(i % 7 ? 80 : 600);
		u8 *p = buf + off;
		u32 s32 = num();
		u64 s64 = num();
		siphash_key_t key = { { num(), num() } };
		hsiphash_key_t hkey = { { num(), num() } };
		struct sha256_state h1, h2;
		struct xxh32_state a32, b32, c32;
		struct xxh64_state a64, b64, c64;
		u32 st1[16], st2[16], out1[8], out2[8];
		unsigned int at;

		fill(p, len);
		SAME(crc32_le_base(s32, p, len), zcorig_crc32_le_base(s32, p, len));
		SAME(crc32_be_base(s32, p, len), zcorig_crc32_be_base(s32, p, len));
		SAME(crc32c_le_base(s32, p, len), zcorig_crc32c_le_base(s32, p, len));
		SAME(crc32_le_shift(s32, len * (i % 11)), zcorig_crc32_le_shift(s32, len * (i % 11)));
		SAME(memweight(p, len), zcorig_memweight(p, len));

		SAME(__siphash_unaligned(p, len, &key), zcorig___siphash_unaligned(p, len, &key));
		SAME(__hsiphash_unaligned(p, len, &hkey), zcorig___hsiphash_unaligned(p, len, &hkey));
		SAME(siphash_1u64(s64, &key), zcorig_siphash_1u64(s64, &key));
		SAME(siphash_2u64(s64, s32, &key), zcorig_siphash_2u64(s64, s32, &key));
		SAME(siphash_3u64(s32, s64, len, &key), zcorig_siphash_3u64(s32, s64, len, &key));
		SAME(siphash_4u64(s64, off, s32, len, &key), zcorig_siphash_4u64(s64, off, s32, len, &key));
		SAME(siphash_1u32(s32, &key), zcorig_siphash_1u32(s32, &key));
		SAME(siphash_3u32(s32, len, off, &key), zcorig_siphash_3u32(s32, len, off, &key));
		SAME(hsiphash_1u32(s32, &hkey), zcorig_hsiphash_1u32(s32, &hkey));
		SAME(hsiphash_2u32(s32, len, &hkey), zcorig_hsiphash_2u32(s32, len, &hkey));
		SAME(hsiphash_3u32(s32, len, off, &hkey), zcorig_hsiphash_3u32(s32, len, off, &hkey));
		SAME(hsiphash_4u32(s32, len, off, i, &hkey), zcorig_hsiphash_4u32(s32, len, off, i, &hkey));

		SAME(xxh32(p, len, s32), zcorig_xxh32(p, len, s32));
		SAME(xxh64(p, len, s64), zcorig_xxh64(p, len, s64));
		xxh32_reset(&a32, s32);
		zcorig_xxh32_reset(&b32, s32);
		xxh64_reset(&a64, s64);
		zcorig_xxh64_reset(&b64, s64);
		for (at = 0; at < len;) {
			unsigned int n = 1 + below(40);

			n = min(n, len - at);
			SAME(xxh32_update(&a32, p + at, n), zcorig_xxh32_update(&b32, p + at, n));
			SAME(xxh64_update(&a64, p + at, n), zcorig_xxh64_update(&b64, p + at, n));
			at += n;
		}
		SAME_MEM(&a64, &b64, sizeof(a64));
		xxh32_copy_state(&c32, &a32);
		zcorig_xxh64_copy_state(&c64, &a64);
		SAME(xxh32_digest(&c32), zcorig_xxh32_digest(&b32));
		SAME(xxh64_digest(&c64), zcorig_xxh64_digest(&b64));

		sha256(p, len, o1);
		zcorig_sha256(p, len, o2);
		SAME_MEM(o1, o2, SHA256_DIGEST_SIZE);
		sha256_init(&h1);
		sha256_init(&h2);
		for (at = 0; at < len;) {
			unsigned int n = 1 + below(100);

			n = min(n, len - at);
			sha256_update(&h1, p + at, n);
			zcorig_sha256_update(&h2, p + at, n);
			at += n;
		}
		SAME_MEM(h1.state, h2.state, sizeof(h1.state));
		if (i & 1) {
			sha256_final(&h1, o1);
			zcorig_sha256_final(&h2, o2);
			SAME_MEM(o1, o2, SHA256_DIGEST_SIZE);
		} else {
			sha224_final(&h1, o1);
			zcorig_sha224_final(&h2, o2);
			SAME_MEM(o1, o2, SHA224_DIGEST_SIZE);
		}

		fill(st1, sizeof(st1));
		memcpy(st2, st1, sizeof(st1));
		chacha_block_generic(st1, o1, i & 1 ? 12 : 20);
		zcorig_chacha_block_generic(st2, o2, i & 1 ? 12 : 20);
		SAME_MEM(o1, o2, 64);
		SAME_MEM(st1, st2, sizeof(st1));
		hchacha_block_generic(st1, out1, 20);
		zcorig_hchacha_block_generic(st2, out2, 20);
		SAME_MEM(out1, out2, sizeof(out1));
	}
}

static void diff_text(struct kunit *test)
{
	static u8 bin[128], d1[128], d2[128];
	static char s1[256], s2[256], s3[256];
	int i;

	for (i = 0; i < 5000; i++) {
		int len = below(90), n1, n2, ints1[8], ints2[8], v1, v2;
		char *p1, *p2, *end1, *end2, *key1, *key2, *val1, *val2;
		int rowsize = below(2) ? 16 : 32, group = 1 << below(4);
		size_t linelen = below(140);
		bool ascii = below(2);

		fill(bin, len);
		memset(s1, 0x55, sizeof(s1));
		memset(s2, 0x55, sizeof(s2));
		n1 = base64_encode(bin, len, s1);
		SAME(n1, zcorig_base64_encode(bin, len, s2));
		SAME_MEM(s1, s2, sizeof(s1));
		if (i & 1)
			text(s1, 100, "ABCxyz0123456789+/=_ -");
		else
			s1[n1] = 0;
		memset(d1, 0, sizeof(d1));
		memset(d2, 0, sizeof(d2));
		n2 = strlen(s1);
		SAME(base64_decode(s1, n2, d1), zcorig_base64_decode(s1, n2, d2));
		SAME_MEM(d1, d2, sizeof(d1));

		SAME((char *)bin2hex(s1, bin, len) - s1, (char *)zcorig_bin2hex(s2, bin, len) - s2);
		SAME_MEM(s1, s2, 2 * len);
		if (i & 1)
			text(s1, 100, "0123456789abcdefABCDEFg ");
		SAME(hex2bin(d1, s1, len / 2), zcorig_hex2bin(d2, s1, len / 2));
		SAME_MEM(d1, d2, sizeof(d1));

		memset(s1, 0x55, sizeof(s1));
		memset(s2, 0x55, sizeof(s2));
		SAME(hex_dump_to_buffer(bin, len, rowsize, group, s1, linelen, ascii),
		     zcorig_hex_dump_to_buffer(bin, len, rowsize, group, s2, linelen, ascii));
		SAME_MEM(s1, s2, sizeof(s1));

		text(s3, 40, "0123456789,,--xX abckKMGP=\"\" ");
		p1 = p2 = s3;
		v1 = v2 = 0;
		SAME(get_option(&p1, &v1), zcorig_get_option(&p2, &v2));
		SAME(p1 - s3, p2 - s3);
		SAME(v1, v2);
		memset(ints1, 0, sizeof(ints1));
		memset(ints2, 0, sizeof(ints2));
		n1 = below(9);	/* 0 asks only for the count */
		n1 = n1 > 8 ? 8 : n1;
		SAME(get_options(s3, n1, ints1) - s3, zcorig_get_options(s3, n1, ints2) - s3);
		SAME_MEM(ints1, ints2, sizeof(ints1));
		SAME(memparse(s3, &end1), zcorig_memparse(s3, &end2));
		SAME(end1 - s3, end2 - s3);
		SAME(parse_option_str(s3, "ab"), zcorig_parse_option_str(s3, "ab"));
		SAME(parse_option_str(s3, "x"), zcorig_parse_option_str(s3, "x"));

		strcpy(s1, skip_spaces(s3));
		strcpy(s2, s1);
		if (*s1) {
			val1 = val2 = NULL;
			end1 = next_arg(s1, &key1, &val1);
			end2 = zcorig_next_arg(s2, &key2, &val2);
			SAME(end1 - s1, end2 - s2);
			SAME(key1 - s1, key2 - s2);
			SAME(val1 ? val1 - s1 : -1, val2 ? val2 - s2 : -1);
			SAME_MEM(s1, s2, strlen(s3) + 1);
		}

		{
			int c1 = -1, c2 = -1, k;
			char **v, **w;

			text(s3, 60, "ab \t\n  -=");
			v = argv_split(GFP_KERNEL, s3, &c1);
			w = zcorig_argv_split(GFP_KERNEL, s3, &c2);
			KUNIT_ASSERT_NOT_NULL(test, v);
			KUNIT_ASSERT_NOT_NULL(test, w);
			SAME(c1, c2);
			for (k = 0; k < c1; k++)
				SAME(strcmp(v[k], w[k]), 0);
			SAME(!v[c1], !w[c1]);
			argv_free(v);
			zcorig_argv_free(w);
		}
	}
}

static void diff_memcat(struct kunit *test)
{
	int i;

	for (i = 0; i < 500; i++) {
		int *a[9] = { NULL }, *b[9] = { NULL }, x[18], k;
		int na = below(9), nb = below(9);
		int **r1, **r2;

		for (k = 0; k < na - 1; k++)
			a[k] = &x[k];
		for (k = 0; k < nb - 1; k++)
			b[k] = &x[9 + k];
		r1 = (int **)__memcat_p((void **)a, (void **)b);
		r2 = (int **)zcorig___memcat_p((void **)a, (void **)b);
		KUNIT_ASSERT_NOT_NULL(test, r1);
		KUNIT_ASSERT_NOT_NULL(test, r2);
		for (k = 0; r2[k]; k++)
			SAME((long)r1[k], (long)r2[k]);
		SAME(!r1[k], true);
		kfree(r1);
		kfree(r2);
	}
}

#define NBITS 256

static void diff_bitmap(struct kunit *test)
{
	int i;

	for (i = 0; i < 5000; i++) {
		DECLARE_BITMAP(a, NBITS);
		DECLARE_BITMAP(b, NBITS);
		DECLARE_BITMAP(m, NBITS);
		DECLARE_BITMAP(x, NBITS);
		DECLARE_BITMAP(y, NBITS);
		unsigned int n = 1 + below(NBITS), s = below(NBITS), start = below(n), len;
		unsigned int nr = below(8), align_mask = (1U << below(4)) - 1, align_off = below(8);
		unsigned int first = below(n), cut = below(n - first);
		u32 arr1[8], arr2[8];

		fill(a, sizeof(a));
		fill(b, sizeof(b));
		fill(m, sizeof(m));
		if (i % 5 == 0)
			bitmap_copy(b, a, NBITS);
		len = below(NBITS - start + 1);

#define BOTH(fn, ...) do {							\
	fill(x, sizeof(x));							\
	memcpy(y, x, sizeof(x));						\
	fn(x, __VA_ARGS__);							\
	zcorig_##fn(y, __VA_ARGS__);						\
	SAME_MEM(x, y, sizeof(x));						\
} while (0)
		SAME(__bitmap_and(x, a, b, n), zcorig___bitmap_and(y, a, b, n));
		SAME_MEM(x, y, BITS_TO_LONGS(n) * sizeof(long));
		SAME(__bitmap_andnot(x, a, b, n), zcorig___bitmap_andnot(y, a, b, n));
		SAME_MEM(x, y, BITS_TO_LONGS(n) * sizeof(long));
		BOTH(__bitmap_or, a, b, n);
		BOTH(__bitmap_xor, a, b, n);
		BOTH(__bitmap_complement, a, n);
		BOTH(__bitmap_replace, a, b, m, n);
		BOTH(__bitmap_shift_left, a, s % n, n);
		BOTH(__bitmap_shift_right, a, s % n, n);
		BOTH(bitmap_remap, a, b, m, n);
		BOTH(bitmap_cut, a, first, cut, n);
		SAME(__bitmap_equal(a, b, n), zcorig___bitmap_equal(a, b, n));
		SAME(__bitmap_or_equal(a, m, b, n), zcorig___bitmap_or_equal(a, m, b, n));
		SAME(__bitmap_intersects(a, b, n), zcorig___bitmap_intersects(a, b, n));
		SAME(__bitmap_subset(a, b, n), zcorig___bitmap_subset(a, b, n));
		SAME(__bitmap_weight(a, n), zcorig___bitmap_weight(a, n));
		SAME(__bitmap_weight_and(a, b, n), zcorig___bitmap_weight_and(a, b, n));
		SAME(__bitmap_weight_andnot(a, b, n), zcorig___bitmap_weight_andnot(a, b, n));
		SAME(bitmap_bitremap(s % n, a, b, n), zcorig_bitmap_bitremap(s % n, a, b, n));
		SAME(bitmap_find_next_zero_area_off(a, n, s % n, nr, align_mask, align_off),
		     zcorig_bitmap_find_next_zero_area_off(a, n, s % n, nr, align_mask, align_off));
		bitmap_copy(x, a, NBITS);
		bitmap_copy(y, a, NBITS);
		__bitmap_set(x, start, len);
		zcorig___bitmap_set(y, start, len);
		SAME_MEM(x, y, sizeof(x));
		__bitmap_clear(x, start / 2, len);
		zcorig___bitmap_clear(y, start / 2, len);
		SAME_MEM(x, y, sizeof(x));
		fill(arr1, sizeof(arr1));
		BOTH(bitmap_from_arr32, arr1, n);
		memset(arr1, 0x5a, sizeof(arr1));
		memset(arr2, 0x5a, sizeof(arr2));
		bitmap_to_arr32(arr1, a, n);
		zcorig_bitmap_to_arr32(arr2, a, n);
		SAME_MEM(arr1, arr2, sizeof(arr1));
	}
}

/* --- sorting and searching: the calls made back matter too --- */

static u64 trace;

static void note(long a, long b)
{
	trace = (trace ^ (u64)a) * 0x100000001b3ULL;
	trace = (trace ^ (u64)b) * 0x100000001b3ULL;
}

static const u8 *base;

static int by_first_byte(const void *a, const void *b)
{
	note((const u8 *)a - base, (const u8 *)b - base);
	return *(const u8 *)a % 16 - *(const u8 *)b % 16;
}

static int by_first_byte_r(const void *a, const void *b, const void *priv)
{
	note((long)priv, 0);
	return by_first_byte(a, b);
}

static void swap_bytes(void *a, void *b, int size)
{
	note((u8 *)a - base, (u8 *)b - base);
	while (size--) {
		u8 t = ((u8 *)a)[size];

		((u8 *)a)[size] = ((u8 *)b)[size];
		((u8 *)b)[size] = t;
	}
}

static void diff_sort(struct kunit *test)
{
	static u8 a[1024] __aligned(8), b[1024] __aligned(8);
	int i;

	for (i = 0; i < 3000; i++) {
		static const size_t sizes[] = { 1, 2, 3, 4, 7, 8, 12, 16, 24, 31 };
		size_t size = sizes[below(10)], num = below(32);
		u64 t1, t2;
		u8 key;
		void *f1, *f2;

		fill(a, num * size);
		memcpy(b, a, num * size);
		trace = 0;
		base = a;
		if (i & 1)
			sort(a, num, size, by_first_byte, i & 2 ? swap_bytes : NULL);
		else
			sort_r(a, num, size, by_first_byte_r, NULL, (void *)7);
		t1 = trace;
		trace = 0;
		base = b;
		if (i & 1)
			zcorig_sort(b, num, size, by_first_byte, i & 2 ? swap_bytes : NULL);
		else
			zcorig_sort_r(b, num, size, by_first_byte_r, NULL, (void *)7);
		t2 = trace;
		SAME_MEM(a, b, num * size);
		SAME(t1, t2);

		key = below(32);
		base = a;
		trace = 0;
		f1 = bsearch(&key, a, num, size, by_first_byte);
		t1 = trace;
		trace = 0;
		f2 = zcorig_bsearch(&key, a, num, size, by_first_byte);
		SAME((long)f1, (long)f2);
		SAME(t1, trace);
	}
}

#define NODES 64

struct item {
	struct list_head list;
	int key;
};

static struct item *items;

static int item_cmp(void *priv, const struct list_head *a, const struct list_head *b)
{
	const struct item *x = list_entry(a, struct item, list);
	const struct item *y = list_entry(b, struct item, list);

	note(x - items, y - items);
	return x->key - y->key;
}

static void diff_list_sort(struct kunit *test)
{
	static struct item a[300], b[300];
	int i;

	for (i = 0; i < 600; i++) {
		int n = below(300), k;
		struct list_head h1, h2;
		struct item *p, *q;
		u64 t1;

		INIT_LIST_HEAD(&h1);
		INIT_LIST_HEAD(&h2);
		for (k = 0; k < n; k++) {
			a[k].key = b[k].key = below(1 + i % 50);
			list_add_tail(&a[k].list, &h1);
			list_add_tail(&b[k].list, &h2);
		}
		trace = 0;
		items = a;
		list_sort(NULL, &h1, item_cmp);
		t1 = trace;
		trace = 0;
		items = b;
		zcorig_list_sort(NULL, &h2, item_cmp);
		SAME(t1, trace);
		q = list_first_entry(&h2, struct item, list);
		list_for_each_entry(p, &h1, list) {
			SAME(p - a, q - b);
			q = list_next_entry(q, list);
		}
		SAME(&q->list == &h2, true);
		SAME(h1.prev == &h1 ? -1L : list_entry(h1.prev, struct item, list) - a,
		     h2.prev == &h2 ? -1L : list_entry(h2.prev, struct item, list) - b);
	}
}

#define AT(p, arr) ((p) ? (long)(container_of(p, typeof(arr[0]), node) - arr) : -1L)

struct lnode {
	struct llist_node node;
};

static void diff_llist(struct kunit *test)
{
	static struct lnode a[NODES], b[NODES];
	LLIST_HEAD(h1);
	LLIST_HEAD(h2);
	int i, used = 0;

	for (i = 0; i < 20000; i++) {
		struct llist_node *x, *y;

		switch (below(5)) {
		case 0:
		case 1:
			if (used < NODES) {
				SAME(llist_add_batch(&a[used].node, &a[used].node, &h1),
				     zcorig_llist_add_batch(&b[used].node, &b[used].node, &h2));
				used++;
			}
			break;
		case 2:
			x = llist_del_first(&h1);
			y = zcorig_llist_del_first(&h2);
			SAME(AT(x, a), AT(y, b));
			break;
		case 3:
			if (used) {
				int k = below(used);

				SAME(llist_del_first_this(&h1, &a[k].node),
				     zcorig_llist_del_first_this(&h2, &b[k].node));
			}
			break;
		case 4:
			h1.first = llist_reverse_order(h1.first);
			h2.first = zcorig_llist_reverse_order(h2.first);
			break;
		}
		SAME(AT(h1.first, a), AT(h2.first, b));
		if (llist_empty(&h1))
			used = 0;	/* every node is free again */
	}
}

static void diff_plist(struct kunit *test)
{
	static struct plist_node a[NODES], b[NODES];
	static bool in[NODES];
	PLIST_HEAD(h1);
	PLIST_HEAD(h2);
	int i;

	memset(in, 0, sizeof(in));
	for (i = 0; i < 20000; i++) {
		int k = below(NODES);
		struct plist_node *p, *q;

		if (!in[k]) {
			int prio = below(8);

			plist_node_init(&a[k], prio);
			plist_node_init(&b[k], prio);
			plist_add(&a[k], &h1);
			zcorig_plist_add(&b[k], &h2);
			in[k] = true;
		} else if (below(3)) {
			plist_del(&a[k], &h1);
			zcorig_plist_del(&b[k], &h2);
			in[k] = false;
		} else {
			plist_requeue(&a[k], &h1);
			zcorig_plist_requeue(&b[k], &h2);
		}
		if (plist_head_empty(&h1)) {
			SAME(plist_head_empty(&h2), 1);
			continue;
		}
		q = plist_first(&h2);
		plist_for_each(p, &h1) {
			SAME(p - a, q - b);
			/* the second list, through one node of each priority */
			SAME(list_empty(&p->prio_list), list_empty(&q->prio_list));
			if (!list_empty(&p->prio_list))
				SAME(list_entry(p->prio_list.next, struct plist_node, prio_list) - a,
				     list_entry(q->prio_list.next, struct plist_node, prio_list) - b);
			q = plist_next(q);
		}
		SAME(&q->node_list == &h2.node_list, true);	/* both ended */
	}
}

/* --- red-black trees: the same shape and colours after every change --- */

struct tnode {
	struct rb_node node;
	u32 key;
	u32 size;	/* nodes below and including this one, for the augmented tree */
};

static u32 below_size(struct rb_node *n)
{
	return n ? rb_entry(n, struct tnode, node)->size : 0;
}

static bool compute_size(struct tnode *n, bool exit)
{
	u32 size = 1 + below_size(n->node.rb_left) + below_size(n->node.rb_right);

	if (exit && n->size == size)
		return true;
	n->size = size;
	return false;
}
RB_DECLARE_CALLBACKS(static, sizes, struct tnode, node, size, compute_size);

static void tree_insert(struct rb_root *root, struct tnode *n, bool augmented, bool original)
{
	struct rb_node **link = &root->rb_node, *parent = NULL;

	while (*link) {
		struct tnode *at = rb_entry(*link, struct tnode, node);

		parent = *link;
		if (augmented)
			at->size++;
		link = n->key < at->key ? &parent->rb_left : &parent->rb_right;
	}
	rb_link_node(&n->node, parent, link);
	n->size = 1;
	if (augmented) {
		if (original)
			zcorig___rb_insert_augmented(&n->node, root, sizes.rotate);
		else
			__rb_insert_augmented(&n->node, root, sizes.rotate);
	} else if (original) {
		zcorig_rb_insert_color(&n->node, root);
	} else {
		rb_insert_color(&n->node, root);
	}
}

static void diff_rbtree(struct kunit *test)
{
	static struct tnode a[NODES + 1], b[NODES + 1];
	static bool in[NODES];
	struct rb_root r1 = RB_ROOT, r2 = RB_ROOT;
	int i, k;

	memset(in, 0, sizeof(in));
	for (i = 0; i < 12000; i++) {
		bool augmented = i >= 6000;
		struct rb_node *x, *y;
		int at = below(NODES);

		if (i == 6000) {
			r1 = RB_ROOT;
			r2 = RB_ROOT;
			memset(in, 0, sizeof(in));
		}
		if (!in[at]) {
			a[at].key = b[at].key = below(40);
			tree_insert(&r1, &a[at], augmented, false);
			tree_insert(&r2, &b[at], augmented, true);
		} else if (augmented) {
			rb_erase_augmented(&a[at].node, &r1, &sizes);
			zcorig_erase_augmented(&b[at].node, &r2, &sizes);
		} else {
			rb_erase(&a[at].node, &r1);
			zcorig_rb_erase(&b[at].node, &r2);
		}
		in[at] = !in[at];

		SAME(AT(r1.rb_node, a), AT(r2.rb_node, b));
		for (k = 0; k < NODES; k++) {
			if (!in[k])
				continue;
			SAME(AT(rb_parent(&a[k].node), a), AT(rb_parent(&b[k].node), b));
			SAME(rb_color(&a[k].node), rb_color(&b[k].node));
			SAME(AT(a[k].node.rb_left, a), AT(b[k].node.rb_left, b));
			SAME(AT(a[k].node.rb_right, a), AT(b[k].node.rb_right, b));
			if (augmented)
				SAME(a[k].size, b[k].size);
			SAME(AT(rb_next(&a[k].node), a), AT(zcorig_rb_next(&b[k].node), b));
			SAME(AT(rb_prev(&a[k].node), a), AT(zcorig_rb_prev(&b[k].node), b));
			SAME(AT(rb_next_postorder(&a[k].node), a),
			     AT(zcorig_rb_next_postorder(&b[k].node), b));
		}
		x = rb_first(&r1);
		y = zcorig_rb_first(&r2);
		SAME(AT(x, a), AT(y, b));
		SAME(AT(rb_last(&r1), a), AT(zcorig_rb_last(&r2), b));
		SAME(AT(rb_first_postorder(&r1), a), AT(zcorig_rb_first_postorder(&r2), b));
		if (x && !augmented && !(i % 17)) {
			/* swap the first node for the spare one, and back */
			a[NODES] = *rb_entry(x, struct tnode, node);
			b[NODES] = *rb_entry(y, struct tnode, node);
			rb_replace_node(x, &a[NODES].node, &r1);
			zcorig_rb_replace_node(y, &b[NODES].node, &r2);
			SAME(AT(rb_first(&r1), a), AT(zcorig_rb_first(&r2), b));
			rb_replace_node(&a[NODES].node, x, &r1);
			zcorig_rb_replace_node(&b[NODES].node, y, &r2);
		}
	}
}

static void diff_timerqueue(struct kunit *test)
{
	static struct timerqueue_node a[NODES], b[NODES];
	static bool in[NODES];
	struct timerqueue_head h1, h2;
	int i;

	timerqueue_init_head(&h1);
	timerqueue_init_head(&h2);
	memset(in, 0, sizeof(in));
	for (i = 0; i < 10000; i++) {
		int k = below(NODES);
		struct timerqueue_node *p, *q;

		if (!in[k]) {
			timerqueue_init(&a[k]);
			timerqueue_init(&b[k]);
			a[k].expires = b[k].expires = (s64)below(50) - 10;
			SAME(timerqueue_add(&h1, &a[k]), zcorig_timerqueue_add(&h2, &b[k]));
		} else {
			SAME(timerqueue_del(&h1, &a[k]), zcorig_timerqueue_del(&h2, &b[k]));
		}
		in[k] = !in[k];
		p = timerqueue_getnext(&h1);
		q = timerqueue_getnext(&h2);
		while (p && q) {
			SAME(p - a, q - b);
			p = timerqueue_iterate_next(p);
			q = zcorig_timerqueue_iterate_next(q);
		}
		SAME(!p, !q);
	}
}

static void diff_states(struct kunit *test)
{
	struct rnd_state r1, r2;
	errseq_t e1 = 0, e2 = 0, s1 = 0, s2 = 0;
	struct minmax lo1 = {}, lo2 = {}, hi1 = {}, hi2 = {};
	u32 t = 0;
	int i;

	for (i = 0; i < 20000; i++) {
		int err = -1 - (int)below(MAX_ERRNO - 1);
		u32 v = below(1000), win = 1 + below(100);
		u8 x[40], y[40];
		size_t n = below(40);
		u64 s = num();

		if (i % 100 == 0) {
			prandom_seed_full_state(&r1);	/* from the kernel RNG: then copied */
			zcorig_prandom_seed_full_state(&r2);
			r1.s1 = r2.s1 = (u32)s | 2;
			r1.s2 = r2.s2 = (u32)(s >> 7) | 8;
			r1.s3 = r2.s3 = (u32)(s >> 13) | 16;
			r1.s4 = r2.s4 = (u32)(s >> 23) | 128;
		}
		SAME(prandom_u32_state(&r1), zcorig_prandom_u32_state(&r2));
		memset(x, 0, sizeof(x));
		memset(y, 0, sizeof(y));
		prandom_bytes_state(&r1, x + (i & 3), n > 36 ? 36 : n);
		zcorig_prandom_bytes_state(&r2, y + (i & 3), n > 36 ? 36 : n);
		SAME_MEM(x, y, sizeof(x));

		switch (below(4)) {
		case 0:
			SAME(errseq_set(&e1, err), zcorig_errseq_set(&e2, err));
			break;
		case 1:
			s1 = errseq_sample(&e1);
			s2 = zcorig_errseq_sample(&e2);
			break;
		case 2:
			SAME(errseq_check(&e1, s1), zcorig_errseq_check(&e2, s2));
			break;
		case 3:
			SAME(errseq_check_and_advance(&e1, &s1),
			     zcorig_errseq_check_and_advance(&e2, &s2));
			break;
		}
		SAME(e1, e2);
		SAME(s1, s2);

		t += below(i % 500 ? 20 : 1000);
		SAME(minmax_running_max(&hi1, win, t, v), zcorig_minmax_running_max(&hi2, win, t, v));
		SAME(minmax_running_min(&lo1, win, t, v), zcorig_minmax_running_min(&lo2, win, t, v));
		SAME_MEM(&hi1, &hi2, sizeof(hi1));
		SAME_MEM(&lo1, &lo2, sizeof(lo1));
	}
}

/* --- LZ4: valid blocks built here, then the same blocks damaged --- */

#define PLAIN 4096

static int put_length(u8 *p, int len)
{
	int n = 0;

	for (len -= 15; len >= 255; len -= 255)
		p[n++] = 255;
	p[n++] = len;
	return n;
}

/* A block of literal runs and back references; returns its size. */
static int make_block(u8 *out, int *plain, int have)
{
	int pos = have, n = 0, rounds = below(12);

	while (rounds-- && pos < PLAIN / 2) {
		int lit = below(4) ? below(14) : 15 + below(300);
		int match = 4 + (below(4) ? below(14) : 15 + below(300));
		int off, k;

		if (!pos && !lit)
			lit = 1;
		out[n++] = (min(lit, 15) << 4) | min(match - 4, 15);
		if (lit >= 15)
			n += put_length(out + n, lit);
		for (k = 0; k < lit; k++)
			out[n++] = below(8);
		pos += lit;
		off = 1 + below(below(2) ? min(pos, 16) : min(pos, 65535));
		out[n++] = off;
		out[n++] = off >> 8;
		if (match - 4 >= 15)
			n += put_length(out + n, match - 4);
		pos += match;
	}
	{
		int lit = 12 + below(40), k;	/* the format ends in literals */

		out[n++] = min(lit, 15) << 4;
		if (lit >= 15)
			n += put_length(out + n, lit);
		for (k = 0; k < lit; k++)
			out[n++] = below(8);
		pos += lit;
	}
	*plain = pos - have;
	return n;
}

static void diff_lz4(struct kunit *test)
{
	u8 *src = kunit_kmalloc(test, 2 * PLAIN * 4, GFP_KERNEL);
	u8 *o1 = kunit_kmalloc(test, 4 * PLAIN, GFP_KERNEL);
	u8 *o2 = kunit_kmalloc(test, 4 * PLAIN, GFP_KERNEL);
	u8 *dict = kunit_kmalloc(test, PLAIN, GFP_KERNEL);
	int i;

	KUNIT_ASSERT_NOT_NULL(test, src);
	KUNIT_ASSERT_NOT_NULL(test, o1);
	KUNIT_ASSERT_NOT_NULL(test, o2);
	KUNIT_ASSERT_NOT_NULL(test, dict);
	fill(dict, PLAIN);
	for (i = 0; i < 4000; i++) {
		int plain, size = make_block(src, &plain, 0), cap, target, k;

		if (i % 2) {	/* damage it */
			for (k = below(4); k >= 0; k--)
				src[below(size)] = rnd() >> 56;
			if (!below(3))
				size = 1 + below(size);
		}
		cap = below(3) ? plain : below(2 * PLAIN);
		target = below(cap + 1);

#define LZ4_BOTH(call, orig) do {					\
	memset(o1, 0xaa, 4 * PLAIN);					\
	memset(o2, 0xaa, 4 * PLAIN);					\
	SAME(call(o1), orig(o2));					\
	SAME_MEM(o1, o2, 4 * PLAIN);					\
} while (0)
#define SAFE(o)		LZ4_decompress_safe(src, o, size, cap)
#define O_SAFE(o)	zcorig_LZ4_decompress_safe(src, o, size, cap)
#define PART(o)		LZ4_decompress_safe_partial(src, o, size, target, cap)
#define O_PART(o)	zcorig_LZ4_decompress_safe_partial(src, o, size, target, cap)
		LZ4_BOTH(SAFE, O_SAFE);
		LZ4_BOTH(PART, O_PART);
		if (!(i % 2)) {
			/* the fast decoder trusts its input: sound blocks only */
#define FAST(o)		LZ4_decompress_fast(src, o, plain)
#define O_FAST(o)	zcorig_LZ4_decompress_fast(src, o, plain)
			LZ4_BOTH(FAST, O_FAST);
		}

		/* a block that refers back into a dictionary, or to the block before */
		size = make_block(src, &plain, PLAIN);
		if (i % 2)
			src[below(size)] = rnd() >> 56;
#define DICT(o)		LZ4_decompress_safe_usingDict(src, o, size, plain, dict, PLAIN)
#define O_DICT(o)	zcorig_LZ4_decompress_safe_usingDict(src, o, size, plain, dict, PLAIN)
		LZ4_BOTH(DICT, O_DICT);
		if (!(i % 2)) {
#define FDICT(o)	LZ4_decompress_fast_usingDict(src, o, plain, dict, PLAIN)
#define O_FDICT(o)	zcorig_LZ4_decompress_fast_usingDict(src, o, plain, dict, PLAIN)
			LZ4_BOTH(FDICT, O_FDICT);
		}
		{
			LZ4_streamDecode_t s1, s2;
			int first, second, n1 = make_block(src, &first, 0);
			int n2 = make_block(src + PLAIN * 4, &second, first);
			u8 *two = src + PLAIN * 4;

			if (i % 2)
				two[below(n2)] = rnd() >> 56;
			memset(o1, 0xaa, 4 * PLAIN);
			memset(o2, 0xaa, 4 * PLAIN);
			SAME(LZ4_setStreamDecode(&s1, NULL, 0), zcorig_LZ4_setStreamDecode(&s2, NULL, 0));
			SAME(LZ4_decompress_safe_continue(&s1, src, o1, n1, first),
			     zcorig_LZ4_decompress_safe_continue(&s2, src, o2, n1, first));
			SAME(LZ4_decompress_safe_continue(&s1, two, o1 + first, n2, second),
			     zcorig_LZ4_decompress_safe_continue(&s2, two, o2 + first, n2, second));
			SAME_MEM(o1, o2, 4 * PLAIN);
		}
	}
}

static void diff_string(struct kunit *test)
{
	static const char letters[] = "aAbB \xe9,";
	static char x[128], y[128], d1[256], d2[256];
	int i;

	for (i = 0; i < 20000; i++) {
		int n = below(20), c = below(4) ? letters[below(sizeof(letters) - 1)] : 0;
		int off = below(8), len = below(100);
		char *p1, *p2, *q1, *q2;

		text(x, 40, letters);
		text(y, below(2) ? 4 : 40, letters);
#define STR(f, ...) SAME((long)f(__VA_ARGS__), (long)zcorig_##f(__VA_ARGS__))
		STR(strlen, x); STR(strnlen, x, n); STR(strcmp, x, y); STR(strncmp, x, y, n);
		STR(strcasecmp, x, y); STR(strncasecmp, x, y, n); STR(memcmp, x, y, n);
		STR(bcmp, x, y, n); STR(strchr, x, c); STR(strchrnul, x, c); STR(strrchr, x, c);
		STR(strnchr, x, n, c); STR(strnchrnul, x, n, c); STR(strstr, x, y);
		STR(strnstr, x, y, n); STR(strpbrk, x, y); STR(strspn, x, y); STR(strcspn, x, y);
		STR(memchr, x, c, n); STR(memscan, x, c, n); STR(memchr_inv, x, c, n);
		STR(memchr_inv, x + off, x[0], len);
		memset(d1, 'q', 128);
		d1[below(128)] ^= 1;
		STR(memchr_inv, d1 + off, 'q', len);
/* The same destination for both: the result and every byte written must agree. */
#define STR_WRITE(f, ...) do {						\
	long r1, r2;							\
	memset(d1, 'z', sizeof(d1));					\
	memcpy(d1, y, strlen(y) + 1);					\
	memcpy(d2, d1, sizeof(d1));					\
	{ char *d = d1; r1 = (long)f(__VA_ARGS__); if ((unsigned long)(r1 - (long)d1) < sizeof(d1)) r1 -= (long)d1; }	\
	{ char *d = d2; r2 = (long)zcorig_##f(__VA_ARGS__); if ((unsigned long)(r2 - (long)d2) < sizeof(d2)) r2 -= (long)d2; } \
	SAME(r1, r2);							\
	SAME_MEM(d1, d2, sizeof(d1));					\
} while (0)
		STR_WRITE(strcpy, d, x);
		STR_WRITE(stpcpy, d, x);
		STR_WRITE(strncpy, d, x, n);
		STR_WRITE(strcat, d, x);
		STR_WRITE(strncat, d, x, n);
		STR_WRITE(strlcat, d, x, n + 40);
		STR_WRITE(sized_strscpy, d, x, n);
		STR_WRITE(sized_strscpy, d + off, x + off, n + 20);
		strcpy(d1, x);
		strcpy(d2, x);
		p1 = d1;
		p2 = d2;
		q1 = strsep(&p1, y);
		q2 = zcorig_strsep(&p2, y);
		SAME(q1 ? q1 - d1 : -1, q2 ? q2 - d2 : -1);
		SAME(p1 ? p1 - d1 : -1, p2 ? p2 - d2 : -1);
	}
}

static int zcdiff_init(struct kunit *test)
{
	seed = 0x9e3779b97f4a7c15ULL;
	checks = 0;
	return 0;
}

static void zcdiff_exit(struct kunit *test)
{
	kunit_info(test, "%lu comparisons\n", checks);
}

static struct kunit_case zcdiff_cases[] = {
	KUNIT_CASE(diff_tables),
	KUNIT_CASE(diff_math),
	KUNIT_CASE(diff_hashes),
	KUNIT_CASE(diff_text),
	KUNIT_CASE(diff_memcat),
	KUNIT_CASE(diff_bitmap),
	KUNIT_CASE(diff_sort),
	KUNIT_CASE(diff_list_sort),
	KUNIT_CASE(diff_llist),
	KUNIT_CASE(diff_plist),
	KUNIT_CASE(diff_rbtree),
	KUNIT_CASE(diff_timerqueue),
	KUNIT_CASE(diff_states),
	KUNIT_CASE(diff_lz4),
	KUNIT_CASE(diff_string),
	{}
};

static struct kunit_suite zcdiff_suite = {
	.name = "zcdiff",
	.init = zcdiff_init,
	.exit = zcdiff_exit,
	.test_cases = zcdiff_cases,
};
kunit_test_suite(zcdiff_suite);
MODULE_LICENSE("GPL");
