/* The part of the ZC runtime that translated kernel files need (built with -nostdinc). */
#ifndef ZCLANG_RT_H
#define ZCLANG_RT_H

#include <linux/types.h>

/* What the generated code copies with. <linux/string.h> would also declare the
 * functions a file may define itself, with "char" where ZC has its own 8-bit types. */
void *memcpy(void *, const void *, unsigned long);
void *memmove(void *, const void *, unsigned long);
void *memset(void *, int, unsigned long);
/* A raw load or store is a copy of a few bytes. lib/string.o is built with
 * -ffreestanding, where only the builtin by name stays a plain instruction:
 * a call there is slow, and too early at boot for the kernel to survive it. */
#define memcpy(d, s, n) __builtin_memcpy(d, s, n)

/* ZC has one 64-bit integer. The C functions it declares by itself spell
 * theirs "long" (size_t), which is the same ABI but not the same C type. */
#define uint64_t unsigned long
#define int64_t long
/* int64_t is "long" here already: nothing to convert after a C `...`. */
#define ZC_VA_S64(x) (x)
#define ZC_VA_U64(x) (x)

#ifndef UINT64_C
#define INT64_C(c) c##LL
#define UINT32_C(c) c##U
#define UINT64_C(c) c##ULL
#endif

typedef struct ZcRegionStack { unsigned char *base; size_t cap; size_t used; } ZcRegionStack;

#define ZC_RT_LIKELY(x) __builtin_expect(!!(x), 1)
#define ZC_RT_UNLIKELY(x) __builtin_expect(!!(x), 0)
#define ZC_RT_UNUSED __attribute__((__unused__))

static inline void zc_rt_trap(const char *msg, unsigned int line, unsigned int col)
{
	(void)msg; (void)line; (void)col;
	__builtin_trap();
}

static inline void zc_rt_check_idx(unsigned long long idx, unsigned long long len, const char *msg)
{
	if (ZC_RT_UNLIKELY(idx >= len))
		zc_rt_trap(msg, (unsigned int)idx, (unsigned int)len);
}

/* A zero divisor traps, as in the C that zc emits for userspace. */
#define ZC_RT_DIVREM(name, type, op, msg)					\
static inline type name(type a, type b)						\
{										\
	if (ZC_RT_UNLIKELY(b == 0))						\
		zc_rt_trap(msg, 0, 0);						\
	return a op b;								\
}
ZC_RT_DIVREM(zc_rt_u32_div_chk, unsigned int, /, "unsigned division by zero")
ZC_RT_DIVREM(zc_rt_u32_rem_chk, unsigned int, %, "unsigned remainder by zero")
ZC_RT_DIVREM(zc_rt_u64_div_chk, unsigned long long, /, "unsigned division by zero")
ZC_RT_DIVREM(zc_rt_u64_rem_chk, unsigned long long, %, "unsigned remainder by zero")

/* The smallest value over -1 does not fit, and x86 faults on it. */
#define ZC_RT_SIGNED_DIVREM(name, type, min, op, msg)				\
static inline type name(type a, type b)						\
{										\
	if (ZC_RT_UNLIKELY(b == 0 || (b == -1 && a == (min))))			\
		zc_rt_trap(msg, 0, 0);						\
	return a op b;								\
}
ZC_RT_SIGNED_DIVREM(zc_rt_i32_div_chk, int, (-2147483647 - 1), /, "signed division")
ZC_RT_SIGNED_DIVREM(zc_rt_i32_rem_chk, int, (-2147483647 - 1), %, "signed remainder")
ZC_RT_SIGNED_DIVREM(zc_rt_i64_div_chk, long long, (-9223372036854775807LL - 1), /, "signed division")
ZC_RT_SIGNED_DIVREM(zc_rt_i64_rem_chk, long long, (-9223372036854775807LL - 1), %, "signed remainder")

static inline unsigned int zc_rt_shamt(unsigned long long s, unsigned int width)
{
	if (ZC_RT_UNLIKELY(s >= width))
		zc_rt_trap("shift count out of range", 0, 0);
	return (unsigned int)s;
}

static inline long long zc_rt_sext_i64(unsigned long long v, unsigned int bits)
{
	unsigned long long sign, mask;

	if (bits == 0u)
		return 0;
	if (bits >= 64u)
		return (long long)v;
	sign = 1ULL << (bits - 1u);
	mask = (sign << 1u) - 1ULL;
	return (long long)(((v & mask) ^ sign) - sign);
}
#endif
