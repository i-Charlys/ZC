#!/usr/bin/env python3
"""Writes bench_m1.c, bench_m1.rs, bench_m1.go and the four ZC programs.

One kernel everywhere: out[i] = f^256(a[i] ^ b[i]) + k, u32 modulo 2^32,
f(v) = (v * 2654435761) ^ (v >> 15). One untimed call, then 9 with k = 12345 + r.
Two bodies: "plain" (256 statements per element, the ZC source of the GPU bench)
and "lanes" (several elements advanced together, to fill the multiply pipes).
"""
# 128 lanes is the fastest width for C and Rust here (16: 3.5 times slower)
N, ROUNDS, LANES, PACKET = 8_388_608, 256, 128, 16384
MUL = 2654435761

plain = lambda ind, decl, end, mul: "\n".join(
    [f"{ind}{decl.format('v0')}a[i] ^ b[i]{end}"]
    + [f"{ind}{decl.format(f'v{r+1}')}{mul.format(f'v{r}')} ^ (v{r} >> 15){end}" for r in range(ROUNDS)])

C = f'''/* gcc -O3 -mcpu=native -fopenmp bench_m1.c -o c ; ./c plain|lanes static|dynamic [threads] */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <omp.h>
#define N {N}
#define PACKET {PACKET}
static uint32_t a[N], b[N], out[N];
static void plain(long lo, long hi, uint32_t k) {{
    for (long i = lo; i < hi; i++) {{
{plain("        ", "uint32_t {} = ", ";", "({0} * " + str(MUL) + "u)")}
        out[i] = v{ROUNDS} + k;
    }}
}}
static void lanes(long lo, long hi, uint32_t k) {{
    for (long i = lo; i < hi; i += {LANES}) {{
        uint32_t v[{LANES}];
        for (int l = 0; l < {LANES}; l++) v[l] = a[i + l] ^ b[i + l];
        for (int r = 0; r < {ROUNDS}; r++)
            _Pragma("GCC ivdep") /* without it gcc leaves this loop scalar */
            for (int l = 0; l < {LANES}; l++) v[l] = (v[l] * {MUL}u) ^ (v[l] >> 15);
        for (int l = 0; l < {LANES}; l++) out[i + l] = v[l] + k;
    }}
}}
static void run(void (*f)(long, long, uint32_t), int dynamic, int t, uint32_t k) {{
    if (dynamic) {{
#pragma omp parallel for schedule(dynamic, 1) num_threads(t)
        for (long p = 0; p < N / PACKET; p++) f(p * PACKET, (p + 1) * PACKET, k);
    }} else {{
#pragma omp parallel for schedule(static, 1) num_threads(t)
        for (int p = 0; p < t; p++) {{
            long part = (long)N / {LANES} / t * {LANES}; /* a multiple of the lane width */
            f(part * p, p == t - 1 ? N : part * (p + 1), k);
        }}
    }}
}}
static int64_t now(void) {{ struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000LL + t.tv_nsec; }}
int main(int argc, char **argv) {{
    if (argc < 3) return 2;
    void (*f)(long, long, uint32_t) = strcmp(argv[1], "lanes") ? plain : lanes;
    int dynamic = !strcmp(argv[2], "dynamic"), t = argc > 3 ? atoi(argv[3]) : 8;
    for (uint32_t i = 0; i < N; i++) {{ a[i] = i * 7919u; b[i] = (i * 104729u) ^ 1515870810u; }}
    run(f, dynamic, t, 12345u);
    for (uint32_t r = 0; r < 9; r++) {{
        int64_t t0 = now();
        run(f, dynamic, t, 12345u + r);
        printf("ns: %lld\\n", (long long)(now() - t0));
    }}
    uint32_t h = 2166136261u;
    for (long i = 0; i < N; i++) h = (h ^ out[i]) * 16777619u;
    printf("hash: %u\\n", h);
    return 0;
}}
'''

RS = f'''// rustc -C opt-level=3 -C target-cpu=native -C codegen-units=1 bench_m1.rs -o rs ; ./rs plain|lanes static|dynamic [threads]
use std::sync::atomic::{{AtomicUsize, Ordering}};
use std::sync::Mutex;
const N: usize = {N};
const PACKET: usize = {PACKET};
fn plain(out: &mut [u32], a: &[u32], b: &[u32], k: u32) {{
    for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) {{
        let v0 = x ^ y;
{chr(10).join(f"        let v{r+1} = v{r}.wrapping_mul({MUL}) ^ (v{r} >> 15);" for r in range(ROUNDS))}
        *o = v{ROUNDS}.wrapping_add(k);
    }}
}}
fn lanes(out: &mut [u32], a: &[u32], b: &[u32], k: u32) {{
    for ((o, x), y) in out.chunks_exact_mut({LANES}).zip(a.chunks_exact({LANES})).zip(b.chunks_exact({LANES})) {{
        let mut v = [0u32; {LANES}];
        for l in 0..{LANES} {{ v[l] = x[l] ^ y[l]; }}
        for _ in 0..{ROUNDS} {{
            for l in 0..{LANES} {{ v[l] = v[l].wrapping_mul({MUL}) ^ (v[l] >> 15); }}
        }}
        for l in 0..{LANES} {{ o[l] = v[l].wrapping_add(k); }}
    }}
}}
type F = fn(&mut [u32], &[u32], &[u32], u32);
fn run(f: F, dynamic: bool, t: usize, out: &mut [u32], a: &[u32], b: &[u32], k: u32) {{
    // one packet per thread when static, many small ones taken on demand when dynamic;
    // a multiple of the lane width either way
    let size = if dynamic {{ PACKET }} else {{ ((N + t - 1) / t).next_multiple_of({LANES}) }};
    let parts: Vec<Mutex<&mut [u32]>> = out.chunks_mut(size).map(Mutex::new).collect();
    let next = AtomicUsize::new(0);
    std::thread::scope(|s| {{
        for _ in 0..t {{
            s.spawn(|| loop {{
                let p = next.fetch_add(1, Ordering::Relaxed);
                if p >= parts.len() {{ break; }}
                let mut o = parts[p].lock().unwrap();
                let lo = p * size;
                let hi = lo + o.len();
                f(&mut o, &a[lo..hi], &b[lo..hi], k);
            }});
        }}
    }});
}}
fn main() {{
    let args: Vec<String> = std::env::args().collect();
    let f: F = if args[1] == "lanes" {{ lanes }} else {{ plain }};
    let dynamic = args[2] == "dynamic";
    let t: usize = args.get(3).map_or(8, |s| s.parse().unwrap());
    let a: Vec<u32> = (0..N as u32).map(|i| i.wrapping_mul(7919)).collect();
    let b: Vec<u32> = (0..N as u32).map(|i| i.wrapping_mul(104729) ^ 1515870810).collect();
    let mut out = vec![0u32; N];
    run(f, dynamic, t, &mut out, &a, &b, 12345);
    for r in 0..9u32 {{
        let t0 = std::time::Instant::now();
        run(f, dynamic, t, &mut out, &a, &b, 12345 + r);
        println!("ns: {{}}", t0.elapsed().as_nanos());
    }}
    let h = out.iter().fold(2166136261u32, |h, &x| (h ^ x).wrapping_mul(16777619));
    println!("hash: {{h}}");
}}
'''

# Go's compiler does not vectorize: "lanes" is 8 scalar chains side by side.
G = 8
names = [f"v{i}" for i in range(G)]
GO = f'''// go build -o go_bench bench_m1.go ; ./go_bench plain|lanes static|dynamic [threads]
package main

import (
\t"fmt"
\t"os"
\t"strconv"
\t"sync"
\t"sync/atomic"
\t"time"
)

const N, PACKET = {N}, {PACKET}

var a, b, out [N]uint32

func plain(lo, hi int, k uint32) {{
\tfor i := lo; i < hi; i++ {{
{plain(chr(9)*2, "{} := ", "", "{0} * " + str(MUL))}
\t\tout[i] = v{ROUNDS} + k
\t}}
}}

func lanes(lo, hi int, k uint32) {{
\tfor i := lo; i < hi; i += {G} {{
\t\tx, y := (*[{G}]uint32)(a[i:]), (*[{G}]uint32)(b[i:])
{chr(10).join(f"{chr(9)*2}{v} := x[{j}] ^ y[{j}]" for j, v in enumerate(names))}
\t\tfor r := 0; r < {ROUNDS}; r++ {{
{chr(10).join(f"{chr(9)*3}{v} = ({v} * {MUL}) ^ ({v} >> 15)" for v in names)}
\t\t}}
\t\to := (*[{G}]uint32)(out[i:])
{chr(10).join(f"{chr(9)*2}o[{j}] = {v} + k" for j, v in enumerate(names))}
\t}}
}}

func run(f func(int, int, uint32), dynamic bool, t int, k uint32) {{
\tsize := ((N+t-1)/t + {LANES} - 1) / {LANES} * {LANES} // a multiple of the lane width
\tif dynamic {{
\t\tsize = PACKET
\t}}
\tvar next atomic.Int64
\tvar wg sync.WaitGroup
\tfor w := 0; w < t; w++ {{
\t\twg.Add(1)
\t\tgo func() {{
\t\t\tdefer wg.Done()
\t\t\tfor {{
\t\t\t\tlo := int(next.Add(1)-1) * size
\t\t\t\tif lo >= N {{
\t\t\t\t\treturn
\t\t\t\t}}
\t\t\t\tf(lo, min(lo+size, N), k)
\t\t\t}}
\t\t}}()
\t}}
\twg.Wait()
}}

func main() {{
\tf := plain
\tif os.Args[1] == "lanes" {{
\t\tf = lanes
\t}}
\tdynamic, t := os.Args[2] == "dynamic", 8
\tif len(os.Args) > 3 {{
\t\tt, _ = strconv.Atoi(os.Args[3])
\t}}
\tfor i := range uint32(N) {{
\t\ta[i] = i * 7919
\t\tb[i] = (i * 104729) ^ 1515870810
\t}}
\trun(f, dynamic, t, 12345)
\tfor r := uint32(0); r < 9; r++ {{
\t\tt0 := time.Now()
\t\trun(f, dynamic, t, 12345+r)
\t\tfmt.Println("ns:", time.Since(t0).Nanoseconds())
\t}}
\th := uint32(2166136261)
\tfor _, x := range out {{
\t\th = (h ^ x) * 16777619
\t}}
\tfmt.Println("hash:", h)
}}
'''

def zc(body):
    return f'''import "std/io"
import "std/time"

fn kernel(out: u32[], a: const u32[], b: const u32[], k: u32) {{
{body}
}}

fn main() -> i32 {{
    a: u32[{N}] := [..0]
    b: u32[{N}] := [..0]
    out: u32[{N}] := [..0]
    for i in 0..{N}u32 {{
        a[i] = i *% 7919u32
        b[i] = (i *% 104729u32) ^ 1515870810u32
    }}
    kernel(out[0..{N}], a[0..{N}], b[0..{N}], 12345u32)
    for r in 0..9u32 {{
        t0 := now_ns()
        kernel(out[0..{N}], a[0..{N}], b[0..{N}], 12345u32 +% r)
        t1 := now_ns()
        print_i64("ns", i64(t1 - t0))
    }}
    h := 2166136261u32
    for i in 0..{N}u32 {{
        h = (h ^ out[i]) *% 16777619u32
    }}
    print_i64("hash", i64(h))
    0
}}
'''

zc_plain = "\n".join(
    ["        v0 := a[i] ^ b[i]"]
    + [f"        v{r+1} := (v{r} *% {MUL}u32) ^ (v{r} >> 15u32)" for r in range(ROUNDS)]
) + f"\n        out[i] = v{ROUNDS} +% k"
zc_lanes = f'''        v: u32[{LANES}] := [..0]
        for l in 0..{LANES} {{
            v[l] = a[p * {LANES} + l] ^ b[p * {LANES} + l]
        }}
        for _r in 0..{ROUNDS} {{
            for l in 0..{LANES} {{
                v[l] = (v[l] *% {MUL}u32) ^ (v[l] >> 15u32)
            }}
        }}
        for l in 0..{LANES} {{
            out[p * {LANES} + l] = v[l] +% k
        }}'''

for name, text in (("bench_m1.c", C), ("bench_m1.rs", RS), ("bench_m1.go", GO),
                   
                   ("zc_plain.zc", zc("    par for i in 0..out.len {\n" + zc_plain + "\n    }")),
                   ("zc_lanes.zc", zc(f"    par for p in 0..out.len / {LANES} {{\n" + zc_lanes + "\n    }"))):
    open(name, "w").write(text)
