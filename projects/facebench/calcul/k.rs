// rustc -C opt-level=3 -C target-cpu=native -C codegen-units=1 k.rs -o kr
// (release: integer overflow wraps, as by default)
use std::hint::black_box;
use std::time::Instant;

#[inline(never)]
fn dot(a: &[i64], b: &[i64]) -> i64 {
    let mut s = 0i64;
    for i in 0..a.len() {
        s += a[i] * b[i];
    }
    s
}

#[inline(never)]
fn matmul(c: &mut [f64], a: &[f64], b: &[f64], n: usize) {
    for i in 0..n {
        for k in 0..n {
            let x = a[i * n + k];
            for j in 0..n {
                c[i * n + j] += x * b[k * n + j];
            }
        }
    }
}

#[inline(never)]
fn gather(a: &[i64], idx: &[u32]) -> i64 {
    let mut s = 0i64;
    for i in 0..idx.len() {
        s = s.wrapping_add(a[idx[i] as usize]);
    }
    s
}

#[inline(never)]
fn hist(h: &mut [u32], keys: &[u32]) {
    for i in 0..keys.len() {
        let k = (keys[i] & 65535) as usize;
        h[k] = h[k].wrapping_add(1);
    }
}

#[inline(never)]
fn collatz(lo: i64, hi: i64) -> i64 {
    let mut total = 0;
    for i in lo..hi {
        let mut x = i;
        for _ in 0..1000 {
            if x == 1 {
                break;
            }
            x = if x % 2 == 0 { x / 2 } else { 3 * x + 1 };
            total += 1;
        }
    }
    total
}

fn main() {
    let seed: i64 = if black_box(1) > 0 { 1 } else { 0 };
    let n = 65536;
    let (mut a, mut b) = (vec![0i64; n], vec![0i64; n]);
    let (mut idx, mut h) = (vec![0u32; n], vec![0u32; n]);
    let (mut x, mut y, mut z) = (vec![0f64; n], vec![0f64; n], vec![0f64; n]);
    let mut r = seed as u64;
    for i in 0..n {
        r = r.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        a[i] = (r >> 40) as i64;
        b[i] = (r >> 50) as i64;
        idx[i] = ((r >> 33) & 65535) as u32;
        x[i] = (r >> 60) as i64 as f64;
        y[i] = (r >> 61) as i64 as f64;
    }
    let t = Instant::now();
    let mut acc = 0i64;
    for k in 0..2000 {
        acc = acc.wrapping_add(dot(black_box(&a), &b));
        a[k] = a[k].wrapping_add(1);
    }
    println!("dot_ms {}\ndot {}", t.elapsed().as_millis(), acc);
    let t = Instant::now();
    for _ in 0..4 {
        matmul(&mut z, black_box(&x), &y, 256);
    }
    println!("matmul_ms {}\nmatmul {}", t.elapsed().as_millis(), z[1234] as i64);
    let t = Instant::now();
    let mut g = 0i64;
    for k in 0..2000 {
        g = g.wrapping_add(gather(black_box(&a), &idx));
        a[k] = a[k].wrapping_add(1);
    }
    println!("gather_ms {}\ngather {}", t.elapsed().as_millis(), g);
    let t = Instant::now();
    for k in 0..2000 {
        hist(&mut h, black_box(&idx));
        idx[k] = idx[k].wrapping_add(1);
    }
    println!("hist_ms {}\nhist {}", t.elapsed().as_millis(), h[77]);
    let t = Instant::now();
    let c = collatz(black_box(seed), 1_000_000 + seed);
    println!("collatz_ms {}\ncollatz {}", t.elapsed().as_millis(), c);
}
