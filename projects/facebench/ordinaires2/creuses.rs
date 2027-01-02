mod common;
use common::*;
use std::time::Instant;

struct Csr { first: Vec<usize>, col: Vec<u32>, val: Vec<f64> }

fn make(rng: &mut Rng, n: usize, per_row: usize) -> Csr {
    let first = (0..=n).map(|i| i * per_row).collect();
    let mut col = Vec::with_capacity(n * per_row);
    let mut val = Vec::with_capacity(n * per_row);
    for _ in 0..n * per_row {
        col.push((rng.next() % n as u64) as u32);
        val.push((1 + rng.next() % 9) as f64);
    }
    Csr { first, col, val }
}

fn run(rng: &mut Rng, name: &str, n: usize, per_row: usize, repeat: usize) {
    let a = make(rng, n, per_row);
    let b = make(rng, n, per_row);
    let mut acc = vec![0.0f64; n];
    let mut answer = 0u64;
    let t = Instant::now();
    let mut out_col: Vec<u32> = Vec::with_capacity(n * per_row * per_row);
    let mut out_val: Vec<f64> = Vec::with_capacity(n * per_row * per_row);
    let mut out_first = vec![0usize; n + 1];
    let mut touched: Vec<u32> = Vec::with_capacity(n);
    for _ in 0..repeat {
        out_col.clear();
        out_val.clear();
        let mut seen = vec![usize::MAX; n];
        for i in 0..n {
            touched.clear();
            out_first[i] = out_col.len();
            for p in a.first[i]..a.first[i + 1] {
                let j = a.col[p] as usize;
                let av = a.val[p];
                let range = b.first[j]..b.first[j + 1];
                for (&c, &bv) in b.col[range.clone()].iter().zip(&b.val[range]) {
                    let c = c as usize;
                    if seen[c] != i {
                        seen[c] = i;
                        acc[c] = 0.0;
                        touched.push(c as u32);
                    }
                    acc[c] += av * bv;
                }
            }
            for &c in &touched {
                out_col.push(c);
                out_val.push(acc[c as usize]);
            }
        }
        out_first[n] = out_col.len();
        answer = out_col.len() as u64;
        for (&c, &v) in out_col.iter().zip(&out_val) {
            answer = answer.wrapping_mul(31).wrapping_add(c as u64 + v as u64 * 7);
        }
    }
    report(name, t, answer as i64);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "creuses_petit", 2000, 10, 500);
    run(&mut rng, "creuses_grand", 100_000, 20, 1);
}
