//! Rust: release, fat LTO, target-cpu=native. Same modes as c/bench.c.
use memchr::{memchr, memmem};
use memmap2::Mmap;
use rayon::prelude::*;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

const CHUNK: usize = 65536;
const NC: usize = 600;
const NT: usize = 10;

fn map(path: &str) -> Mmap {
    // SAFETY: the benchmark files are not changed while mapped.
    unsafe { Mmap::map(&std::fs::File::open(path).unwrap()).unwrap() }
}
fn med(v: &mut [f64]) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}
/// chunk i holds the lines that start in [i*CHUNK, (i+1)*CHUNK)
fn start(d: &[u8], i: usize) -> usize {
    if i == 0 {
        return 0;
    }
    let at = i * CHUNK - 1;
    if at >= d.len() {
        return d.len();
    }
    memchr(b'\n', &d[at..]).map_or(d.len(), |q| at + q + 1)
}
fn chunk(d: &[u8], i: usize) -> (usize, usize) {
    (start(d, i), start(d, i + 1))
}

#[derive(Clone, Copy)]
struct Top {
    v: [(u32, u64); NT],
}
fn before(a: (u32, u64), b: (u32, u64)) -> bool {
    a.0 > b.0 || (a.0 == b.0 && a.1 < b.1)
}
impl Top {
    const EMPTY: Top = Top { v: [(0, u64::MAX); NT] };
    #[inline]
    fn add(&mut self, e: (u32, u64)) {
        if !before(e, self.v[NT - 1]) {
            return;
        }
        let mut i = NT - 1;
        while i > 0 && before(e, self.v[i - 1]) {
            self.v[i] = self.v[i - 1];
            i -= 1;
        }
        self.v[i] = e;
    }
    fn merge(a: &Top, b: &Top) -> Top {
        let (mut i, mut j) = (0, 0);
        let mut out = Top::EMPTY;
        for o in &mut out.v {
            if before(b.v[j], a.v[i]) {
                *o = b.v[j];
                j += 1;
            } else {
                *o = a.v[i];
                i += 1;
            }
        }
        out
    }
}

/// "ts LEVEL status latency ..."
#[inline]
fn parse(line: &[u8]) -> (usize, u32) {
    let mut f = line.split(|&c| c == b' ').skip(2);
    let num = |s: Option<&[u8]>| s.unwrap_or(b"").iter().fold(0u32, |v, &c| v.wrapping_mul(10).wrapping_add(c.wrapping_sub(b'0') as u32));
    let status = num(f.next());
    let lat = num(f.next());
    (status as usize % NC, lat)
}
#[inline]
fn lines(d: &[u8], lo: usize, hi: usize, mut f: impl FnMut(usize, &[u8])) {
    let mut at = lo;
    while at < hi {
        let e = memchr(b'\n', &d[at..hi]).map_or(hi, |q| at + q);
        f(at, &d[at..e]);
        at = e + 1;
    }
}
fn count_word(p: &[u8]) -> u64 {
    memmem::find_iter(p, b"ERROR").count() as u64
}

// ---- ordinary use: one full parallel pass per question ----
fn q_count(d: &[u8], nch: usize) -> u64 {
    (0..nch).into_par_iter().map(|i| { let (lo, hi) = chunk(d, i); count_word(&d[lo..hi]) }).sum()
}
fn q_codes(d: &[u8], nch: usize) -> [u64; NC] {
    (0..nch)
        .into_par_iter()
        .fold(|| [0u64; NC], |mut c, i| {
            let (lo, hi) = chunk(d, i);
            lines(d, lo, hi, |_, l| c[parse(l).0] += 1);
            c
        })
        .reduce(|| [0u64; NC], |mut a, b| {
            for i in 0..NC {
                a[i] += b[i];
            }
            a
        })
}
fn q_top(d: &[u8], nch: usize) -> Top {
    (0..nch)
        .into_par_iter()
        .fold(|| Top::EMPTY, |mut t, i| {
            let (lo, hi) = chunk(d, i);
            lines(d, lo, hi, |at, l| t.add((parse(l).1, at as u64)));
            t
        })
        .reduce(|| Top::EMPTY, |a, b| Top::merge(&a, &b))
}
fn q_diff(a: &[u8], b: &[u8]) -> usize {
    const B: usize = 1 << 20;
    let best = AtomicUsize::new(a.len());
    a.par_chunks(B).zip(b.par_chunks(B)).enumerate().for_each(|(k, (x, y))| {
        if k * B < best.load(Ordering::Relaxed) && x != y {
            let i = x.iter().zip(y).position(|(p, q)| p != q).unwrap();
            best.fetch_min(k * B + i, Ordering::Relaxed);
        }
    });
    best.into_inner()
}

// ---- the same thing as a tree of partial answers ----
const P: u64 = (1 << 61) - 1;
const R: u64 = 0x123456789abcdef;
#[inline]
fn mulm(a: u64, b: u64) -> u64 {
    let x = a as u128 * b as u128;
    let r = (x as u64 & P) + (x >> 61) as u64;
    if r >= P { r - P } else { r }
}
#[inline]
fn addm(a: u64, b: u64) -> u64 {
    let r = a + b;
    if r >= P { r - P } else { r }
}
fn powm(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e != 0 {
        if e & 1 != 0 {
            r = mulm(r, a);
        }
        a = mulm(a, a);
        e >>= 1;
    }
    r
}

#[derive(Clone)]
struct Node {
    b: u64,
    r: u64,
    errors: u64,
    codes: [u32; NC],
    top: Top,
}
fn leaf(d: &[u8], lo: usize, hi: usize) -> Node {
    let p = &d[lo..hi];
    let (mut h, r4) = ([0u64; 4], powm(R, 4));
    let mut it = p.chunks_exact(16);
    for c in &mut it {
        for j in 0..4 {
            h[j] = addm(mulm(h[j], r4), u32::from_le_bytes(c[j * 4..j * 4 + 4].try_into().unwrap()) as u64 + 1);
        }
    }
    let mut b = addm(mulm(addm(mulm(addm(mulm(h[0], R), h[1]), R), h[2]), R), h[3]);
    for &c in it.remainder() {
        b = addm(mulm(b, R), c as u64 + 1);
    }
    let mut m = Node { b, r: powm(R, p.len() as u64), errors: count_word(p), codes: [0; NC], top: Top::EMPTY };
    lines(d, lo, hi, |at, l| {
        let (s, lat) = parse(l);
        m.codes[s] += 1;
        m.top.add((lat, at as u64));
    });
    m
}
fn join(a: &Node, b: &Node) -> Node {
    let mut codes = a.codes;
    for i in 0..NC {
        codes[i] += b.codes[i];
    }
    Node { b: addm(mulm(a.b, b.r), b.b), r: mulm(a.r, b.r), errors: a.errors + b.errors, codes, top: Top::merge(&a.top, &b.top) }
}
fn build(d: &[u8], l: usize, nch: usize, pool: &rayon::ThreadPool) -> Vec<Node> {
    let empty = leaf(d, d.len(), d.len());
    let mut t = vec![empty; 2 * l];
    pool.install(|| {
        t[l..].par_iter_mut().with_min_len(1).enumerate().for_each(|(i, m)| {
            if i < nch {
                let (lo, hi) = chunk(d, i);
                *m = leaf(d, lo, hi);
            }
        })
    });
    for i in (1..l).rev() {
        t[i] = join(&t[2 * i], &t[2 * i + 1]);
    }
    t
}
fn update(t: &mut [Node], l: usize, d: &[u8], pos: usize) {
    let mut i = pos / CHUNK;
    if pos < start(d, i) {
        i -= 1;
    }
    let (lo, hi) = chunk(d, i);
    t[l + i] = leaf(d, lo, hi);
    let mut j = (l + i) / 2;
    while j > 0 {
        t[j] = join(&t[2 * j], &t[2 * j + 1]);
        j /= 2;
    }
}
fn diff(x: &[Node], y: &[Node], l: usize, a: &[u8], b: &[u8]) -> usize {
    let same = |j: usize| x[j].b == y[j].b && x[j].r == y[j].r;
    if same(1) {
        return a.len();
    }
    let mut j = 1;
    while j < l {
        j *= 2;
        if same(j) {
            j += 1;
        }
    }
    let i = start(a, j - l);
    i + a[i..].iter().zip(&b[i..]).position(|(p, q)| p != q).unwrap()
}

fn show(tag: &str, errors: u64, codes: &[u64; NC], t: &Top) {
    print!("res {tag} errors {errors}\nres {tag} codes");
    for (i, c) in codes.iter().enumerate().filter(|(_, c)| **c != 0) {
        print!(" {i}:{c}");
    }
    print!("\nres {tag} top");
    for (lat, off) in t.v {
        print!(" {lat}@{off}");
    }
    println!();
}
fn show_node(tag: &str, m: &Node) {
    let mut codes = [0u64; NC];
    for i in 0..NC {
        codes[i] = m.codes[i] as u64;
    }
    show(tag, m.errors, &codes, &m.top);
    println!("res {tag} root {:016x}", m.b);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args[1].as_str();
    let a = map(&args[2]);
    let n = a.len();
    let nch = n.div_ceil(CHUNK);
    let l = nch.next_power_of_two();
    let pool = |t: usize| rayon::ThreadPoolBuilder::new().num_threads(t).build().unwrap();
    rayon::ThreadPoolBuilder::new().num_threads(4).build_global().unwrap();
    if mode == "cold-count" {
        println!("{}", q_count(&a, nch));
        return;
    }
    if mode == "cold-tree" {
        println!("{}", build(&a, l, nch, &pool(4))[1].errors);
        return;
    }
    let b = map(&args[3]);
    let warm: u64 = (0..n).step_by(4096).map(|i| a[i] as u64 + b[i] as u64).sum();
    std::hint::black_box(warm);
    if mode == "scan" {
        let mut v = [[0f64; 7]; 4];
        let (mut c, mut codes, mut top, mut at) = (0, [0u64; NC], Top::EMPTY, 0);
        for k in 0..7 {
            let t = Instant::now(); c = q_count(&a, nch); v[0][k] = ms(t);
            let t = Instant::now(); codes = q_codes(&a, nch); v[1][k] = ms(t);
            let t = Instant::now(); top = q_top(&a, nch); v[2][k] = ms(t);
            let t = Instant::now(); at = q_diff(&a, &b); v[3][k] = ms(t);
        }
        show("old", c, &codes, &top);
        println!("res diff {at}");
        show("new", q_count(&b, nch), &q_codes(&b, nch), &q_top(&b, nch));
        println!("time count {:.3}\ntime codes {:.3}\ntime top {:.3}\ntime diff {:.3}", med(&mut v[0]), med(&mut v[1]), med(&mut v[2]), med(&mut v[3]));
    } else if mode == "tree" {
        let pos: usize = args[4].parse().unwrap();
        let p = pool(args[5].parse().unwrap());
        let mut bv = [0f64; 5];
        let mut x = Vec::new();
        for s in &mut bv {
            drop(std::mem::take(&mut x));
            let t = Instant::now(); x = build(&a, l, nch, &p); *s = ms(t);
        }
        let mut y = x.clone();
        let (mut uv, mut dv) = ([0f64; 101], [0f64; 101]);
        for s in &mut uv {
            update(&mut y, l, &a, pos);
            let t = Instant::now(); update(&mut y, l, &b, pos); *s = ms(t);
        }
        let mut at = 0;
        for s in &mut dv {
            let t = Instant::now(); at = std::hint::black_box(diff(&x, &y, l, &a, &b)); *s = ms(t);
        }
        show_node("old", &x[1]);
        show_node("new", &y[1]);
        println!("res diff {at}");
        println!("time build {:.3}\ntime update {:.4}\ntime diff {:.4}\nmem tree_MB {:.1}", med(&mut bv), med(&mut uv), med(&mut dv), (2 * l * std::mem::size_of::<Node>()) as f64 / 1e6);
    }
}
