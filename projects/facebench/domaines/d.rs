use std::hint::black_box;
use std::time::Instant;

fn lcg(r: u64) -> u64 { r.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407) }
fn report(name: &str, t: Instant, v: i64) { println!("{name}_ms: {}\n{name}: {v}", t.elapsed().as_millis()); }

fn fib(n: i64) -> i64 { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }
fn gcd(mut a: i64, mut b: i64) -> i64 { while b != 0 { let t = a % b; a = b; b = t; } a }

struct Node { l: Option<Box<Node>>, r: Option<Box<Node>> }
fn make(d: u32) -> Box<Node> {
    Box::new(Node { l: (d > 0).then(|| make(d - 1)), r: (d > 0).then(|| make(d - 1)) })
}
fn count(n: &Option<Box<Node>>) -> i64 { match n { Some(n) => 1 + count(&n.l) + count(&n.r), None => 0 } }

fn main() {
    let mut r: u64 = black_box(1);
    let src: Vec<i64> = (0..4_000_000).map(|_| { r = lcg(r); (r >> 20) as i64 }).collect();
    let mut work = src.clone();
    let t = Instant::now();
    let mut acc = 0i64;
    for k in 0..3 { work.copy_from_slice(&src); work.sort_unstable(); acc += work[1000 + k]; }
    report("sort", t, acc);

    const SLOTS: usize = 1 << 21;
    const KEYS: usize = 1 << 20;
    let keys: Vec<u64> = (0..KEYS).map(|_| { r = lcg(r); (r >> 8) | 1 }).collect();
    let mut tk = vec![0u64; SLOTS];
    let mut tc = vec![0u64; SLOTS];
    let t = Instant::now();
    for _ in 0..20_000_000 {
        r = lcg(r);
        let key = keys[((r >> 33) as usize) & (KEYS - 1)];
        let mut s = (key.wrapping_mul(11400714819323198485) >> 43) as usize;
        while tk[s] != 0 && tk[s] != key { s = (s + 1) & (SLOTS - 1); }
        tk[s] = key;
        tc[s] += 1;
    }
    let acc: i64 = tc.iter().map(|&c| (c * c) as i64).sum();
    report("hash", t, acc);

    let text: Vec<u8> = (0..1usize << 26)
        .map(|_| { r = lcg(r); if (r >> 33) % 6 == 0 { b' ' } else { b'a' + ((r >> 40) % 26) as u8 } })
        .collect();
    let t = Instant::now();
    let (mut words, mut len, mut h, mut mix) = (0i64, 0i64, 14695981039346656037u64, 0u64);
    for &c in &text {
        if c == b' ' {
            if len > 0 { words += 1; mix = mix.wrapping_add(h); }
            len = 0;
            h = 14695981039346656037;
        } else {
            len += 1;
            h = (h ^ c as u64).wrapping_mul(1099511628211);
        }
    }
    report("split", t, words + (mix >> 32) as i64);

    let mut js = String::new();
    for i in 0..200000 {
        r = lcg(r);
        js.push_str(&format!("{{\"id\":{i},\"v\":{},\"name\":\"abc\"}}\n", r >> 50));
    }
    let t = Instant::now();
    let mut acc = 0i64;
    for line in js.lines() {
        // no JSON parser in the standard library: the field is searched by hand
        let at = line.find("\"v\":").unwrap() + 4;
        let mut v = 0i64;
        for &c in &line.as_bytes()[at..] {
            if !c.is_ascii_digit() { break; }
            v = v * 10 + (c - b'0') as i64;
        }
        acc += v;
    }
    report("json", t, acc);

    let t = Instant::now();
    let mut acc = 0i64;
    for _ in 0..40 { let root = Some(make(16)); acc += count(&root); }
    report("tree", t, acc);

    let t = Instant::now();
    report("fib", t, fib(black_box(35)));

    let t = Instant::now();
    let mut acc = 0i64;
    for i in 1..3000000i64 { acc += gcd(i * 7919 + (r >> 60) as i64, 1000003 + i); }
    report("gcd", t, acc);
}
