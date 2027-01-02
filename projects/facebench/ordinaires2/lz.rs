mod common;
use common::*;
use std::time::Instant;

const HASH_BITS: u32 = 15;

fn compress(input: &[u8], out: &mut Vec<u8>, head: &mut [i32]) {
    head.fill(-1);
    out.clear();
    let n = input.len();
    let (mut i, mut lit) = (0, 0);
    while i + 4 <= n {
        let v = u32::from_le_bytes(input[i..i + 4].try_into().unwrap());
        let h = (v.wrapping_mul(2654435761) >> (32 - HASH_BITS)) as usize;
        let at = head[h];
        head[h] = i as i32;
        let mut len = 0;
        if at >= 0 && i - at as usize <= 65535 {
            let at = at as usize;
            while len < 255 && i + len < n && input[at + len] == input[i + len] {
                len += 1;
            }
        }
        if len >= 4 {
            let off = i - at as usize;
            if lit > 0 {
                let mark = out.len() - lit - 1;
                out[mark] = lit as u8;
                lit = 0;
            }
            out.extend_from_slice(&[0, len as u8, (off & 255) as u8, (off >> 8) as u8]);
            i += len;
        } else {
            if lit == 0 {
                out.push(0);
            }
            out.push(input[i]);
            i += 1;
            lit += 1;
            if lit == 255 {
                let mark = out.len() - lit - 1;
                out[mark] = 255;
                lit = 0;
            }
        }
    }
    while i < n {
        if lit == 0 {
            out.push(0);
        }
        out.push(input[i]);
        i += 1;
        lit += 1;
        if lit == 255 {
            let mark = out.len() - lit - 1;
            out[mark] = 255;
            lit = 0;
        }
    }
    if lit > 0 {
        let mark = out.len() - lit - 1;
        out[mark] = lit as u8;
    }
}

fn expand(packed: &[u8], out: &mut Vec<u8>) {
    out.clear();
    let mut i = 0;
    while i < packed.len() {
        let count = packed[i] as usize;
        i += 1;
        if count > 0 {
            out.extend_from_slice(&packed[i..i + count]);
            i += count;
        } else {
            let len = packed[i] as usize;
            let off = packed[i + 1] as usize | (packed[i + 2] as usize) << 8;
            i += 3;
            let from = out.len() - off;
            if off >= len {
                out.extend_from_within(from..from + len);
            } else {
                for k in 0..len {
                    out.push(out[from + k]);
                }
            }
        }
    }
}

fn run(rng: &mut Rng, name: &str, n: usize, repeat: usize) {
    let voc: Vec<Vec<u8>> = (0..512)
        .map(|_| {
            let len = 3 + rng.next() % 8;
            (0..len).map(|_| b'a' + (rng.next() % 26) as u8).collect()
        })
        .collect();
    let mut input = Vec::with_capacity(n);
    while input.len() < n {
        let w = &voc[(rng.next() % 512) as usize];
        for &c in w {
            if input.len() < n {
                input.push(c);
            }
        }
        if input.len() < n {
            input.push(b' ');
        }
    }
    let mut head = vec![-1i32; 1 << HASH_BITS];
    let mut packed = Vec::with_capacity(n + n / 128 + 16);
    let mut back = Vec::with_capacity(n);
    let mut answer = 0i64;
    let t = Instant::now();
    for _ in 0..repeat {
        compress(&input, &mut packed, &mut head);
        expand(&packed, &mut back);
        let mut h = packed.len() as u64;
        for &c in back.iter().step_by(97) {
            h = h.wrapping_mul(31).wrapping_add(c as u64);
        }
        answer = if back == input { h as i64 } else { -1 };
    }
    report(name, t, answer);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "lz_petit", 1 << 16, 300);
    run(&mut rng, "lz_grand", 1 << 26, 1);
}
