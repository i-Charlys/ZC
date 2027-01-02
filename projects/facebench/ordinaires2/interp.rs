mod common;
use common::*;
use std::time::Instant;

#[derive(Clone, Copy)]
enum Op { Add, Sub, Mul, Xor, Shr, Const, Min, Skip, Load, Store }
const OPS: [Op; 10] = [Op::Add, Op::Sub, Op::Mul, Op::Xor, Op::Shr, Op::Const, Op::Min, Op::Skip, Op::Load, Op::Store];

#[derive(Clone, Copy)]
struct Instr { op: Op, d: u8, a: u8, b: u8, imm: u64 }

fn run(rng: &mut Rng, name: &str, n: usize, rounds: u64) {
    let code: Vec<Instr> = (0..n)
        .map(|_| {
            let op = OPS[(rng.next() % 10) as usize];
            let d = (rng.next() % 16) as u8;
            let a = (rng.next() % 16) as u8;
            let b = (rng.next() % 16) as u8;
            Instr { op, d, a, b, imm: rng.next() % 1000 }
        })
        .collect();
    let mut r = [0u64; 16];
    let mut mem = [0u64; 256];
    let t = Instant::now();
    for k in 0..rounds {
        let mut pc = 0;
        while pc < code.len() {
            let i = code[pc];
            let (d, a, b) = (i.d as usize & 15, i.a as usize & 15, i.b as usize & 15);
            match i.op {
                Op::Add => r[d] = r[a].wrapping_add(r[b]),
                Op::Sub => r[d] = r[a].wrapping_sub(r[b]),
                Op::Mul => r[d] = r[a].wrapping_mul(r[b] | 1),
                Op::Xor => r[d] = r[a] ^ r[b],
                Op::Shr => r[d] = r[a] >> (r[b] & 63),
                Op::Const => r[d] = i.imm.wrapping_add(k),
                Op::Min => r[d] = r[a].min(r[b]),
                Op::Skip => {
                    if r[a] & 1 != 0 {
                        pc += (i.imm & 3) as usize;
                    }
                }
                Op::Load => r[d] = mem[(r[a] & 255) as usize],
                Op::Store => mem[(r[a] & 255) as usize] = r[b],
            }
            pc += 1;
        }
    }
    let mut h = 0u64;
    for v in r.iter().chain(mem.iter()) {
        h = h.wrapping_mul(31).wrapping_add(*v);
    }
    report(name, t, h as i64);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "interp_petit", 64, 2_000_000);
    run(&mut rng, "interp_grand", 100_000, 1000);
}
