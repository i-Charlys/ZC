mod common;
use common::*;
use std::time::Instant;

#[derive(Clone, Copy)]
struct Body { x: f64, y: f64, z: f64, vx: f64, vy: f64, vz: f64, m: f64 }

fn coord(rng: &mut Rng) -> f64 {
    (rng.next() % 1_000_000) as f64 / 500000.0 - 1.0
}

fn run(rng: &mut Rng, name: &str, n: usize, steps: usize) {
    let mut b: Vec<Body> = (0..n)
        .map(|_| Body { x: coord(rng), y: coord(rng), z: coord(rng), vx: 0.0, vy: 0.0, vz: 0.0, m: 1.0 / n as f64 })
        .collect();
    let dt = 0.0001;
    let t = Instant::now();
    for _ in 0..steps {
        for i in 0..n {
            let (mut ax, mut ay, mut az) = (0.0, 0.0, 0.0);
            let me = b[i];
            for other in &b {
                let (dx, dy, dz) = (other.x - me.x, other.y - me.y, other.z - me.z);
                let d2: f64 = dx * dx + dy * dy + dz * dz + 0.01;
                let f = other.m / (d2 * d2.sqrt());
                ax += dx * f;
                ay += dy * f;
                az += dz * f;
            }
            b[i].vx += ax * dt;
            b[i].vy += ay * dt;
            b[i].vz += az * dt;
        }
        for body in &mut b {
            body.x += body.vx * dt;
            body.y += body.vy * dt;
            body.z += body.vz * dt;
        }
    }
    let elapsed = t.elapsed().as_millis();
    let mut e = 0.0f64;
    for i in 0..n {
        e += 0.5 * b[i].m * (b[i].vx * b[i].vx + b[i].vy * b[i].vy + b[i].vz * b[i].vz);
        for j in i + 1..n {
            let (dx, dy, dz) = (b[j].x - b[i].x, b[j].y - b[i].y, b[j].z - b[i].z);
            e -= b[i].m * b[j].m / (dx * dx + dy * dy + dz * dz + 0.01).sqrt();
        }
    }
    println!("{name}_ms: {elapsed}\n{name}: {}", (e * 1000000.0) as i64);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "ncorps_petit", 5, 5_000_000);
    run(&mut rng, "ncorps_grand", 2000, 10);
}
