mod common;
use common::*;
use std::time::Instant;

#[derive(Clone, Copy)]
enum Kind {
    Circle { radius: f64 },
    Rect { w: f64, h: f64 },
    Triangle { side: f64 },
    Rocket { fuel: f64 },
}

#[derive(Clone, Copy)]
struct Shape { x: f64, y: f64, vx: f64, vy: f64, kind: Kind }

fn coord(rng: &mut Rng) -> f64 {
    (rng.next() % 1_000_000) as f64 / 1000.0
}

impl Shape {
    fn step(&mut self) {
        match &mut self.kind {
            Kind::Circle { radius } => {
                self.x += self.vx;
                self.y += self.vy;
                if self.x < *radius || self.x > 1000.0 - *radius { self.vx = -self.vx; }
                if self.y < *radius || self.y > 1000.0 - *radius { self.vy = -self.vy; }
            }
            Kind::Rect { w, h } => {
                self.x += self.vx;
                self.y += self.vy;
                if self.x < 0.0 || self.x + *w > 1000.0 { self.vx = -self.vx; }
                if self.y < 0.0 || self.y + *h > 1000.0 { self.vy = -self.vy; }
            }
            Kind::Triangle { .. } => {
                self.vy -= 0.25;
                self.x += self.vx;
                self.y += self.vy;
                if self.x < 0.0 || self.x > 1000.0 { self.vx = -self.vx; }
                if self.y < 0.0 { self.y = -self.y; self.vy = -self.vy; }
            }
            Kind::Rocket { fuel } => {
                if *fuel > 0.0 { self.vy += 0.5; *fuel -= 1.0; } else { self.vy -= 0.25; }
                self.x += self.vx;
                self.y += self.vy;
                if self.x < 0.0 || self.x > 1000.0 { self.vx = -self.vx; }
                if self.y < 0.0 { self.y = 0.0; self.vy = 0.0; *fuel = 20.0; }
            }
        }
    }

    fn area(&self) -> f64 {
        match self.kind {
            Kind::Circle { radius } => 3.0 * radius * radius,
            Kind::Rect { w, h } => w * h,
            Kind::Triangle { side } => 0.5 * side * side,
            Kind::Rocket { .. } => 2.0,
        }
    }
}

fn run(rng: &mut Rng, name: &str, n: usize, steps: usize) {
    let mut all: Vec<Shape> = (0..n)
        .map(|_| {
            let tag = rng.next() % 4;
            let x = coord(rng);
            let y = coord(rng);
            let vx = (rng.next() % 17) as f64 - 8.0;
            let vy = (rng.next() % 17) as f64 - 8.0;
            let kind = match tag {
                0 => Kind::Circle { radius: (1 + rng.next() % 10) as f64 },
                1 => {
                    let w = (1 + rng.next() % 20) as f64;
                    let h = (1 + rng.next() % 20) as f64;
                    Kind::Rect { w, h }
                }
                2 => Kind::Triangle { side: (1 + rng.next() % 20) as f64 },
                _ => Kind::Rocket { fuel: (rng.next() % 40) as f64 },
            };
            Shape { x, y, vx, vy, kind }
        })
        .collect();
    let t = Instant::now();
    for _ in 0..steps {
        for s in &mut all {
            s.step();
        }
    }
    let sum: f64 = all.iter().fold(0.0, |sum, s| sum + (s.x + s.y + s.area()));
    report(name, t, sum as i64);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "formes_petit", 1000, 20000);
    run(&mut rng, "formes_grand", 2_000_000, 10);
}
