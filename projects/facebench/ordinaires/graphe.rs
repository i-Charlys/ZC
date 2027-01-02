mod common;
use common::*;
use std::time::Instant;

fn run(rng: &mut Rng, name: &str, v: usize, sources: usize) {
    let pairs: Vec<(u32, u32)> = (0..v * 8)
        .map(|_| ((rng.next() % v as u64) as u32, (rng.next() % v as u64) as u32))
        .collect();
    let mut first = vec![0usize; v + 1];
    for &(s, _) in &pairs {
        first[s as usize + 1] += 1;
    }
    for i in 0..v {
        first[i + 1] += first[i];
    }
    let mut fill = first.clone();
    let mut edges = vec![0u32; v * 8];
    for &(s, d) in &pairs {
        edges[fill[s as usize]] = d;
        fill[s as usize] += 1;
    }
    let mut answer = 0i64;
    let mut dist = vec![-1i32; v];
    let mut queue = Vec::with_capacity(v);
    let t = Instant::now();
    for k in 0..sources {
        dist.fill(-1);
        queue.clear();
        let s = k * 7919 % v;
        dist[s] = 0;
        queue.push(s as u32);
        let mut head = 0;
        while head < queue.len() {
            let u = queue[head] as usize;
            head += 1;
            answer += dist[u] as i64;
            for &w in &edges[first[u]..first[u + 1]] {
                if dist[w as usize] < 0 {
                    dist[w as usize] = dist[u] + 1;
                    queue.push(w);
                }
            }
        }
        answer += queue.len() as i64;
    }
    report(name, t, answer);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "graphe_petit", 10_000, 500);
    run(&mut rng, "graphe_grand", 2_000_000, 5);
}
