use std::io::{BufRead, BufReader};

fn main() {
    let list = std::fs::File::open(std::env::args().nth(1).unwrap()).unwrap();
    let (mut total_lines, mut total_words) = (0usize, 0usize);
    for path in BufReader::new(list).lines() {
        let path = path.unwrap();
        let text = std::fs::read(&path).unwrap();
        let lines = text.iter().filter(|&&c| c == b'\n').count();
        let words = text.split(|&c| c == b' ' || c == b'\n').filter(|w| !w.is_empty()).count();
        println!("{path} {lines} {words}");
        total_lines += lines;
        total_words += words;
    }
    println!("total {total_lines} {total_words}");
}
