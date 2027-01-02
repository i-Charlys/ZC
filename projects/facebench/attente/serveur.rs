use std::collections::HashMap;
use std::io::Write;
use std::net::UdpSocket;

fn main() {
    let text = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let table: HashMap<u64, i64> = text
        .lines()
        .map(|line| {
            let (k, v) = line.split_once(' ').unwrap();
            (k.parse().unwrap(), v.parse().unwrap())
        })
        .collect();
    let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
    println!("{}", socket.local_addr().unwrap().port());
    std::io::stdout().flush().unwrap();
    let mut buf = [0u8; 64];
    loop {
        let n = socket.recv(&mut buf).unwrap();
        if n == 0 || buf[0] == b'q' {
            break;
        }
        let (port, key) = std::str::from_utf8(&buf[..n]).unwrap().split_once(' ').unwrap();
        let value = table.get(&key.parse().unwrap()).copied().unwrap_or(-1);
        socket.send_to(value.to_string().as_bytes(), ("127.0.0.1", port.parse::<u16>().unwrap())).unwrap();
    }
}
