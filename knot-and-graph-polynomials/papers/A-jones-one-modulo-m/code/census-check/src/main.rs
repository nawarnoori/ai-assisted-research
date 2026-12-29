//! Reads lines "name,signature,..." and computes the Jones polynomial V of each knot.
//! Prints the name, the greatest common divisor g of the coefficients of V - 1 and V if g is not 1, and a line "mono" if
//! V is a single power t^k, k not 0, times a constant modulo p = 2, ..., 7. The last line is the number of knots read.
//! Usage: census-check THREADS < LINES > RESULT. Part of the second census check of Paper A; see run.sh in this folder.
use census_check::*; use std::io::*; use std::sync::{mpsc, Arc, Mutex};
fn main() {
    let th: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let (tx, rx) = mpsc::sync_channel::<Vec<String>>(64); let rx = Arc::new(Mutex::new(rx));
    let hs: Vec<_> = (0..th).map(|_| { let rx = rx.clone(); std::thread::spawn(move || {
        let mut cnt = [0u64; 4]; // read, unreadable, not planar, hits
        loop { let b = match rx.lock().unwrap().recv() { Ok(b) => b, Err(_) => break }; let mut out = String::new();
            for l in b { let mut f = l.split(','); let (nm, sg) = (f.next().unwrap(), f.next().unwrap_or(""));
                cnt[0] += 1;
                let k = match decode(sg.as_bytes()) { Some(k) => k, None => { cnt[1] += 1; out += &format!("BAD {}\n", l); continue } };
                let v = jones_small(&k); let g = g_of(&v);
                if g != 1 { cnt[3] += 1; out += &format!("{} g={} V={}\n", nm, g, show(&v)); }
                for p in [2i64, 3, 4, 5, 6, 7] { let nz: Vec<usize> = (0..v.1.len()).filter(|&i| v.1[i] % p != 0).collect();
                    if nz.len() == 1 && v.0 + nz[0] as i32 != 0 { out += &format!("{} mono p={} k={} V={}\n", nm, p, v.0 + nz[0] as i32, show(&v)); } }
            }
            print!("{}", out);
        } cnt }) }).collect();
    let mut b = vec![];
    for l in stdin().lock().lines() { let l = l.unwrap(); if l.starts_with("name") || l.starts_with("Name") { continue }
        b.push(l); if b.len() == 2000 { tx.send(std::mem::take(&mut b)).unwrap(); } }
    tx.send(b).unwrap(); drop(tx);
    let mut t = [0u64; 4]; for h in hs { let c = h.join().unwrap(); for i in 0..4 { t[i] += c[i] } }
    println!("TOTAL read={} unreadable={} hits={}", t[0], t[1], t[3]);
}
