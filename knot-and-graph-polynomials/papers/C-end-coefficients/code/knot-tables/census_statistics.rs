// Used for: Section sec:computations, tables of knots and links.
// Build and run: see README.md of the folder code.
//! Reads Jones polynomials from standard input and collects the statistics used to look
//! for conjectures. One line per knot, as in
//! knot-tables/census/polynomials: `18nh_00000001,g,LOWEST POWER|COEFFICIENTS`.
//!
//! Build:  rustc -O -o census_statistics census_statistics.rs
//! Run:    zstd -dc FILES | ./census_statistics OUTPUT_PREFIX [with-alternating]
//!
//! Without the last argument alternating knots (letter `a` in the name) are skipped.
//! It writes four tables:
//!
//! PREFIX.ends: `n d x y count example`. n is the crossing number, d = n - span V, and
//!     x <= y are the absolute values of the first and the last coefficient of V.
//! PREFIX.residues: `count example r0 .. r7`. The remainder of V after division by
//!     f = (1-t)(1-t^3)(1+t^2)(1-t+t^2) over the whole numbers, powers of t included.
//! PREFIX.windows: `m width lowest_power count example coefficients`. V reduced modulo m,
//!     for polynomials whose width after the reduction is at most the limit below.
//! PREFIX.quotients: `n k count example coefficients`. For knots with V - 1 = t^k U f and
//!     U of at most 7 terms: the power k and the coefficients of U.
use std::collections::HashMap;
use std::fs::File;
use std::io::{self, BufRead, BufWriter, Write};

const F: [i64; 9] = [1, -2, 3, -4, 4, -4, 3, -2, 1];
/// (modulus, largest width after reduction that is stored)
const LIMITS: [(i64, usize); 10] =
    [(2, 12), (3, 10), (4, 9), (5, 9), (6, 8), (7, 9), (8, 8), (9, 8), (11, 9), (13, 9)];

/// t^k modulo f for a power k of either sign.
fn power_modulo_f(k: i32) -> [i64; 8] {
    let mut r = [1i64, 0, 0, 0, 0, 0, 0, 0];
    for _ in 0..k.abs() {
        if k > 0 {
            let top = r[7];
            for i in (1..8).rev() {
                r[i] = r[i - 1] - top * F[i];
            }
            r[0] = -top;
        } else {
            let bottom = r[0];
            for i in 0..7 {
                r[i] = r[i + 1] - bottom * F[i + 1];
            }
            r[7] = -bottom;
        }
    }
    r
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let with_alternating = args.len() > 2;
    let powers: Vec<[i64; 8]> = (-60..=60).map(power_modulo_f).collect();
    let mut ends: HashMap<(u8, i8, u16, u16), (u64, String)> = HashMap::new();
    let mut residues: HashMap<[i64; 8], (u64, String)> = HashMap::new();
    let mut windows: HashMap<(u8, i8, Vec<u8>), (u64, String)> = HashMap::new();
    let mut quotients: HashMap<(u8, i32, Vec<i64>), (u64, String)> = HashMap::new();
    let mut knots = 0u64;
    let input = io::stdin();
    let mut input = io::BufReader::with_capacity(1 << 20, input.lock());
    let mut line = String::new();
    let mut v: Vec<i64> = Vec::new();
    loop {
        line.clear();
        if input.read_line(&mut line).unwrap() == 0 {
            break;
        }
        let digits = line.bytes().take_while(|b| b.is_ascii_digit()).count();
        if !with_alternating && line.as_bytes()[digits] == b'a' {
            continue;
        }
        knots += 1;
        let n: u8 = line[..digits].parse().unwrap();
        let name = &line[..line.find(',').unwrap()];
        let polynomial = line[line.rfind(',').unwrap() + 1..].trim_end();
        let (low, coefficients) = polynomial.split_once('|').unwrap();
        let low: i32 = low.parse().unwrap();
        v.clear();
        v.extend(coefficients.split_ascii_whitespace().map(|c| c.parse::<i64>().unwrap()));
        let span = v.len() - 1;

        let (a, b) = (v[0].unsigned_abs() as u16, v[span].unsigned_abs() as u16);
        ends.entry((n, n as i8 - span as i8, a.min(b), a.max(b))).or_insert_with(|| (0, name.to_string())).0 += 1;

        // Remainder: sum of coefficient times (t^power modulo f).
        let mut r = [0i64; 8];
        for (i, &c) in v.iter().enumerate() {
            let p = &powers[(low + i as i32 + 60) as usize];
            for j in 0..8 {
                r[j] += c * p[j];
            }
        }
        residues.entry(r).or_insert_with(|| (0, name.to_string())).0 += 1;

        if r == [1, 0, 0, 0, 0, 0, 0, 0] {
            // V - 1 written from the power `start` upwards, then divided by f.
            let start = low.min(0);
            let end = (low + span as i32).max(0);
            let mut w = vec![0i64; (end - start + 1) as usize];
            for (i, &c) in v.iter().enumerate() {
                w[(low - start) as usize + i] = c;
            }
            w[(-start) as usize] -= 1;
            if let Some(first) = w.iter().position(|&c| c != 0) {
                let last = w.iter().rposition(|&c| c != 0).unwrap();
                let mut w: Vec<i64> = w[first..=last].to_vec();
                let length = w.len() - 8;
                if length <= 7 {
                    let mut u = Vec::with_capacity(length);
                    for i in 0..length {
                        let q = w[i];
                        u.push(q);
                        for j in 0..9 {
                            w[i + j] -= q * F[j];
                        }
                    }
                    assert!(w.iter().all(|&c| c == 0), "division by f left a remainder: {}", name);
                    quotients.entry((n, start + first as i32, u)).or_insert_with(|| (0, name.to_string())).0 += 1;
                }
            }
        }

        for &(m, limit) in LIMITS.iter() {
            let first = v.iter().position(|&c| c % m != 0).unwrap();
            let last = v.iter().rposition(|&c| c % m != 0).unwrap();
            if last - first <= limit {
                let reduced: Vec<u8> = v[first..=last].iter().map(|c| c.rem_euclid(m) as u8).collect();
                windows.entry((m as u8, (low + first as i32) as i8, reduced)).or_insert_with(|| (0, name.to_string())).0 += 1;
            }
        }
    }
    let open = |suffix: &str| BufWriter::new(File::create(format!("{}.{}", args[1], suffix)).unwrap());
    let join = |c: &[i64]| c.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ");
    let mut out = open("ends");
    for ((n, d, x, y), (count, example)) in &ends {
        writeln!(out, "{} {} {} {} {} {}", n, d, x, y, count, example).unwrap();
    }
    let mut out = open("residues");
    for (r, (count, example)) in &residues {
        writeln!(out, "{} {} {}", count, example, join(r)).unwrap();
    }
    let mut out = open("windows");
    for ((m, low, c), (count, example)) in &windows {
        let c: Vec<i64> = c.iter().map(|&x| x as i64).collect();
        writeln!(out, "{} {} {} {} {} {}", m, c.len() - 1, low, count, example, join(&c)).unwrap();
    }
    let mut out = open("quotients");
    for ((n, k, u), (count, example)) in &quotients {
        writeln!(out, "{} {} {} {} {}", n, k, count, example, join(u)).unwrap();
    }
    eprintln!("{} knots read", knots);
}
