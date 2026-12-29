// Paper A uses this for test (a), the replacement of a crossing by a row of crossings. How to run it: see README.md of the paper folder.
//! (Copy of row-families.rs made by sed with the primes 5 and 7 in place of 2 and 3; the
//! arguments WIDTH_2 and WIDTH_3 are here the largest widths modulo 5 and modulo 7.)
//! Jones polynomials, modulo 2 and modulo 3, of the knots obtained from table knots by
//! replacing one crossing with a row of crossings, without drawing those knots.
//!
//!     row-families E MAX_J WIDTH_2 WIDTH_3 OUTPUT [print] < knots.csv
//!
//! Each input line is `name,knot_sig`. For a crossing c of a knot K let K(j) be K with c
//! replaced by a row of 2j - 1 crossings along which the two strands run in opposite
//! directions; K(1) = K and K(0) is K with c exchanged. Proposition 6.6 of
//! proof-draft-gluing.md gives
//!     V(K(j)) = V(K(0)) + (V(K(1)) - V(K(0))) (1 + s + ... + s^(j-1)),
//! and for j below 1 the bracket is -(s^-1 + ... + s^j), with s = t^(2 E sign(c)). E is 1
//! or -1 and fixes which way this program's sign of a crossing relates to the formula; the
//! right value is found once by census/row_families_check.py, which compares with Regina.
//!
//! For every knot, every crossing and every j from -MAX_J to MAX_J the program reduces
//! V(K(j)) modulo 2 and modulo 3 and keeps each different polynomial of width at most
//! WIDTH_2 (modulo 2) or WIDTH_3 (modulo 3) whose powers lie between -34 and 34, with the
//! first (knot, crossing, j) that gave it. At the end it writes them to OUTPUT as lines
//! `prime,lowest power,digits,name:crossing:j`, the form census/jones_modulo_p_windows.py
//! reads. With the last argument `print` it writes every polynomial in full to the
//! standard output as `name,crossing,j,lowest power|coefficients`, for the check.

#[path = "../bracket_wide.rs"]
#[allow(dead_code)]
mod bracket;

use std::collections::HashMap;
use std::io::{self, BufRead, Write};

/// A Laurent polynomial in t: the lowest power and the coefficients from there upwards.
#[derive(Clone, PartialEq, Debug)]
struct Laurent {
    low: i32,
    c: Vec<i64>,
}

impl Laurent {
    /// self + factor * other * t^shift
    fn add(&self, other: &Laurent, shift: i32, factor: i64) -> Laurent {
        let low = self.low.min(other.low + shift);
        let high = (self.low + self.c.len() as i32).max(other.low + shift + other.c.len() as i32);
        let mut c = vec![0i64; (high - low) as usize];
        for (k, v) in self.c.iter().enumerate() {
            c[(self.low - low) as usize + k] += v;
        }
        for (k, v) in other.c.iter().enumerate() {
            c[(other.low + shift - low) as usize + k] += factor * v;
        }
        Laurent { low, c }
    }
}

/// Turn a bracket, given as (power of A, coefficient) terms, into the Jones polynomial of
/// a diagram with the given writhe. Same rule as bracket::jones_from_signature.
fn jones_from_terms(terms: &[(i32, i64)], writhe: i32) -> Option<Laurent> {
    let sign: i64 = if writhe % 2 == 0 { 1 } else { -1 };
    let mut found: Vec<(i32, i64)> = Vec::new();
    for &(power, value) in terms {
        if value == 0 {
            continue;
        }
        let power_of_a = power + 3 * writhe;
        if power_of_a % 4 != 0 {
            return None;
        }
        found.push((power_of_a / 4, sign * value));
    }
    let low = found.iter().map(|t| t.0).min()?;
    let high = found.iter().map(|t| t.0).max()?;
    let mut c = vec![0i64; (high - low + 1) as usize];
    for (power, value) in found {
        c[(power - low) as usize] += value;
    }
    Some(Laurent { low, c })
}

/// The terms of weight_a * A * first + weight_b / A * second, as (power of A, coefficient).
fn combine(first: &bracket::Poly, shift_first: i32, second: &bracket::Poly, shift_second: i32) -> Vec<(i32, i64)> {
    let mut cells: HashMap<i32, i64> = HashMap::new();
    for (poly, shift) in [(first, shift_first), (second, shift_second)] {
        if poly.low > poly.high {
            continue;
        }
        for cell in poly.low..=poly.high {
            *cells.entry(cell as i32 - bracket::OFFSET + shift).or_insert(0) += poly.cells[cell];
        }
    }
    cells.into_iter().collect()
}

type Kept = HashMap<(i32, Vec<u8>), String>;

fn keep(kept: &mut Kept, poly: &Laurent, prime: i64, width: usize, label: &dyn Fn() -> String) {
    let values: Vec<u8> = poly.c.iter().map(|v| v.rem_euclid(prime) as u8).collect();
    let first = match values.iter().position(|&v| v != 0) {
        Some(first) => first,
        None => return,
    };
    let last = values.iter().rposition(|&v| v != 0).unwrap();
    let low = poly.low + first as i32;
    if last - first > width || low < -34 || low + (last - first) as i32 > 34 {
        return;
    }
    let key = (low, values[first..=last].to_vec());
    if !kept.contains_key(&key) {
        kept.insert(key, label());
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 6 {
        eprintln!("usage: row-families E MAX_J WIDTH_2 WIDTH_3 OUTPUT [print] < knots.csv");
        std::process::exit(2);
    }
    let e: i32 = args[1].parse().expect("E must be 1 or -1");
    let max_j: i32 = args[2].parse().expect("MAX_J must be a number");
    let width_2: usize = args[3].parse().expect("WIDTH_2 must be a number");
    let width_3: usize = args[4].parse().expect("WIDTH_3 must be a number");
    let print = args.len() > 6 && args[6] == "print";
    let mut kept_2: Kept = HashMap::new();
    let mut kept_3: Kept = HashMap::new();
    let (mut knots, mut crossings_done) = (0u64, 0u64);
    let stdout = io::stdout();
    let mut out = stdout.lock();
    for line in io::stdin().lock().lines() {
        let line = line.expect("cannot read the input");
        let mut fields = line.split(',');
        let (name, signature) = match (fields.next(), fields.next()) {
            (Some(name), Some(signature)) => (name, signature),
            _ => continue,
        };
        let diagram = match bracket::decode(signature) {
            Some(diagram) => diagram,
            None => continue,
        };
        let table = match bracket::jones_from_signature(signature) {
            Some(jones) => Laurent { low: jones.lowest_power, c: jones.coefficients },
            None => continue,
        };
        knots += 1;
        for crossing in 0..diagram.crossings.len() {
            // The two ways of opening this crossing, each with weight 1.
            let open_a = match bracket::kauffman_bracket(&diagram, &[(crossing, true)]) {
                Some(poly) => poly,
                None => continue,
            };
            let open_b = match bracket::kauffman_bracket(&diagram, &[(crossing, false)]) {
                Some(poly) => poly,
                None => continue,
            };
            // The knot itself is A * open_a + open_b / A. This must reproduce the table
            // polynomial; it guards the two openings against being mixed up.
            let v1 = jones_from_terms(&combine(&open_a, 1, &open_b, -1), diagram.writhe);
            assert_eq!(v1.as_ref(), Some(&table), "the two openings do not add up for {}", name);
            // Exchanging the crossing swaps the two weights and changes the writhe by two.
            let sign = diagram.signs[crossing];
            let v0 = match jones_from_terms(&combine(&open_a, -1, &open_b, 1), diagram.writhe - 2 * sign) {
                Some(poly) => poly,
                None => continue,
            };
            crossings_done += 1;
            let difference = table.add(&v0, 0, -1);
            let step = 2 * e * sign;
            for j in -max_j..=max_j {
                // V(K(j)) = V(K(0)) + difference * [j], where [j] = 1 + s + ... + s^(j-1)
                // for j above 0 and -(s^-1 + ... + s^j) for j below 0.
                let mut poly = v0.clone();
                if j > 0 {
                    for k in 0..j {
                        poly = poly.add(&difference, step * k, 1);
                    }
                } else {
                    for k in 1..=-j {
                        poly = poly.add(&difference, -step * k, -1);
                    }
                }
                if print {
                    let text: Vec<String> = poly.c.iter().map(|v| v.to_string()).collect();
                    writeln!(out, "{},{},{},{}|{}", name, crossing, j, poly.low, text.join(" ")).unwrap();
                }
                let label = || format!("{}:{}:{}", name, crossing, j);
                keep(&mut kept_2, &poly, 5, width_2, &label);
                keep(&mut kept_3, &poly, 7, width_3, &label);
            }
        }
    }
    let mut file = std::fs::File::create(&args[5]).expect("cannot create the output file");
    for (prime, kept) in [(5, &kept_2), (7, &kept_3)] {
        let mut keys: Vec<&(i32, Vec<u8>)> = kept.keys().collect();
        keys.sort();
        for key in keys {
            let digits: String = key.1.iter().map(|v| (b'0' + v) as char).collect();
            writeln!(file, "{},{},{},{}", prime, key.0, digits, kept[key]).unwrap();
        }
    }
    eprintln!(
        "{}: {} knots, {} crossings, {} polynomials modulo 5, {} modulo 7",
        args[5], knots, crossings_done, kept_2.len(), kept_3.len()
    );
}
