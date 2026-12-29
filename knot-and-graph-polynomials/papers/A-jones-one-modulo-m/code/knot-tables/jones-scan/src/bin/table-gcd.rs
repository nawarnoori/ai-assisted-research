// Paper A uses this for the comparison with the Dartmouth table of Jones polynomials. How to run it: see README.md of the paper folder.
//! Reads a published table of Jones polynomials and reports every knot whose polynomial
//! is 1 modulo some m >= 2.
//!
//! Input (standard input): one knot per line, `NAME,POLYNOMIAL`, where the polynomial is
//! written in a variable x as in the tables of knots.dartmouth.edu, for example
//! `-x^26+x^24-x^22+x^14+x^10` or `1-x^-6+2x^-12`. Which power of x stands for t does
//! not matter here, because the test only looks at the coefficients.
//!
//! For each line the program subtracts 1 from the constant term and takes the greatest
//! common divisor g of all coefficients that remain. The Jones polynomial is 1 modulo m
//! exactly when m divides g. Lines with g >= 2, and lines with g = 0 (the polynomial is
//! exactly 1), are printed as `NAME,g,POLYNOMIAL`. The number of lines read and the
//! number of lines for each g go to standard error at the end.
//!
//! The program also prints every knot whose polynomial is, modulo m = 2, 3, 4, 5 or 7, a
//! single power of x other than x^0 with coefficient 1 (`NAME,single M POWER,POLYNOMIAL`).
//!
//! This is an independent check of the project's own census, which computes the
//! polynomials itself: here the polynomials come from someone else's computation.
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};

fn gcd(a: i64, b: i64) -> i64 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Splits a polynomial into its terms and returns the map from power to coefficient.
/// A line that cannot be parsed gives None, so that it is reported and not skipped silently.
fn parse(poly: &str) -> Option<BTreeMap<i64, i64>> {
    let bytes = poly.as_bytes();
    let mut terms = BTreeMap::new();
    let mut i = 0;
    while i < bytes.len() {
        // Sign of the term; the first term may have none.
        let mut sign = 1i64;
        if bytes[i] == b'+' {
            i += 1;
        } else if bytes[i] == b'-' {
            sign = -1;
            i += 1;
        }
        // Digits of the coefficient; none means 1 (as in `-x^26`).
        let start = i;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            i += 1;
        }
        let digits = &poly[start..i];
        let mut power = 0i64;
        let mut has_x = false;
        if i < bytes.len() && bytes[i] == b'x' {
            has_x = true;
            i += 1;
            power = 1;
            if i < bytes.len() && bytes[i] == b'^' {
                i += 1;
                let p_start = i;
                if i < bytes.len() && bytes[i] == b'-' {
                    i += 1;
                }
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                power = poly[p_start..i].parse().ok()?;
            }
        }
        if digits.is_empty() && !has_x {
            return None;
        }
        let coefficient: i64 = if digits.is_empty() { 1 } else { digits.parse().ok()? };
        *terms.entry(power).or_insert(0) += sign * coefficient;
    }
    Some(terms)
}

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let mut read = 0u64;
    let mut unreadable = 0u64;
    let mut counts: BTreeMap<i64, u64> = BTreeMap::new();
    let mut singles: BTreeMap<(i64, i64), u64> = BTreeMap::new();
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        read += 1;
        let (name, poly) = match line.split_once(',') {
            Some(parts) => parts,
            None => {
                unreadable += 1;
                eprintln!("no comma in line: {}", line);
                continue;
            }
        };
        let mut terms = match parse(poly) {
            Some(t) => t,
            None => {
                unreadable += 1;
                eprintln!("cannot read polynomial: {}", line);
                continue;
            }
        };
        // Second test, before 1 is subtracted: is the polynomial a single power of x
        // modulo m, with coefficient 1 and a power other than 0? Such lines are printed
        // as `NAME,single M POWER,POLYNOMIAL`, where POWER is the power of x.
        for m in [2i64, 3, 4, 5, 7] {
            let mut left: Vec<(i64, i64)> = Vec::new();
            for (&power, &c) in terms.iter() {
                if c.rem_euclid(m) != 0 {
                    left.push((power, c.rem_euclid(m)));
                    if left.len() > 1 {
                        break;
                    }
                }
            }
            if left.len() == 1 && left[0].1 == 1 && left[0].0 != 0 {
                *singles.entry((m, left[0].0)).or_insert(0) += 1;
                writeln!(out, "{},single {} {},{}", name, m, left[0].0, poly).unwrap();
            }
        }
        *terms.entry(0).or_insert(0) -= 1;
        let g = terms.values().fold(0i64, |g, &c| gcd(g, c));
        if g != 1 {
            *counts.entry(g).or_insert(0) += 1;
            writeln!(out, "{},{},{}", name, g, poly).unwrap();
        }
    }
    eprintln!("{} lines read, {} unreadable", read, unreadable);
    for ((m, power), n) in &singles {
        eprintln!("single power modulo {}: x^{}: {} knots", m, power, n);
    }
    for (g, n) in &counts {
        eprintln!("g = {}: {} knots", g, n);
    }
}
