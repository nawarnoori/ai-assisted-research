// Paper A uses this for test (b), the replacement of a crossing by rational tangles. How to run it: see README.md of the paper folder.
//! Look for crossings whose surroundings behave, modulo a number, like two plain strands.
//!
//!     tangle-scan MINIMUM < seeds.csv > records.csv
//!
//! Each input line is `name,knot_sig`. Take one crossing out of the diagram. What is left
//! has four loose ends; call it a tangle. Write a for the bracket of the diagram with the
//! crossing opened one way and b for the bracket with it opened the other way, and
//! delta = -A^2 - A^-2 for the value of a closed loop. The tangle is a multiple of two
//! plain strands exactly when a = delta * b or b = delta * a. Then every tangle put in
//! place of the crossing gives the bracket of the knot times the bracket of a small closed
//! diagram, and a row of crossings of any length gives the Jones polynomial of the knot.
//!
//! For every crossing of every knot the program works out d1 and d2, the largest numbers
//! that divide all coefficients of a - delta * b and of b - delta * a. The tangle is a
//! multiple of two plain strands modulo d1 and modulo d2; the value 0 means the relation
//! holds exactly. It writes
//!     name,knot_sig,crossing,d1,d2,terms of a,terms of b,terms after a crossing change
//! when d1 or d2 is 0 or at least MINIMUM, or when the last number is 1. The last number
//! counts the terms of A^-1 * a + A * b, the bracket of the knot with upper and lower
//! strand exchanged at this crossing. One term means that this change gives the unknot. One of a and b is the bracket of a knot, the
//! other of a link of two loops. A bracket with a single term belongs to the unknot (for
//! diagrams this small), and that is the case needed to glue two tangles into one knot. If the knot has Jones polynomial 1 modulo m and
//! m divides d1 or d2, the tangle is trivial modulo m.

#[path = "../bracket.rs"]
#[allow(dead_code)]
mod bracket;

use std::io::{self, BufRead, Write};

fn gcd(a: i64, b: i64) -> i64 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let rest = a % b;
        a = b;
        b = rest;
    }
    a
}

/// The largest number dividing every coefficient of first - delta * second, where
/// delta = -A^2 - A^-2. The value 0 means the two sides are equal.
fn relation(first: &bracket::Poly, second: &bracket::Poly) -> i64 {
    let mut cells = vec![0i64; bracket::LENGTH + 4];
    if first.low <= first.high {
        for cell in first.low..=first.high {
            cells[cell + 2] += first.cells[cell];
        }
    }
    if second.low <= second.high {
        for cell in second.low..=second.high {
            cells[cell + 4] += second.cells[cell];
            cells[cell] += second.cells[cell];
        }
    }
    cells.iter().fold(0, |g, &value| gcd(g, value))
}

fn main() {
    let minimum: i64 = std::env::args().nth(1).expect("usage: tangle-scan MINIMUM").parse().expect("MINIMUM must be a number");
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let (mut knots, mut found) = (0u64, 0u64);
    for line in stdin.lock().lines() {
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
        knots += 1;
        for crossing in 0..diagram.crossings.len() {
            let a = bracket::kauffman_bracket(&diagram, &[(crossing, true)]);
            let b = bracket::kauffman_bracket(&diagram, &[(crossing, false)]);
            if let (Some(a), Some(b)) = (a, b) {
                let (d1, d2) = (relation(&a, &b), relation(&b, &a));
                // The bracket after exchanging the two strands at this crossing.
                let mut changed = vec![0i64; bracket::LENGTH + 2];
                for (poly, shift) in [(&a, 0usize), (&b, 2usize)] {
                    if poly.low <= poly.high {
                        for cell in poly.low..=poly.high {
                            changed[cell + shift] += poly.cells[cell];
                        }
                    }
                }
                let changed_terms = changed.iter().filter(|&&value| value != 0).count();
                if d1 == 0 || d2 == 0 || d1.max(d2) >= minimum || changed_terms == 1 {
                    found += 1;
                    let terms = |poly: &bracket::Poly| {
                        if poly.low > poly.high { 0 } else { (poly.low..=poly.high).filter(|&cell| poly.cells[cell] != 0).count() }
                    };
                    writeln!(out, "{},{},{},{},{},{},{},{}", name, signature, crossing, d1, d2, terms(&a), terms(&b), changed_terms).expect("cannot write");
                }
            }
        }
    }
    eprintln!("{} knots read, {} crossings written", knots, found);
}
