// Paper A uses this for the computation of Jones polynomials from knot signatures and the searches built on it. How to run it: see README.md of the paper folder.
//! Find pairs of crossings that can both be used for gluing, one after the other.
//!
//!     pair-scan open < seeds.csv > pairs.csv
//!     pair-scan change < seeds.csv > pairs.csv
//!
//! Each input line is `name,knot_sig`. With "open", a crossing is usable when opening it
//! one of the two ways gives a bracket with a single term, which for drawings this small
//! means the unknot. With "change", a crossing is usable when exchanging its upper and
//! lower strand gives a bracket with a single term. For every two usable crossings of a
//! knot the program does the same to both at once and writes
//!     name,knot_sig,first crossing,second crossing,terms
//! where terms is the number of terms of that bracket. One term means the two crossings
//! can both be used: after gluing another knot in at the first, the second is still usable.

#[path = "../bracket.rs"]
#[allow(dead_code)]
mod bracket;

use std::io::{self, BufRead, Write};

fn terms(poly: &bracket::Poly) -> usize {
    if poly.low > poly.high {
        0
    } else {
        (poly.low..=poly.high).filter(|&cell| poly.cells[cell] != 0).count()
    }
}

/// Add `poly` times A^shift into `cells`, which has room for shifts of up to 4 either way.
fn add_shifted(cells: &mut [i64], poly: &bracket::Poly, shift: i32) {
    if poly.low <= poly.high {
        for cell in poly.low..=poly.high {
            cells[(cell as i32 + 4 + shift) as usize] += poly.cells[cell];
        }
    }
}

/// The number of terms of the bracket after exchanging the two strands at every crossing
/// in `changed`. A crossing is A * (one opening) + (other opening) / A; exchanged, the two
/// weights swap places.
fn terms_after_change(diagram: &bracket::Diagram, changed: &[usize]) -> Option<usize> {
    let mut cells = vec![0i64; bracket::LENGTH + 8];
    for ways in 0..(1usize << changed.len()) {
        let mut opened = Vec::new();
        let mut shift = 0;
        for (place, &crossing) in changed.iter().enumerate() {
            let way = (ways >> place) & 1 == 0;
            opened.push((crossing, way));
            shift += if way { -1 } else { 1 };
        }
        add_shifted(&mut cells, &bracket::kauffman_bracket(diagram, &opened)?, shift);
    }
    Some(cells.iter().filter(|&&value| value != 0).count())
}

fn main() {
    let change = match std::env::args().nth(1).as_deref() {
        Some("open") => false,
        Some("change") => true,
        _ => {
            eprintln!("usage: pair-scan open|change < seeds.csv > pairs.csv");
            std::process::exit(2);
        }
    };
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();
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
        if change {
            let usable: Vec<usize> = (0..diagram.crossings.len())
                .filter(|&crossing| terms_after_change(&diagram, &[crossing]) == Some(1))
                .collect();
            for first in 0..usable.len() {
                for second in first + 1..usable.len() {
                    if let Some(count) = terms_after_change(&diagram, &[usable[first], usable[second]]) {
                        writeln!(out, "{},{},{},{},{}", name, signature, usable[first], usable[second], count).expect("cannot write");
                    }
                }
            }
            continue;
        }
        // For each crossing, the way of opening it that gives the unknot, if there is one.
        let mut usable: Vec<(usize, bool)> = Vec::new();
        for crossing in 0..diagram.crossings.len() {
            for way in [true, false] {
                if let Some(poly) = bracket::kauffman_bracket(&diagram, &[(crossing, way)]) {
                    if terms(&poly) == 1 {
                        usable.push((crossing, way));
                    }
                }
            }
        }
        for first in 0..usable.len() {
            for second in first + 1..usable.len() {
                if usable[first].0 == usable[second].0 {
                    continue;
                }
                if let Some(poly) = bracket::kauffman_bracket(&diagram, &[usable[first], usable[second]]) {
                    writeln!(out, "{},{},{},{},{}", name, signature, usable[first].0, usable[second].0, terms(&poly))
                        .expect("cannot write");
                }
            }
        }
    }
}
