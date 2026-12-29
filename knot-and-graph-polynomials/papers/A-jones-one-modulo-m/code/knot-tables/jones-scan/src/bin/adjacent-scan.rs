// Paper A uses this for the computation of Jones polynomials from knot signatures and the searches built on it. How to run it: see README.md of the paper folder.
//! Find knots with three crossings such that exchanging the strands at any one of them,
//! any two of them, or all three, gives the unknot.
//!
//!     adjacent-scan WORKERS < lines of `name,knot_sig` > triples.csv
//!
//! Such a knot is called "3-adjacent to the unknot" in the literature (Askitas and
//! Kalfagianni). It matters for gluing: a knot with two such crossings lets two other
//! knots be glued in, and a knot with three lets three be glued in, so the numbers that
//! divide V - 1 multiply three at a time.
//!
//! For each knot the program lists the crossings whose exchange gives a bracket with a
//! single term (for drawings this small that means the unknot), then the pairs of those
//! crossings whose joint exchange does, then the triples in which all three pairs and
//! the triple itself do. It writes one line per triple:
//!     name,knot_sig,first,second,third
//! and prints to the error stream how many knots had a usable crossing, a pair, a triple.

#[path = "../bracket.rs"]
#[allow(dead_code)]
mod bracket;

use std::io::{self, BufRead, Write};

/// The number of terms of the bracket after exchanging the two strands at every crossing
/// in `changed`. A crossing is A * (one opening) + (other opening) / A; exchanged, the two
/// weights swap places.
fn terms_after_change(diagram: &bracket::Diagram, changed: &[usize]) -> Option<usize> {
    let mut cells = vec![0i64; bracket::LENGTH + 8];
    for ways in 0..(1usize << changed.len()) {
        let mut opened = Vec::new();
        let mut shift = 0i32;
        for (place, &crossing) in changed.iter().enumerate() {
            let way = (ways >> place) & 1 == 0;
            opened.push((crossing, way));
            shift += if way { -1 } else { 1 };
        }
        let poly = bracket::kauffman_bracket(diagram, &opened)?;
        if poly.low <= poly.high {
            for cell in poly.low..=poly.high {
                cells[(cell as i32 + 4 + shift) as usize] += poly.cells[cell];
            }
        }
    }
    Some(cells.iter().filter(|&&value| value != 0).count())
}

/// (lines to write, has a usable crossing, has a pair, has a triple) for one knot.
fn examine(name: &str, signature: &str) -> (String, bool, bool, bool) {
    let mut text = String::new();
    let diagram = match bracket::decode(signature) {
        Some(diagram) => diagram,
        None => return (text, false, false, false),
    };
    let unknots = |changed: &[usize]| terms_after_change(&diagram, changed) == Some(1);
    let usable: Vec<usize> = (0..diagram.crossings.len()).filter(|&crossing| unknots(&[crossing])).collect();
    let count = usable.len();
    let mut pair = vec![vec![false; count]; count];
    let mut any_pair = false;
    for first in 0..count {
        for second in first + 1..count {
            if unknots(&[usable[first], usable[second]]) {
                pair[first][second] = true;
                any_pair = true;
            }
        }
    }
    let mut any_triple = false;
    for first in 0..count {
        for second in first + 1..count {
            for third in second + 1..count {
                if pair[first][second] && pair[first][third] && pair[second][third]
                    && unknots(&[usable[first], usable[second], usable[third]])
                {
                    any_triple = true;
                    text.push_str(&format!("{},{},{},{},{}\n", name, signature, usable[first], usable[second], usable[third]));
                }
            }
        }
    }
    (text, count > 0, any_pair, any_triple)
}

fn main() {
    let workers: usize = std::env::args().nth(1).and_then(|text| text.parse().ok()).unwrap_or_else(|| {
        eprintln!("usage: adjacent-scan WORKERS < lines of name,knot_sig > triples.csv");
        std::process::exit(2);
    });
    let lines: Vec<String> = io::stdin().lock().lines().map(|line| line.expect("cannot read the input")).collect();
    let share = lines.len().div_ceil(workers.max(1)).max(1);
    let results: Vec<(String, [usize; 3])> = std::thread::scope(|scope| {
        let handles: Vec<_> = lines
            .chunks(share)
            .map(|chunk| {
                scope.spawn(move || {
                    let mut text = String::new();
                    let mut counts = [0usize; 3];
                    for line in chunk {
                        let mut fields = line.split(',');
                        if let (Some(name), Some(signature)) = (fields.next(), fields.next()) {
                            let (found, one, two, three) = examine(name, signature);
                            text.push_str(&found);
                            counts[0] += one as usize;
                            counts[1] += two as usize;
                            counts[2] += three as usize;
                        }
                    }
                    (text, counts)
                })
            })
            .collect();
        handles.into_iter().map(|handle| handle.join().expect("a worker failed")).collect()
    });
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let mut totals = [0usize; 3];
    for (text, counts) in results {
        out.write_all(text.as_bytes()).expect("cannot write");
        for place in 0..3 {
            totals[place] += counts[place];
        }
    }
    eprintln!(
        "{} knots read; {} have a crossing whose exchange gives the unknot, {} have two that also work together, {} have three",
        lines.len(), totals[0], totals[1], totals[2]
    );
}
