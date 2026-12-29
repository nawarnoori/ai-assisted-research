// Paper A uses this for test (c), the replacement of several crossings. How to run it: see README.md of the paper folder.
//! Test the knots found by the twist search for a crossing that can be used for gluing.
//!
//!     twisted-scan WORKERS MINIMUM_G [DEPTH] < records.csv > usable.csv
//!
//! Each input line is a line written by twist-search:
//!     name,knot_sig,CROSSING:DIRECTION:N ...,total crossings,kind,g,lowest power|coefficients
//! Lines with g below MINIMUM_G are skipped. For the others the program draws the twisted
//! knot: it replaces each chosen crossing of the seed by a row of N crossings, exactly as
//! build_twisted.py does. It then looks at every crossing of that drawing and asks: is
//! there a rational tangle (a tangle made by twisting two strands around each other, first
//! one way, then the other, and so on) that gives the unknot when put in place of this
//! crossing? Such a crossing lets the knot be glued to another knot so that the moduli
//! multiply (see proof-draft-gluing.md). It writes
//!     name,rows,total crossings,g,crossing in the drawing,seed crossing it came from,word
//! The word says which rational tangle: starting from the crossing itself, each letter
//! adds one twist: H and h add a crossing sideways (of one kind or the other), V and v add
//! one above. So "h" and "v" are the two ways of opening the crossing, and "hh" is the
//! crossing with upper and lower strand exchanged. Words of up to DEPTH letters (6 when
//! DEPTH is left out) are tried and the shortest that works is written.
//!
//! The test is on the bracket: with a and b the brackets of the drawing with the crossing
//! opened the two ways, a rational tangle with bracket pair (f, g) in its place gives
//! f * a + g * b, and a single term means the unknot.
//!
//! As a check on the drawing, the program also computes the bracket of the whole twisted
//! knot and compares its coefficients with the polynomial on the input line. The number
//! of lines that fail this comparison is printed at the end and should be 0.

#[path = "../bracket_wide.rs"]
#[allow(dead_code)]
mod bracket;
#[path = "../rational.rs"]
mod rational;
use rational::{rational_tangles, Rational};

use std::io::{self, BufRead, Write};

const LIMIT: usize = 64;

fn terms(poly: &bracket::Poly) -> usize {
    if poly.low > poly.high {
        0
    } else {
        (poly.low..=poly.high).filter(|&cell| poly.cells[cell] != 0).count()
    }
}

/// The crossings of a row of |n| crossings that replaces `crossing`, as in build_twisted.py.
/// `next_arc` is the first unused arc number and is moved on.
fn row(crossing: [u8; 4], n: i32, direction: u8, next_arc: &mut usize) -> Vec<[u8; 4]> {
    let [a, b, c, d] = crossing;
    let count = n.unsigned_abs() as usize;
    let mut chain = |from: u8, to: u8| -> Vec<u8> {
        let mut arcs = vec![from];
        for _ in 1..count {
            arcs.push(*next_arc as u8);
            *next_arc += 1;
        }
        arcs.push(to);
        arcs
    };
    let mut result = Vec::with_capacity(count);
    if direction == 0 {
        let e = chain(a, d);
        let f = chain(b, c);
        for i in 1..=count {
            result.push(if n > 0 { [e[i - 1], f[i - 1], f[i], e[i]] } else { [f[i - 1], f[i], e[i], e[i - 1]] });
        }
    } else {
        let g = chain(a, b);
        let h = chain(d, c);
        for i in 1..=count {
            result.push(if n > 0 { [g[i - 1], g[i], h[i], h[i - 1]] } else { [g[i], h[i], h[i - 1], g[i - 1]] });
        }
    }
    result
}

/// The number of terms of f * a + g * b.
fn terms_of_filling(tangle: &Rational, a: &bracket::Poly, b: &bracket::Poly, cells: &mut Vec<i64>) -> usize {
    const MARGIN: i32 = 64;
    cells.iter_mut().for_each(|cell| *cell = 0);
    for (small, poly) in [(&tangle.f, a), (&tangle.g, b)] {
        if poly.low > poly.high {
            continue;
        }
        for &(power, value) in small {
            for cell in poly.low..=poly.high {
                cells[(cell as i32 + power + MARGIN) as usize] += value * poly.cells[cell];
            }
        }
    }
    cells.iter().filter(|&&value| value != 0).count()
}

/// What one input line led to: the lines to write, and whether it was skipped or failed.
#[derive(Default)]
struct Outcome {
    lines: String,
    examined: u64,
    too_large: u64,
    mismatch: u64,
}

fn handle(line: &str, minimum: i64, tangles: &[Rational], outcome: &mut Outcome) {
    let fields: Vec<&str> = line.split(',').collect();
    if fields.len() != 7 {
        return;
    }
    let g: i64 = match fields[5].parse() {
        Ok(g) => g,
        Err(_) => return,
    };
    if g < minimum {
        return;
    }
    let seed = match bracket::decode(fields[1]) {
        Some(seed) => seed,
        None => return,
    };
    let mut chosen: Vec<(usize, u8, i32)> = Vec::new();
    let mut extra = 0usize;
    for part in fields[2].split_whitespace() {
        let numbers: Vec<i64> = part.split(':').filter_map(|x| x.parse().ok()).collect();
        if numbers.len() != 3 {
            return;
        }
        chosen.push((numbers[0] as usize, numbers[1] as u8, numbers[2] as i32));
        extra += numbers[2].unsigned_abs() as usize - 1;
    }
    if seed.crossings.len() + extra > LIMIT {
        outcome.too_large += 1;
        return;
    }
    let mut next_arc = 2 * seed.crossings.len();
    let mut crossings: Vec<[u8; 4]> = Vec::new();
    let mut origin: Vec<usize> = Vec::new();
    for (index, &crossing) in seed.crossings.iter().enumerate() {
        match chosen.iter().find(|item| item.0 == index) {
            Some(&(_, direction, n)) => {
                for new in row(crossing, n, direction, &mut next_arc) {
                    crossings.push(new);
                    origin.push(index);
                }
            }
            None => {
                crossings.push(crossing);
                origin.push(index);
            }
        }
    }
    let total = crossings.len();
    let diagram = bracket::Diagram { crossings, signs: vec![0; total], writhe: 0 };
    outcome.examined += 1;

    // The check on the drawing: the coefficients of its bracket, taken at every fourth
    // power of A and without zeros at the two ends, are the coefficients of the Jones
    // polynomial on the line, up to one sign and up to the order they are read in.
    let expected: Vec<i64> = fields[6].split('|').nth(1).unwrap_or("").split_whitespace().filter_map(|x| x.parse().ok()).collect();
    let agrees = match bracket::kauffman_bracket(&diagram, &[]) {
        Some(whole) => {
            let cells: Vec<usize> = (0..bracket::LENGTH).filter(|&cell| whole.cells[cell] != 0).collect();
            match (cells.first(), cells.last()) {
                (Some(&low), Some(&high)) => {
                    let found: Vec<i64> = (low..=high).step_by(4).map(|cell| whole.cells[cell]).collect();
                    let negated: Vec<i64> = found.iter().map(|value| -value).collect();
                    let backwards: Vec<i64> = expected.iter().rev().cloned().collect();
                    (high - low) % 4 == 0 && [&found, &negated].iter().any(|list| **list == expected || **list == backwards)
                }
                _ => false,
            }
        }
        None => false,
    };
    if !agrees {
        if std::env::var("SHOW_MISMATCH").is_ok() {
            eprintln!("drawing check failed for {} {}", fields[0], fields[2]);
        }
        outcome.mismatch += 1;
        return;
    }

    let mut cells = vec![0i64; bracket::LENGTH + 128];
    for crossing in 0..total {
        let a = bracket::kauffman_bracket(&diagram, &[(crossing, true)]);
        let b = bracket::kauffman_bracket(&diagram, &[(crossing, false)]);
        let (a, b) = match (a, b) {
            (Some(a), Some(b)) => (a, b),
            _ => continue,
        };
        // The tangles are in order of word length, so the first that works is a shortest.
        if let Some(tangle) = tangles.iter().find(|tangle| terms_of_filling(tangle, &a, &b, &mut cells) == 1) {
            outcome.lines.push_str(&format!(
                "{},{},{},{},{},{},{}\n",
                fields[0], fields[2].replace(' ', "_"), total, g, crossing, origin[crossing], tangle.word
            ));
        }
    }
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if arguments.len() != 2 && arguments.len() != 3 {
        eprintln!("usage: twisted-scan WORKERS MINIMUM_G [DEPTH] < records.csv > usable.csv");
        std::process::exit(2);
    }
    let workers: usize = arguments[0].parse().expect("WORKERS must be a number");
    let minimum: i64 = arguments[1].parse().expect("MINIMUM_G must be a number");
    // Without DEPTH, words of up to 6 letters are tried (191 rational tangles).
    let depth: usize = arguments.get(2).map_or(6, |text| text.parse().expect("DEPTH must be a number"));
    let tangles = rational_tangles(depth);
    let tangles = &tangles;
    eprintln!("{} rational tangles are tried at each crossing", tangles.len());
    let lines: Vec<String> = io::stdin().lock().lines().map(|line| line.expect("cannot read the input")).collect();
    let share = lines.len().div_ceil(workers.max(1)).max(1);
    let outcomes: Vec<Outcome> = std::thread::scope(|scope| {
        let handles: Vec<_> = lines
            .chunks(share)
            .map(|part| {
                scope.spawn(move || {
                    let mut outcome = Outcome::default();
                    for line in part {
                        handle(line, minimum, tangles, &mut outcome);
                    }
                    outcome
                })
            })
            .collect();
        handles.into_iter().map(|handle| handle.join().expect("a worker failed")).collect()
    });
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let (mut examined, mut too_large, mut mismatch, mut written) = (0, 0, 0, 0);
    for outcome in &outcomes {
        out.write_all(outcome.lines.as_bytes()).expect("cannot write");
        examined += outcome.examined;
        too_large += outcome.too_large;
        mismatch += outcome.mismatch;
        written += outcome.lines.lines().count();
    }
    eprintln!(
        "{} lines read, {} knots examined, {} too large, {} failed the drawing check, {} usable crossings written",
        lines.len(), examined, too_large, mismatch, written
    );
}
