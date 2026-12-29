// Paper A uses this for the computation of Jones polynomials from knot signatures and the searches built on it. How to run it: see README.md of the paper folder.
//! Look at every crossing of every knot for a piece that the gluing rule can use.
//!
//!     site-scan WORKERS MINIMUM [DEPTH] < knots.csv > sites.csv
//!
//! Each input line starts `name,knot_sig`. Removing one crossing from a knot drawing leaves
//! a tangle with four ends. The gluing rule (proof-draft-gluing.md) needs a tangle X with
//! two properties: modulo some number m it is a multiple of a rational tangle, and putting
//! some rational tangle in place of the removed crossing gives the unknot. Earlier scans
//! only asked whether X is a multiple of plain strands, and only for knots whose own
//! polynomial is trivial modulo m. This program asks the general question for any knot.
//!
//! With a and b the brackets of the drawing with the crossing opened the two ways, a
//! rational tangle with bracket pair (f, g) outside the hole pairs with the two openings
//! as (f * delta + g, f + g * delta), where delta = -A^2 - A^-2. X is a multiple of it
//! modulo m exactly when m divides every coefficient of
//!     a * (f + g * delta) - b * (f * delta + g).
//! The program computes the largest such m for every rational tangle of up to DEPTH twists
//! (6 if left out) and writes a line when the best m is at least MINIMUM:
//!     name,knot_sig,crossing,m,word of that rational tangle,word of an unknot filling,factor
//! The words are those of twisted-scan ("-" for the single crossing itself). The last field
//! is the shortest rational tangle that gives the unknot when put in place of the crossing,
//! or "none". The field "factor" says whether the factor of proportionality looks like
//! plus or minus a power of A ("unit", the only useful case) or not. A tangle that is exactly a rational tangle (the expression above is zero)
//! is of no use and is skipped.

#[path = "../bracket.rs"]
#[allow(dead_code)]
mod bracket;
#[path = "../rational.rs"]
mod rational;
use rational::{combine, rational_tangles, Rational, Small};

use std::io::{self, BufRead, Write};

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

/// The non-zero terms of a bracket polynomial as (power of A, coefficient) pairs.
fn terms_of(poly: &bracket::Poly) -> Small {
    if poly.low > poly.high {
        return Vec::new();
    }
    (poly.low..=poly.high)
        .filter(|&cell| poly.cells[cell] != 0)
        .map(|cell| (cell as i32 - bracket::OFFSET, poly.cells[cell]))
        .collect()
}

/// The largest number dividing every coefficient of a * x - b * y, or 0 if that is zero.
/// Stops early with 1 as soon as the coefficients seen share no factor of at least `minimum`.
fn content_of_difference(a: &Small, x: &Small, b: &Small, y: &Small, minimum: i64, cells: &mut Vec<i64>) -> i64 {
    const MARGIN: i32 = 400;
    let mut low = usize::MAX;
    let mut high = 0;
    for (first, second, sign) in [(a, x, 1i64), (b, y, -1i64)] {
        for &(power, value) in first {
            for &(other_power, other_value) in second {
                let place = (power + other_power + MARGIN) as usize;
                cells[place] += sign * value * other_value;
                low = low.min(place);
                high = high.max(place);
            }
        }
    }
    let mut content = 0;
    if low <= high {
        for cell in cells[low..=high].iter_mut() {
            if content != 1 {
                content = gcd(content, *cell);
                if content != 0 && content < minimum {
                    content = 1;
                }
            }
            *cell = 0;
        }
    }
    content
}

/// The number of terms of f * a + g * b.
fn terms_of_filling(tangle: &Rational, a: &Small, b: &Small, cells: &mut Vec<i64>) -> usize {
    const MARGIN: i32 = 400;
    let mut low = usize::MAX;
    let mut high = 0;
    for (small, poly) in [(&tangle.f, a), (&tangle.g, b)] {
        for &(power, value) in small {
            for &(other_power, other_value) in poly {
                let place = (power + other_power + MARGIN) as usize;
                cells[place] += value * other_value;
                low = low.min(place);
                high = high.max(place);
            }
        }
    }
    let mut count = 0;
    if low <= high {
        for cell in cells[low..=high].iter_mut() {
            if *cell != 0 {
                count += 1;
            }
            *cell = 0;
        }
    }
    count
}

/// One rational tangle outside the hole: its word, and how it pairs with the two openings.
struct Outside {
    word: String,
    with_a: Small,
    with_b: Small,
}

fn handle(line: &str, minimum: i64, outside: &[Outside], fillings: &[Rational], out: &mut String, cells: &mut Vec<i64>) {
    let mut fields = line.split(',');
    let (name, signature) = match (fields.next(), fields.next()) {
        (Some(name), Some(signature)) => (name, signature),
        _ => return,
    };
    let Some(diagram) = bracket::decode(signature) else { return };
    for crossing in 0..diagram.crossings.len() {
        let a = bracket::kauffman_bracket(&diagram, &[(crossing, true)]);
        let b = bracket::kauffman_bracket(&diagram, &[(crossing, false)]);
        let (a, b) = match (a, b) {
            (Some(a), Some(b)) => (terms_of(&a), terms_of(&b)),
            _ => continue,
        };
        let mut best = (0i64, "");
        let mut best_tangle: Option<&Outside> = None;
        for tangle in outside {
            // X is a multiple of this tangle when a * with_b - b * with_a vanishes.
            let content = content_of_difference(&a, &tangle.with_b, &b, &tangle.with_a, minimum, cells);
            if content == 0 {
                // X is exactly a rational tangle here, so nothing new can come of it.
                best = (0, "");
                break;
            }
            if content > best.0 {
                best = (content, &tangle.word);
                best_tangle = Some(tangle);
            }
        }
        if best.0 >= minimum {
            let filling = fillings
                .iter()
                .find(|tangle| terms_of_filling(tangle, &a, &b, cells) == 1)
                .map_or("none", |tangle| tangle.word.as_str());
            // "Proportional" allows any factor. Only a factor that is plus or minus a power
            // of A makes the tangle usable, and then both openings have, modulo m, as many
            // terms as the rational tangle's own pairings.
            let count = |poly: &Small| poly.iter().filter(|term| term.1 % best.0 != 0).count();
            let tangle = best_tangle.expect("a best tangle was recorded");
            let same = count(&a) == count(&tangle.with_a) && count(&b) == count(&tangle.with_b);
            out.push_str(&format!(
                "{},{},{},{},{},{},{}\n",
                name, signature, crossing, best.0, best.1, filling, if same { "unit" } else { "not a unit" }
            ));
        }
    }
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if arguments.len() != 2 && arguments.len() != 3 {
        eprintln!("usage: site-scan WORKERS MINIMUM [DEPTH] < knots.csv > sites.csv");
        std::process::exit(2);
    }
    let workers: usize = arguments[0].parse().expect("WORKERS must be a number");
    let minimum: i64 = arguments[1].parse().expect("MINIMUM must be a number");
    let depth: usize = arguments.get(2).map_or(6, |text| text.parse().expect("DEPTH must be a number"));
    let fillings = rational_tangles(depth);
    // Outside the hole the single crossing itself counts too; rational_tangles leaves it out.
    let delta: Small = vec![(-2, -1), (2, -1)];
    let times_delta = |poly: &Small| -> Small {
        let empty: Small = Vec::new();
        let shifted_down = combine(poly, -2, -1, &empty, 0, 1);
        combine(&shifted_down, 0, 1, poly, 2, -1)
    };
    let _ = &delta;
    let mut pairs: Vec<(String, Small, Small)> = vec![("-".to_string(), vec![(1, 1)], vec![(-1, 1)])];
    pairs.extend(fillings.iter().map(|tangle| (tangle.word.clone(), tangle.f.clone(), tangle.g.clone())));
    let outside: Vec<Outside> = pairs
        .into_iter()
        .map(|(word, f, g)| Outside {
            word,
            with_a: combine(&times_delta(&f), 0, 1, &g, 0, 1),
            with_b: combine(&f, 0, 1, &times_delta(&g), 0, 1),
        })
        .collect();
    let (outside, fillings) = (&outside, &fillings);
    eprintln!("{} rational tangles are tried at each crossing", outside.len());
    let lines: Vec<String> = io::stdin().lock().lines().map(|line| line.expect("cannot read the input")).collect();
    let share = lines.len().div_ceil(workers.max(1)).max(1);
    let outputs: Vec<String> = std::thread::scope(|scope| {
        let handles: Vec<_> = lines
            .chunks(share)
            .map(|part| {
                scope.spawn(move || {
                    let mut out = String::new();
                    let mut cells = vec![0i64; 800];
                    for line in part {
                        handle(line, minimum, outside, fillings, &mut out, &mut cells);
                    }
                    out
                })
            })
            .collect();
        handles.into_iter().map(|handle| handle.join().expect("a worker failed")).collect()
    });
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let mut written = 0;
    for output in &outputs {
        out.write_all(output.as_bytes()).expect("cannot write");
        written += output.lines().count();
    }
    eprintln!("{} lines read, {} crossings written", lines.len(), written);
}
