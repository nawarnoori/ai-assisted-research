// Paper A uses this for test (c), the replacement of several crossings. How to run it: see README.md of the paper folder.
//! Make new knots from the knots of a table by twisting, and record those whose Jones
//! polynomial is 1 modulo a number of at least a given size.
//!
//! Usage:   twist-search WORKERS PLACES MAXIMUM_ROW MINIMUM_G < seeds.csv > records.csv
//!
//! Each input line is `name,knot_sig,...`. For every such knot, every choice of PLACES of
//! its crossings (1 to 4) is replaced by rows of crossings: each chosen crossing becomes
//! a row of n crossings twisted the same way, for every odd n from -MAXIMUM_ROW to
//! MAXIMUM_ROW (n = 1 is the crossing itself, a negative n is a row of crossings of the
//! opposite kind). A row can run in two directions and both are tried. For each new knot
//! the program computes the Jones polynomial V and the largest number g dividing every
//! coefficient of V - 1, and writes a line when g is at least MINIMUM_G:
//!     name,knot_sig,CROSSING:DIRECTION:N ...,total crossings,one,g,lowest power|coefficients
//! It also writes a line, with "single term" in place of "one", when a number g of at least
//! MINIMUM_G divides every coefficient of V except one, so that V is a single power of t
//! modulo g.
//!
//! Why it is fast: the bracket of a diagram with a row of n crossings is a weighted sum of
//! the brackets of the two diagrams in which the original crossing is opened one way or the
//! other, and the weights depend only on n. So 2^PLACES bracket computations per choice of
//! crossings give the polynomial for every combination of row lengths.
//! The same formulas are in twist_family.py and multi_twist.py, which were checked against
//! known knots and against Regina.

#[path = "../bracket.rs"]
mod bracket;

use std::io::{self, BufRead, Write};
use std::sync::mpsc;
use std::sync::{Arc, Mutex};

/// Powers of A from -WIDE_OFFSET to WIDE_OFFSET - 1 are stored for the twisted knots,
/// which have many more crossings than the seed knots.
const WIDE_OFFSET: i32 = 512;
const WIDE_LENGTH: usize = 2 * WIDE_OFFSET as usize;

/// A polynomial in A and 1/A with room for the twisted knots.
#[derive(Clone)]
struct Wide {
    cells: Vec<i64>,
    low: usize,
    high: usize,
}

impl Wide {
    fn zero() -> Wide {
        Wide { cells: vec![0; WIDE_LENGTH], low: WIDE_LENGTH, high: 0 }
    }

    fn from_bracket(poly: &bracket::Poly) -> Wide {
        let mut wide = Wide::zero();
        if poly.low <= poly.high {
            let shift = (WIDE_OFFSET - bracket::OFFSET) as usize;
            for cell in poly.low..=poly.high {
                wide.cells[cell + shift] = poly.cells[cell];
            }
            wide.low = poly.low + shift;
            wide.high = poly.high + shift;
        }
        wide
    }

    fn clear(&mut self) {
        if self.low <= self.high {
            for cell in &mut self.cells[self.low..=self.high] {
                *cell = 0;
            }
        }
        self.low = WIDE_LENGTH;
        self.high = 0;
    }

    /// Add `source` times the short polynomial `weight` (a list of powers and coefficients).
    fn add_product(&mut self, source: &Wide, weight: &[(i32, i64)]) {
        if source.low > source.high {
            return;
        }
        for &(power, coefficient) in weight {
            let low = (source.low as i32 + power) as usize;
            let high = (source.high as i32 + power) as usize;
            self.low = self.low.min(low);
            self.high = self.high.max(high);
            let target = &mut self.cells[low..=high];
            let values = &source.cells[source.low..=source.high];
            for (cell, value) in target.iter_mut().zip(values) {
                *cell += coefficient * value;
            }
        }
    }
}

/// The two weights with which a row of n crossings equals the two openings of the original
/// crossing: first the weight of the opening that normally carries A, then of the other.
///
/// In direction 0, opening a crossing of the row the first way leaves the rest of the row
/// in place, and opening it the other way turns each remaining crossing into a small kink
/// worth -A^-3 (or -A^3 for a row of the opposite kind). Direction 1 is the same with the
/// two ways exchanged.
fn row_weights(n: i32, direction: usize) -> [Vec<(i32, i64)>; 2] {
    let keep: i32 = if (n > 0) == (direction == 0) { 1 } else { -1 };
    let count = n.abs();
    let weight_keep = vec![(keep * count, 1i64)];
    let mut weight_other = Vec::new();
    for kept in 0..count {
        let kinks = count - 1 - kept;
        let sign = if kinks % 2 == 0 { 1 } else { -1 };
        weight_other.push((keep * kept - keep - 3 * keep * kinks, sign));
    }
    if direction == 0 { [weight_keep, weight_other] } else { [weight_other, weight_keep] }
}

fn gcd(a: i64, b: i64) -> i64 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// What was found out about one twisted knot.
struct Verdict {
    /// The largest number dividing every coefficient of V - 1; 0 when V is exactly 1.
    one: i64,
    /// The largest number that divides every coefficient of V except one, if that is at
    /// least the smallest size asked for and the remaining coefficient is not the constant
    /// term; otherwise 0.
    single_term: i64,
}

/// Examine the Jones polynomial V belonging to the bracket `poly` of a diagram with the
/// given writhe. Returns None if the bracket is not that of a knot (a sign that something
/// is wrong). `minimum` is the smallest number worth reporting for the single-term test.
fn examine(poly: &Wide, writhe: i32, minimum: i64) -> Option<Verdict> {
    if poly.low > poly.high {
        return None;
    }
    let sign: i64 = if writhe % 2 == 0 { 1 } else { -1 };
    // The coefficients of V in order of the power of t, and the position of the constant
    // term among them. Only every fourth power of A can occur.
    let mut values = [0i64; 96];
    let mut count = 0;
    let mut constant = usize::MAX;
    let first = poly.low as i32 - WIDE_OFFSET + 3 * writhe;
    if first % 4 != 0 {
        return None;
    }
    let mut cell = poly.low;
    while cell <= poly.high {
        if count == values.len() {
            return None;
        }
        if cell as i32 - WIDE_OFFSET + 3 * writhe == 0 {
            constant = count;
        }
        values[count] = sign * poly.cells[cell];
        count += 1;
        // The three cells in between must be empty.
        for between in cell + 1..(cell + 4).min(poly.high + 1) {
            if poly.cells[between] != 0 {
                return None;
            }
        }
        cell += 4;
    }
    let values = &values[..count];

    // Largest number dividing every coefficient of V - 1. Most knots give 1 after two or
    // three coefficients, so the loop stops as soon as that happens.
    let mut one = 0i64;
    if constant == usize::MAX {
        one = 1;
    } else {
        for (index, &value) in values.iter().enumerate() {
            one = gcd(one, if index == constant { value - 1 } else { value });
            if one == 1 {
                break;
            }
        }
    }

    // Single term: leaving out one coefficient, a number of at least `minimum` divides all
    // the others. Walking in from the left, the running gcd first drops below `minimum`
    // at some position; the coefficient left out cannot lie to the right of it. The same
    // from the right. If the two positions differ, no single coefficient will do.
    let mut single_term = 0i64;
    let mut left = 0i64;
    let mut left_stop = count;
    for (index, &value) in values.iter().enumerate() {
        left = gcd(left, value);
        // A running gcd of 0 means only empty positions were seen so far.
        if left != 0 && left < minimum {
            left_stop = index;
            break;
        }
    }
    let mut right = 0i64;
    let mut right_stop = 0;
    for (index, &value) in values.iter().enumerate().rev() {
        right = gcd(right, value);
        if right != 0 && right < minimum {
            right_stop = index;
            break;
        }
    }
    if left_stop == right_stop && left_stop < count && left_stop != constant {
        let mut rest = 0i64;
        for (index, &value) in values.iter().enumerate() {
            if index != left_stop {
                rest = gcd(rest, value);
            }
        }
        if rest >= minimum {
            single_term = rest;
        }
    }
    Some(Verdict { one, single_term })
}

/// The Jones polynomial as text, in the same form as jones-scan writes it.
fn jones_text(poly: &Wide, writhe: i32) -> String {
    let sign: i64 = if writhe % 2 == 0 { 1 } else { -1 };
    let mut terms: Vec<(i32, i64)> = Vec::new();
    for cell in poly.low..=poly.high {
        if poly.cells[cell] != 0 {
            terms.push(((cell as i32 - WIDE_OFFSET + 3 * writhe) / 4, sign * poly.cells[cell]));
        }
    }
    let low = terms.iter().map(|t| t.0).min().unwrap();
    let high = terms.iter().map(|t| t.0).max().unwrap();
    let mut coefficients = vec![0i64; (high - low + 1) as usize];
    for (power, value) in terms {
        coefficients[(power - low) as usize] = value;
    }
    let list: Vec<String> = coefficients.iter().map(|c| c.to_string()).collect();
    format!("{}|{}", low, list.join(" "))
}

struct Settings {
    places: usize,
    maximum_row: i32,
    minimum_g: i64,
}

/// What one seed knot produced: the output lines, and how often each g from 0 to 12 came
/// up (larger values are counted under 12).
struct Outcome {
    lines: String,
    counts: [u64; 13],
}

struct Search<'a> {
    settings: &'a Settings,
    name: &'a str,
    signature: &'a str,
    diagram: &'a bracket::Diagram,
    chosen: Vec<usize>,
    /// For every choice (n, direction), the two row weights.
    options: &'a [(i32, usize, [Vec<(i32, i64)>; 2])],
    /// Scratch polynomials, one list per level, so that nothing is allocated in the loops.
    levels: Vec<Vec<Wide>>,
    picked: Vec<usize>,
    outcome: Outcome,
}

impl<'a> Search<'a> {
    /// Fix the row at place `level` in every possible way. `levels[level]` holds one
    /// polynomial for every way of opening the places from `level` onwards; fixing a row
    /// halves that list.
    fn descend(&mut self, level: usize) {
        if level == self.settings.places {
            self.evaluate();
            return;
        }
        let remaining = 1usize << (self.settings.places - level - 1);
        for option in 0..self.options.len() {
            let weights = &self.options[option].2;
            let (upper, lower) = self.levels.split_at_mut(level + 1);
            let source = &upper[level];
            let target = &mut lower[0];
            for rest in 0..remaining {
                target[rest].clear();
                // The way of opening place `level` is the highest bit of the index.
                target[rest].add_product(&source[rest], &weights[0]);
                target[rest].add_product(&source[remaining + rest], &weights[1]);
            }
            self.picked[level] = option;
            self.descend(level + 1);
        }
    }

    fn evaluate(&mut self) {
        // Leave out the seed knot itself.
        if self.picked.iter().all(|&option| self.options[option].0 == 1) {
            return;
        }
        let mut writhe = self.diagram.writhe;
        let mut crossings = self.diagram.crossings.len() as i32;
        for (place, &option) in self.picked.iter().enumerate() {
            let n = self.options[option].0;
            writhe += (n - 1) * self.diagram.signs[self.chosen[place]];
            crossings += n.abs() - 1;
        }
        let poly = &self.levels[self.settings.places][0];
        let verdict = match examine(poly, writhe, self.settings.minimum_g) {
            Some(verdict) => verdict,
            None => {
                self.outcome.lines.push_str(&format!("{},{},ERROR not a knot polynomial\n", self.name, self.signature));
                return;
            }
        };
        self.outcome.counts[verdict.one.min(12) as usize] += 1;
        for (kind, g) in [("one", verdict.one), ("single term", verdict.single_term)] {
            if g < self.settings.minimum_g {
                continue;
            }
            let rows: Vec<String> = self
                .picked
                .iter()
                .enumerate()
                .map(|(place, &option)| format!("{}:{}:{}", self.chosen[place], self.options[option].1, self.options[option].0))
                .collect();
            self.outcome.lines.push_str(&format!(
                "{},{},{},{},{},{},{}\n",
                self.name, self.signature, rows.join(" "), crossings, kind, g, jones_text(poly, writhe)
            ));
        }
    }
}

fn handle_seed(line: &str, settings: &Settings, options: &[(i32, usize, [Vec<(i32, i64)>; 2])]) -> Outcome {
    let outcome = Outcome { lines: String::new(), counts: [0; 13] };
    let mut fields = line.split(',');
    let (name, signature) = match (fields.next(), fields.next()) {
        (Some(name), Some(signature)) => (name, signature),
        _ => return outcome,
    };
    let diagram = match bracket::decode(signature) {
        Some(diagram) => diagram,
        None => return outcome,
    };
    let n = diagram.crossings.len();
    let places = settings.places;
    let levels: Vec<Vec<Wide>> = (0..=places).map(|level| vec![Wide::zero(); 1 << (places - level)]).collect();
    let mut search = Search {
        settings, name, signature, diagram: &diagram, chosen: vec![0; places], options,
        levels, picked: vec![0; places], outcome,
    };
    // Go through every increasing choice of `places` crossings.
    let mut chosen: Vec<usize> = (0..places).collect();
    if n < places {
        return search.outcome;
    }
    loop {
        // One bracket for every way of opening the chosen crossings. Bit k of the index,
        // counted from the top, says how place k is opened (0 = the way that carries A).
        let mut ok = true;
        for ways in 0..(1usize << places) {
            let opened: Vec<(usize, bool)> = (0..places)
                .map(|place| (chosen[place], (ways >> (places - 1 - place)) & 1 == 0))
                .collect();
            match bracket::kauffman_bracket(&diagram, &opened) {
                Some(poly) => search.levels[0][ways] = Wide::from_bracket(&poly),
                None => ok = false,
            }
        }
        if ok {
            search.chosen.copy_from_slice(&chosen);
            search.descend(0);
        }
        // Step to the next choice of crossings.
        let mut position = places;
        loop {
            if position == 0 {
                return search.outcome;
            }
            position -= 1;
            if chosen[position] < n - places + position {
                chosen[position] += 1;
                for later in position + 1..places {
                    chosen[later] = chosen[later - 1] + 1;
                }
                break;
            }
        }
    }
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if arguments.len() != 4 {
        eprintln!("usage: twist-search WORKERS PLACES MAXIMUM_ROW MINIMUM_G < seeds.csv > records.csv");
        std::process::exit(2);
    }
    let workers: usize = arguments[0].parse().unwrap();
    let settings = Arc::new(Settings {
        places: arguments[1].parse().unwrap(),
        maximum_row: arguments[2].parse().unwrap(),
        minimum_g: arguments[3].parse().unwrap(),
    });
    assert!(settings.places >= 1 && settings.places <= 4, "PLACES must be 1, 2, 3 or 4");
    assert!(settings.minimum_g >= 2, "MINIMUM_G must be at least 2");
    let mut options = Vec::new();
    let mut n = -settings.maximum_row;
    while n <= settings.maximum_row {
        if n % 2 != 0 {
            for direction in 0..2 {
                options.push((n, direction, row_weights(n, direction)));
            }
        }
        n += 1;
    }
    let options = Arc::new(options);

    let (seed_sender, seed_receiver) = mpsc::sync_channel::<String>(workers * 4);
    let seed_receiver = Arc::new(Mutex::new(seed_receiver));
    let (result_sender, result_receiver) = mpsc::channel::<Outcome>();
    let mut handles = Vec::new();
    for _ in 0..workers {
        let seed_receiver = Arc::clone(&seed_receiver);
        let result_sender = result_sender.clone();
        let settings = Arc::clone(&settings);
        let options = Arc::clone(&options);
        handles.push(std::thread::spawn(move || loop {
            let line = match seed_receiver.lock().unwrap().recv() {
                Ok(line) => line,
                Err(_) => break,
            };
            if result_sender.send(handle_seed(&line, &settings, &options)).is_err() {
                break;
            }
        }));
    }
    drop(result_sender);

    let writer = std::thread::spawn(move || {
        let started = std::time::Instant::now();
        let stdout = io::stdout();
        let mut stdout = stdout.lock();
        let mut counts = [0u64; 13];
        let (mut seeds, mut next_report) = (0u64, 1u64);
        let report = |seeds: u64, counts: &[u64; 13], seconds: f64| {
            let knots: u64 = counts.iter().sum();
            let list: Vec<String> = (0..13).filter(|&g| g != 1 && counts[g] > 0).map(|g| format!("g={}{}: {}", g, if g == 12 { "+" } else { "" }, counts[g])).collect();
            eprintln!("{} seeds, {} twisted knots, {:.0} seconds; {}", seeds, knots, seconds, list.join(", "));
        };
        for outcome in result_receiver {
            seeds += 1;
            for g in 0..13 {
                counts[g] += outcome.counts[g];
            }
            stdout.write_all(outcome.lines.as_bytes()).unwrap();
            stdout.flush().unwrap();
            if seeds >= next_report {
                report(seeds, &counts, started.elapsed().as_secs_f64());
                next_report = (next_report * 2).min(next_report + 2000);
            }
        }
        report(seeds, &counts, started.elapsed().as_secs_f64());
        eprintln!("done (g=0 means the polynomial is exactly 1)");
    });

    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        if line.starts_with("name,") || line.is_empty() {
            continue;
        }
        seed_sender.send(line).unwrap();
    }
    drop(seed_sender);
    for handle in handles {
        handle.join().unwrap();
    }
    writer.join().unwrap();
}
