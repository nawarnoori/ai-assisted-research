// Paper A uses this for the computation of Jones polynomials from knot signatures and the searches built on it. How to run it: see README.md of the paper folder.
//! Look for a knot that one crossing change unknots and whose Jones polynomial is 1 modulo
//! a number of at least a given size. Such a knot can be glued into other knots
//! (proof-draft-gluing.md, sections 3 and 3d), so a small one for 5 would be valuable.
//!
//! Usage:   anchored-twist WORKERS PLACES MAXIMUM_ROW MINIMUM_G [open] < seeds.csv > records.csv
//!
//! Each input line is `name,knot_sig,...`. For every such diagram the program does this.
//!
//! 1. It finds every crossing whose exchange gives Jones polynomial 1. Such a crossing is
//!    called an anchor here. (Polynomial 1 stands in for "the unknot"; a knot that is
//!    found must be confirmed with Regina afterwards.)
//! 2. For each anchor it finds the safe places: another crossing, with one of the two
//!    directions in which a row of crossings can replace it, such that with the anchor
//!    exchanged the polynomial stays 1 both when that crossing is exchanged and when it is
//!    replaced by a row of three. A crossing of an unknot diagram whose exchange gives the
//!    unknot can be twisted any number of times without changing the unknot, so a row of
//!    any length at a safe place keeps the anchor an unknotting crossing.
//! 3. For every choice of up to PLACES safe places and every odd row length from
//!    -MAXIMUM_ROW to MAXIMUM_ROW at each, it checks that the anchor still gives polynomial
//!    1 (two rows together can spoil this) and, if so, computes the Jones polynomial V of
//!    the twisted knot and the largest number g dividing every coefficient of V - 1.
//!
//! It writes a line when g is at least MINIMUM_G:
//!     name,knot_sig,CROSSING:DIRECTION:N ...,total crossings,one,g,lowest power|coefficients,anchor=CROSSING
//! The first seven fields have the form that twist-search writes, so build_twisted.py can
//! rebuild the knot. Exchanging the anchor is the extra row `CROSSING:0:-1`.
//!
//! With the word `open` as fifth argument the anchor is of the other kind used for gluing
//! (proof-draft-gluing.md, section 2): a crossing that gives the unknot when it is opened
//! against the direction of travel, instead of when it is exchanged. In that mode g is not
//! taken from V. Write u for the bracket of the opening that gives the unknot and b for
//! the bracket of the other opening. The knot is a gluing piece for m exactly when m
//! divides every coefficient of b + (A^2 + A^-2) u (this is "q is 0 modulo m" in section 2
//! of the proof draft), and g is the largest such m. The line then has "open piece" in
//! place of "one", and its last field is `open=CROSSING:WAY`, where WAY 0 means that the
//! opening that carries A in the bracket is the one that gives the unknot.
//!
//! "Polynomial 1" is tested on the bracket: a knot diagram has Jones polynomial 1 exactly
//! when its bracket is a single power of A with coefficient 1 or -1.
//!
//! The polynomial type, the row weights and the test of a polynomial below are copied from
//! twist-search.rs, where they are explained and were checked against Regina.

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
    /// True when anchors are crossings whose opening gives the unknot; false when they
    /// are crossings whose exchange gives the unknot.
    open: bool,
}

/// The two weights of a row, for each of the two directions.
type Weights = [Vec<(i32, i64)>; 2];

/// What one seed diagram produced: the output lines and the numbers for the progress line.
struct Outcome {
    lines: String,
    /// Crossings whose exchange gives polynomial 1.
    anchors: u64,
    /// Safe places found, added up over all anchors.
    safe_places: u64,
    /// Combinations of rows after which the anchor no longer gives polynomial 1.
    spoiled: u64,
    /// How often each g from 0 to 12 came up among the twisted knots whose anchor still
    /// works (larger values are counted under 12; 0 means the polynomial is exactly 1).
    counts: [u64; 13],
}

/// The search over the rows at one choice of safe places for one anchor.
struct Family<'a> {
    settings: &'a Settings,
    name: &'a str,
    signature: &'a str,
    diagram: &'a bracket::Diagram,
    anchor: usize,
    /// The text that names the anchor at the end of an output line.
    anchor_text: &'a str,
    /// The crossing and the direction of each chosen place.
    places: Vec<(usize, usize)>,
    /// For every row length n, the weights in direction 0 and in direction 1.
    rows: &'a [(i32, [Weights; 2])],
    /// The weights of a crossing left as it is.
    keep: &'a Weights,
    /// The weights that turn the two openings of the anchor into the diagram that must
    /// be an unknot: those of an exchanged crossing, or 1 for one opening and nothing for
    /// the other.
    unknotting: &'a Weights,
    /// Only used with anchors of the opening kind: the weights that turn the two openings
    /// of the anchor into b + (A^2 + A^-2) u, the polynomial that g is read from.
    piece_test: &'a Weights,
    /// Scratch polynomials, one list per level, so that nothing is allocated in the loops.
    /// `levels[level]` holds one polynomial for every way of opening the places from
    /// `level` onwards and the anchor; the anchor is the lowest bit of the index.
    levels: Vec<Vec<Wide>>,
    scratch: Wide,
    test: Wide,
    picked: Vec<usize>,
    outcome: &'a mut Outcome,
}

impl<'a> Family<'a> {
    /// Fix the row at place `level` in every possible way; this halves the list.
    fn descend(&mut self, level: usize) {
        let count = self.places.len();
        if level == count {
            self.evaluate();
            return;
        }
        let remaining = 1usize << (count - level);
        let direction = self.places[level].1;
        for option in 0..self.rows.len() {
            let weights = &self.rows[option].1[direction];
            let (upper, lower) = self.levels.split_at_mut(level + 1);
            let source = &upper[level];
            let target = &mut lower[0];
            for rest in 0..remaining {
                target[rest].clear();
                target[rest].add_product(&source[rest], &weights[0]);
                target[rest].add_product(&source[remaining + rest], &weights[1]);
            }
            self.picked[level] = option;
            self.descend(level + 1);
        }
    }

    fn evaluate(&mut self) {
        // Leave out the seed diagram itself.
        if self.picked.iter().all(|&option| self.rows[option].0 == 1) {
            return;
        }
        let count = self.places.len();
        let mut writhe = self.diagram.writhe;
        let mut crossings = self.diagram.crossings.len() as i32;
        for (place, &option) in self.picked.iter().enumerate() {
            let n = self.rows[option].0;
            writhe += (n - 1) * self.diagram.signs[self.places[place].0];
            crossings += n.abs() - 1;
        }
        // First the diagram with the anchor exchanged or opened: it must still have
        // polynomial 1.
        self.scratch.clear();
        self.scratch.add_product(&self.levels[count][0], &self.unknotting[0]);
        self.scratch.add_product(&self.levels[count][1], &self.unknotting[1]);
        if !is_unit(&self.scratch) {
            self.outcome.spoiled += 1;
            return;
        }
        // Then the twisted knot itself.
        self.scratch.clear();
        self.scratch.add_product(&self.levels[count][0], &self.keep[0]);
        self.scratch.add_product(&self.levels[count][1], &self.keep[1]);
        let verdict = match examine(&self.scratch, writhe, self.settings.minimum_g) {
            Some(verdict) => verdict,
            None => {
                self.outcome.lines.push_str(&format!("{},{},ERROR not a knot polynomial\n", self.name, self.signature));
                return;
            }
        };
        let (kind, g) = if self.settings.open {
            // A second scratch polynomial is used, so that `scratch` still holds the
            // bracket of the knot for the output line.
            self.test.clear();
            self.test.add_product(&self.levels[count][0], &self.piece_test[0]);
            self.test.add_product(&self.levels[count][1], &self.piece_test[1]);
            let mut g = 0i64;
            if self.test.low <= self.test.high {
                for &cell in &self.test.cells[self.test.low..=self.test.high] {
                    g = gcd(g, cell);
                    if g == 1 {
                        break;
                    }
                }
            }
            ("open piece", g)
        } else {
            ("one", verdict.one)
        };
        self.outcome.counts[g.min(12) as usize] += 1;
        if g >= self.settings.minimum_g {
            let rows: Vec<String> = self
                .picked
                .iter()
                .enumerate()
                .map(|(place, &option)| format!("{}:{}:{}", self.places[place].0, self.places[place].1, self.rows[option].0))
                .collect();
            self.outcome.lines.push_str(&format!(
                "{},{},{},{},{},{},{},{}\n",
                self.name, self.signature, rows.join(" "), crossings, kind, g, jones_text(&self.scratch, writhe), self.anchor_text
            ));
        }
    }
}

/// The bracket of the diagram with the listed crossings opened as given, as a wide polynomial.
fn opened_bracket(diagram: &bracket::Diagram, opened: &[(usize, bool)]) -> Option<Wide> {
    bracket::kauffman_bracket(diagram, opened).map(|poly| Wide::from_bracket(&poly))
}

/// True if the polynomial is a single power of A with coefficient 1 or -1. For the bracket
/// of a knot diagram this is the same as Jones polynomial 1.
fn is_unit(poly: &Wide) -> bool {
    if poly.low > poly.high {
        return false;
    }
    let mut seen = false;
    for &cell in &poly.cells[poly.low..=poly.high] {
        if cell != 0 {
            if seen || cell.abs() != 1 {
                return false;
            }
            seen = true;
        }
    }
    seen
}

/// True if `first` with the weights `a` plus `second` with the weights `b` is the bracket
/// of a diagram with Jones polynomial exactly 1.
fn is_trivial(first: &Wide, a: &[(i32, i64)], second: &Wide, b: &[(i32, i64)], scratch: &mut Wide) -> bool {
    scratch.clear();
    scratch.add_product(first, a);
    scratch.add_product(second, b);
    is_unit(scratch)
}

fn handle_seed(line: &str, settings: &Settings, rows: &[(i32, [Weights; 2])], keep: &Weights, exchange: &Weights, three: &[Weights; 2]) -> Outcome {
    let mut outcome = Outcome { lines: String::new(), anchors: 0, safe_places: 0, spoiled: 0, counts: [0; 13] };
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
    let mut scratch = Wide::zero();
    let mut combined = [Wide::zero(), Wide::zero()];
    for anchor in 0..n {
        // Step 1: is this crossing an anchor?
        let (first, second) = match (opened_bracket(&diagram, &[(anchor, true)]), opened_bracket(&diagram, &[(anchor, false)])) {
            (Some(first), Some(second)) => (first, second),
            _ => continue,
        };
        // The weights that give the diagram which must be an unknot, and the anchor's name.
        let opening_first: Weights = [vec![(0, 1)], Vec::new()];
        let opening_second: Weights = [Vec::new(), vec![(0, 1)]];
        let test_first: Weights = [vec![(2, 1), (-2, 1)], vec![(0, 1)]];
        let test_second: Weights = [vec![(0, 1)], vec![(2, 1), (-2, 1)]];
        let (unknotting, piece_test, anchor_text): (&Weights, &Weights, String) = if !settings.open {
            if !is_trivial(&first, &exchange[0], &second, &exchange[1], &mut scratch) {
                continue;
            }
            (exchange, &test_first, format!("anchor={}", anchor))
        } else if is_unit(&first) {
            (&opening_first, &test_first, format!("open={}:0", anchor))
        } else if is_unit(&second) {
            (&opening_second, &test_second, format!("open={}:1", anchor))
        } else {
            continue;
        };
        outcome.anchors += 1;

        // Step 2: the safe places for this anchor.
        let mut safe: Vec<(usize, usize)> = Vec::new();
        for crossing in 0..n {
            if crossing == anchor {
                continue;
            }
            // For each way of opening `crossing`, the bracket with the anchor exchanged or
            // opened.
            let mut ok = true;
            for way in 0..2 {
                let a = opened_bracket(&diagram, &[(crossing, way == 0), (anchor, true)]);
                let b = opened_bracket(&diagram, &[(crossing, way == 0), (anchor, false)]);
                match (a, b) {
                    (Some(a), Some(b)) => {
                        combined[way].clear();
                        combined[way].add_product(&a, &unknotting[0]);
                        combined[way].add_product(&b, &unknotting[1]);
                    }
                    _ => ok = false,
                }
            }
            if !ok {
                continue;
            }
            if !is_trivial(&combined[0], &exchange[0], &combined[1], &exchange[1], &mut scratch) {
                continue;
            }
            for direction in 0..2 {
                if is_trivial(&combined[0], &three[direction][0], &combined[1], &three[direction][1], &mut scratch) {
                    safe.push((crossing, direction));
                }
            }
        }
        outcome.safe_places += safe.len() as u64;
        let count = settings.places.min(safe.len());
        if count == 0 {
            continue;
        }

        // Step 3: every choice of `count` safe places at different crossings.
        let levels: Vec<Vec<Wide>> = (0..=count).map(|level| vec![Wide::zero(); 1 << (count + 1 - level)]).collect();
        let mut family = Family {
            settings, name, signature, diagram: &diagram, anchor, anchor_text: &anchor_text, places: vec![(0, 0); count], rows, keep, unknotting, piece_test,
            levels, scratch: Wide::zero(), test: Wide::zero(), picked: vec![0; count], outcome: &mut outcome,
        };
        let mut chosen: Vec<usize> = (0..count).collect();
        loop {
            let distinct = (1..count).all(|place| safe[chosen[place]].0 != safe[chosen[place - 1]].0);
            if distinct {
                // One bracket for every way of opening the chosen crossings and the anchor.
                // Bit k of the index, counted from the top, says how place k is opened
                // (0 = the way that carries A); the lowest bit is the anchor.
                let mut ok = true;
                for ways in 0..(1usize << (count + 1)) {
                    let mut opened: Vec<(usize, bool)> = (0..count)
                        .map(|place| (safe[chosen[place]].0, (ways >> (count - place)) & 1 == 0))
                        .collect();
                    opened.push((anchor, ways & 1 == 0));
                    match opened_bracket(&diagram, &opened) {
                        Some(poly) => family.levels[0][ways] = poly,
                        None => ok = false,
                    }
                }
                if ok {
                    for place in 0..count {
                        family.places[place] = safe[chosen[place]];
                    }
                    family.descend(0);
                }
            }
            // Step to the next choice of safe places.
            let mut position = count;
            let mut finished = false;
            loop {
                if position == 0 {
                    finished = true;
                    break;
                }
                position -= 1;
                if chosen[position] < safe.len() - count + position {
                    chosen[position] += 1;
                    for later in position + 1..count {
                        chosen[later] = chosen[later - 1] + 1;
                    }
                    break;
                }
            }
            if finished {
                break;
            }
        }
    }
    outcome
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if arguments.len() != 4 && !(arguments.len() == 5 && arguments[4] == "open") {
        eprintln!("usage: anchored-twist WORKERS PLACES MAXIMUM_ROW MINIMUM_G [open] < seeds.csv > records.csv");
        std::process::exit(2);
    }
    let workers: usize = arguments[0].parse().unwrap();
    let settings = Arc::new(Settings {
        places: arguments[1].parse().unwrap(),
        maximum_row: arguments[2].parse().unwrap(),
        minimum_g: arguments[3].parse().unwrap(),
        open: arguments.len() == 5,
    });
    assert!(settings.places >= 1 && settings.places <= 6, "PLACES must be from 1 to 6");
    assert!(settings.minimum_g >= 2, "MINIMUM_G must be at least 2");
    let mut rows: Vec<(i32, [Weights; 2])> = Vec::new();
    let mut n = -settings.maximum_row;
    while n <= settings.maximum_row {
        if n % 2 != 0 {
            rows.push((n, [row_weights(n, 0), row_weights(n, 1)]));
        }
        n += 1;
    }
    let rows = Arc::new(rows);
    let keep = Arc::new(row_weights(1, 0));
    let exchange = Arc::new(row_weights(-1, 0));
    let three = Arc::new([row_weights(3, 0), row_weights(3, 1)]);

    let (seed_sender, seed_receiver) = mpsc::sync_channel::<String>(workers * 4);
    let seed_receiver = Arc::new(Mutex::new(seed_receiver));
    let (result_sender, result_receiver) = mpsc::channel::<Outcome>();
    let mut handles = Vec::new();
    for _ in 0..workers {
        let seed_receiver = Arc::clone(&seed_receiver);
        let result_sender = result_sender.clone();
        let settings = Arc::clone(&settings);
        let (rows, keep, exchange, three) = (Arc::clone(&rows), Arc::clone(&keep), Arc::clone(&exchange), Arc::clone(&three));
        handles.push(std::thread::spawn(move || loop {
            let line = match seed_receiver.lock().unwrap().recv() {
                Ok(line) => line,
                Err(_) => break,
            };
            if result_sender.send(handle_seed(&line, &settings, &rows, &keep, &exchange, &three)).is_err() {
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
        let (mut anchors, mut safe_places, mut spoiled) = (0u64, 0u64, 0u64);
        let report = |seeds: u64, anchors: u64, safe_places: u64, spoiled: u64, counts: &[u64; 13], seconds: f64| {
            let knots: u64 = counts.iter().sum();
            let list: Vec<String> = (0..13).filter(|&g| g != 1 && counts[g] > 0).map(|g| format!("g={}{}: {}", g, if g == 12 { "+" } else { "" }, counts[g])).collect();
            eprintln!(
                "{} seeds, {} anchors, {} safe places, {} twisted knots with a working anchor, {} combinations spoiled, {:.0} seconds; {}",
                seeds, anchors, safe_places, knots, spoiled, seconds, list.join(", ")
            );
        };
        for outcome in result_receiver {
            seeds += 1;
            anchors += outcome.anchors;
            safe_places += outcome.safe_places;
            spoiled += outcome.spoiled;
            for g in 0..13 {
                counts[g] += outcome.counts[g];
            }
            stdout.write_all(outcome.lines.as_bytes()).unwrap();
            stdout.flush().unwrap();
            if seeds >= next_report {
                report(seeds, anchors, safe_places, spoiled, &counts, started.elapsed().as_secs_f64());
                next_report = (next_report * 2).min(next_report + 20000);
            }
        }
        report(seeds, anchors, safe_places, spoiled, &counts, started.elapsed().as_secs_f64());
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
