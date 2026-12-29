// Paper A uses this for the computation of Jones polynomials from knot signatures and the searches built on it. How to run it: see README.md of the paper folder.
//! Read a knot table from standard input and record the knots whose Jones polynomial is
//! trivial modulo some whole number.
//!
//! Usage:   bzcat TABLE.csv.bz2 | jones-scan WORKERS [--dump] > RECORDS.csv
//!
//! Each input line is `name,knot_sig,...` as in Burton's census files. The knot signature
//! is Regina's compact code for a knot diagram. For every knot the program rebuilds the
//! diagram, computes the Jones polynomial V with whole-number coefficients, and writes a
//! line when V is special:
//!   kind "one":          a number g of 2 or more divides every coefficient of V - 1,
//!                        so V is 1 modulo every divisor of g;
//!   kind "single term":  a number g of 2 or more divides every coefficient except the one
//!                        at a power of t other than t^0, so V is a single power of t modulo g.
//! With --dump it writes the polynomial of every knot instead, which is how the program is
//! checked against Regina. With --patterns FILE it also writes a line of kind "pattern"
//! for every knot whose V - 1 is a whole number k times a power of t times one of the
//! polynomials listed in FILE (one per line, coefficients from the lowest power up,
//! separated by spaces, highest coefficient positive). Here k may be 1 or negative, so
//! this finds knots that the other kinds do not record. Progress and the final knot count go to standard error.
//!
//! This does the same job as scan_all_moduli.py, which calls the Regina library. It is
//! faster because it only handles small knot diagrams: fixed-size arrays, machine integers,
//! and one sweep over the crossings.

mod bracket;

use std::collections::HashSet;
use std::io::{self, BufRead, Write};
use std::sync::mpsc;
use std::sync::{Arc, Mutex};

/// How many table lines are handed to a worker at a time.
const BATCH: usize = 4096;

fn gcd(a: i64, b: i64) -> i64 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Work out the output lines for one table line. Returns false if the line is malformed.
fn handle_line(line: &str, dump: bool, patterns: &HashSet<Vec<i64>>, out: &mut String) -> bool {
    let mut fields = line.split(',');
    let (name, sig) = match (fields.next(), fields.next()) {
        (Some(name), Some(sig)) => (name, sig),
        _ => return false,
    };
    let jones = match bracket::jones_from_signature(sig) {
        Some(jones) => jones,
        None => return false,
    };
    let text = |jones: &bracket::Jones| {
        let list: Vec<String> = jones.coefficients.iter().map(|c| c.to_string()).collect();
        format!("{}|{}", jones.lowest_power, list.join(" "))
    };
    if dump {
        out.push_str(&format!("{},{}\n", name, text(&jones)));
        return true;
    }
    let count = jones.coefficients.len();
    let power = |index: usize| jones.lowest_power + index as i32;

    // Is V - 1 a whole number times a power of t times one of the given polynomials?
    if !patterns.is_empty() {
        let mut rest: Vec<i64> = jones.coefficients.clone();
        let constant = -jones.lowest_power;
        if constant >= 0 && (constant as usize) < count {
            rest[constant as usize] -= 1;
            let first = rest.iter().position(|&c| c != 0);
            let last = rest.iter().rposition(|&c| c != 0);
            if let (Some(first), Some(last)) = (first, last) {
                let mut k = rest[first..=last].iter().fold(0, |g, &c| gcd(g, c));
                if rest[last] < 0 {
                    k = -k;
                }
                let primitive: Vec<i64> = rest[first..=last].iter().map(|&c| c / k).collect();
                if patterns.contains(&primitive) {
                    out.push_str(&format!("{},{},pattern,{},{},{}\n", name, sig, k, power(first), text(&jones)));
                }
            }
        }
    }

    // Largest number dividing every coefficient of V - 1.
    let mut divisor = 0;
    let mut has_constant = false;
    for (index, &coefficient) in jones.coefficients.iter().enumerate() {
        if power(index) == 0 {
            has_constant = true;
            divisor = gcd(divisor, coefficient - 1);
        } else {
            divisor = gcd(divisor, coefficient);
        }
    }
    if has_constant && divisor >= 2 {
        out.push_str(&format!("{},{},one,{},0,{}\n", name, sig, divisor, text(&jones)));
    }

    // Largest number dividing every coefficient except the one at each position.
    // before[i] is the gcd of the coefficients left of position i, after[i] of those from
    // position i onwards, so each position costs one more gcd.
    let mut before = vec![0i64; count + 1];
    for index in 0..count {
        before[index + 1] = gcd(before[index], jones.coefficients[index]);
    }
    let mut after = vec![0i64; count + 1];
    for index in (0..count).rev() {
        after[index] = gcd(after[index + 1], jones.coefficients[index]);
    }
    for index in 0..count {
        if power(index) == 0 || jones.coefficients[index] == 0 {
            continue;
        }
        let rest = gcd(before[index], after[index + 1]);
        if rest >= 2 {
            out.push_str(&format!("{},{},single term,{},{},{}\n", name, sig, rest, power(index), text(&jones)));
        }
    }
    true
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let dump = arguments.iter().any(|a| a == "--dump");
    let mut patterns: HashSet<Vec<i64>> = HashSet::new();
    let pattern_file = arguments.iter().position(|a| a == "--patterns").map(|i| arguments[i + 1].clone());
    if let Some(path) = &pattern_file {
        for line in std::fs::read_to_string(path).expect("cannot read the patterns file").lines() {
            let values: Vec<i64> = line.split_whitespace().map(|v| v.parse().unwrap()).collect();
            if !values.is_empty() {
                patterns.insert(values);
            }
        }
        eprintln!("{} patterns read", patterns.len());
    }
    let patterns = Arc::new(patterns);
    let workers: usize = arguments
        .iter()
        .find(|a| !a.starts_with("--") && Some(*a) != pattern_file.as_ref())
        .and_then(|a| a.parse().ok())
        .unwrap_or_else(|| {
            eprintln!("usage: jones-scan WORKERS [--dump] [--patterns FILE] < table.csv > records.csv");
            std::process::exit(2);
        });

    // The reader sends batches of lines to the workers; a bounded queue stops it from
    // reading the whole table into memory when the workers are slower than the reader.
    let (batch_sender, batch_receiver) = mpsc::sync_channel::<Vec<String>>(workers * 4);
    let batch_receiver = Arc::new(Mutex::new(batch_receiver));
    let (result_sender, result_receiver) = mpsc::channel::<(usize, usize, String)>();

    let mut handles = Vec::new();
    for _ in 0..workers {
        let batch_receiver = Arc::clone(&batch_receiver);
        let result_sender = result_sender.clone();
        let patterns = Arc::clone(&patterns);
        handles.push(std::thread::spawn(move || loop {
            let batch = match batch_receiver.lock().unwrap().recv() {
                Ok(batch) => batch,
                Err(_) => break,
            };
            let mut out = String::new();
            let mut bad = 0;
            for line in &batch {
                if !handle_line(line, dump, &patterns, &mut out) {
                    bad += 1;
                }
            }
            if result_sender.send((batch.len(), bad, out)).is_err() {
                break;
            }
        }));
    }
    drop(result_sender);

    // The writer prints what the workers found and keeps the counts.
    let writer = std::thread::spawn(move || {
        let started = std::time::Instant::now();
        let stdout = io::stdout();
        let mut stdout = stdout.lock();
        let (mut total, mut bad, mut lines, mut next_report) = (0usize, 0usize, 0usize, 10_000_000usize);
        for (count, bad_count, out) in result_receiver {
            total += count;
            bad += bad_count;
            lines += out.matches('\n').count();
            stdout.write_all(out.as_bytes()).unwrap();
            if total >= next_report {
                eprintln!("progress: {} knots after {:.0} seconds, {} lines written",
                          total, started.elapsed().as_secs_f64(), lines);
                next_report += 10_000_000;
            }
        }
        stdout.flush().unwrap();
        eprintln!("done: {} knots read, {} lines could not be read as knots, {} lines written, {:.0} seconds",
                  total, bad, lines, started.elapsed().as_secs_f64());
    });

    let stdin = io::stdin();
    let mut batch = Vec::with_capacity(BATCH);
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        // Every census file starts with a header line naming the columns.
        if line.starts_with("name,") || line.is_empty() {
            continue;
        }
        batch.push(line);
        if batch.len() == BATCH {
            batch_sender.send(std::mem::replace(&mut batch, Vec::with_capacity(BATCH))).unwrap();
        }
    }
    if !batch.is_empty() {
        batch_sender.send(batch).unwrap();
    }
    drop(batch_sender);
    for handle in handles {
        handle.join().unwrap();
    }
    writer.join().unwrap();
}
