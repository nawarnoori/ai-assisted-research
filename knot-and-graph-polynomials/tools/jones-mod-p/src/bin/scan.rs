//! Go through a table of knots and print those whose Jones polynomial has a requested property.
//!
//! Build: cargo build --release. Run: target/release/scan --help.
//! It replaces jones-scan, which made the census of papers A and B; INVENTORY.md has the details.

use jones_mod_p::contract::Engine;
use jones_mod_p::diagram::Diagram;
use jones_mod_p::laurent::gcd;
use jones_mod_p::options::Options;
use jones_mod_p::table::Output;
use jones_mod_p::Jones;
use std::io::{BufRead, Write};

const USAGE: &str = "\
Read a table of knots or links from standard input and print those with a requested property.

  bzcat TABLE.csv.bz2 | scan --property PROPERTY [options]

Every input line is `NAME,CODE,...`. Properties:
  one:M         V = 1 modulo M
  one:any       V = 1 modulo some m of 2 or more
  unit:M        V = t^k or -t^k modulo M
  special       the records of the project's census: V = 1 modulo some m, or V has only one
                coefficient that is not divisible by some m
  all           every knot, with its polynomial
Options:
  --format sig|pd   the code is a knot signature (this is the default) or a planar diagram code
  --threads N       the number of worker threads (default 1)
  --out FILE        write to FILE instead of standard output. If the run is stopped, start it again
                    with the same input and arguments, and it goes on where it was
  --block N         the number of lines in one block of work (default 20000)
Output lines:
  one:M, unit:M and all: NAME,LOWEST POWER|COEFFICIENTS
  one:any and special:   NAME,CODE,KIND,M,POWER,LOWEST POWER|COEFFICIENTS
Lines that cannot be read as knots are counted and reported at the end. With --out, blocks are
separated by lines that begin with #.
";

#[derive(Clone, Copy)]
enum Property {
    One(u32),
    Unit(u32),
    OneAny,
    Special,
    All,
}

fn parse_property(text: &str) -> Option<Property> {
    let modulus = |m: &str| m.parse().ok().filter(|&m| m >= 2);
    Some(match text.split_once(':') {
        Some(("one", "any")) => Property::OneAny,
        Some(("one", m)) => Property::One(modulus(m)?),
        Some(("unit", m)) => Property::Unit(modulus(m)?),
        None if text == "special" => Property::Special,
        None if text == "all" => Property::All,
        _ => return None,
    })
}

/// The powers other than 0 whose coefficient is the only one not divisible by some m of 2 or more,
/// with the largest such m.
fn single_terms(jones: &Jones) -> Vec<(i32, i128)> {
    let c = &jones.coefficients;
    // after[i] is the largest number that divides all coefficients from place i on.
    let mut after = vec![0; c.len() + 1];
    for i in (0..c.len()).rev() {
        after[i] = gcd(after[i + 1], c[i]);
    }
    let mut before = 0;
    let mut found = Vec::new();
    for i in 0..c.len() {
        let power = jones.low2 / 2 + i as i32;
        let others = gcd(before, after[i + 1]);
        if power != 0 && c[i] != 0 && others >= 2 {
            found.push((power, others));
        }
        before = gcd(before, c[i]);
    }
    found
}

fn write_records(property: Property, name: &str, code: &str, jones: &Jones, out: &mut Vec<u8>) {
    let form = || jones.table_form();
    let result = match property {
        Property::One(m) if jones.is_one_mod(m) => writeln!(out, "{name},{}", form()),
        Property::Unit(m) if jones.unit_mod(m).is_some() => writeln!(out, "{name},{}", form()),
        Property::All => writeln!(out, "{name},{}", form()),
        Property::OneAny | Property::Special => {
            // The number 0 means V = 1, which is not a finding.
            let g = jones.gcd_of_v_minus_one();
            if g >= 2 {
                writeln!(out, "{name},{code},one,{g},0,{}", form()).unwrap();
            }
            if let Property::Special = property {
                for (power, m) in single_terms(jones) {
                    writeln!(out, "{name},{code},single term,{m},{power},{}", form()).unwrap();
                }
            }
            Ok(())
        }
        _ => Ok(()),
    };
    result.expect("writing to memory cannot fail");
}

fn main() {
    let mut options = Options::from_command_line(USAGE);
    let Some(property_text) = options.value("--property") else { options.fail("--property is missing") };
    let Some(property) = parse_property(&property_text) else {
        options.fail(&format!("the property `{property_text}` is not known"))
    };
    let format = options.value("--format").unwrap_or("sig".into());
    if format != "sig" && format != "pd" {
        options.fail("--format must be sig or pd");
    }
    let threads = options.number("--threads").unwrap_or(1).max(1);
    let block_lines = options.number("--block").unwrap_or(20_000).max(1);
    let output = match options.value("--out") {
        None => Output::standard(),
        Some(path) => Output::file(&path, &format!("scan {property_text} {format} blocks of {block_lines} lines"))
            .unwrap_or_else(|message| options.fail(&message)),
    };
    options.finish();
    if !output.done().is_empty() {
        eprintln!("continuing: {} blocks are finished already", output.done().len());
    }

    // The input is cut into blocks of whole lines, kept as one piece of text each.
    let mut input = std::io::stdin().lock();
    let blocks = std::iter::from_fn(move || {
        let mut text = Vec::with_capacity(64 * block_lines);
        for _ in 0..block_lines {
            if input.read_until(b'\n', &mut text).expect("cannot read the input") == 0 {
                break;
            }
        }
        (!text.is_empty()).then_some(text)
    })
    .enumerate();

    let totals = std::sync::Mutex::new((0u64, 0u64));
    let started = std::time::Instant::now();
    let work = |engine: &mut Engine, _: usize, text: Vec<u8>, out: &mut Vec<u8>| {
        let (mut knots, mut unreadable) = (0u64, 0u64);
        for line in text.split(|&b| b == b'\n') {
            if line.is_empty() || line.starts_with(b"name,") || line.starts_with(b"#") {
                continue;
            }
            knots += 1;
            let read = || -> Result<(&str, &str, Diagram), String> {
                let line = std::str::from_utf8(line).map_err(|e| e.to_string())?;
                let (name, rest) = line.split_once(',').ok_or("no comma")?;
                if format == "pd" {
                    return Ok((name, rest, Diagram::from_pd_text(rest)?));
                }
                let code = rest.split(',').next().unwrap_or("").trim_end();
                Ok((name, code, Diagram::from_signature(code)?))
            };
            match read().and_then(|(name, code, diagram)| Ok((name, code, engine.jones(&diagram)?))) {
                Ok((name, code, jones)) => write_records(property, name, code, &jones, out),
                Err(_) => unreadable += 1,
            }
        }
        let mut totals = totals.lock().unwrap();
        totals.0 += knots;
        totals.1 += unreadable;
        format!("knots {knots} unreadable {unreadable}")
    };
    output.run(threads, blocks, Engine::new, work).expect("cannot write the output");
    let (knots, unreadable) = *totals.lock().unwrap();
    eprintln!(
        "finished: {knots} lines read in this run, {unreadable} of them not readable as knots, {:.1} seconds",
        started.elapsed().as_secs_f64()
    );
}
