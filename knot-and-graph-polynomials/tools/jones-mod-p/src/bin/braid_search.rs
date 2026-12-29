//! Go through all braid words of a given length and print those whose closure has a property.
//!
//! Build: cargo build --release. Run: target/release/braid-search --help.
//! It generalises M3_coset_necklaces and braid3, the searches of paper D, to any number of strands,
//! any modulus and other properties; INVENTORY.md has the details.

use jones_mod_p::braid::TemperleyLieb;
use jones_mod_p::options::Options;
use jones_mod_p::ring::{Exact64, Mod32, Mod8, Ring};
use jones_mod_p::search::{Counts, Leaf, Search};
use jones_mod_p::table::Output;
use jones_mod_p::three_moves::{Class, ThreeMoves};
use jones_mod_p::Jones;
use std::collections::HashMap;
use std::io::Write;

const USAGE: &str = "\
Go through all braid words with a given number of letters, up to rotation, exchange of commuting
neighbours, reading backwards, turning the braid over, and mirror image, and print the closures whose
Jones polynomial V has a property.

  braid-search --strands N --length L --property PROPERTY [options]

Properties:
  one:M         V = 1 modulo M, but V is not 1
  unit:M        V = t^k or -t^k modulo M, but V is not t^k or -t^k
  span:S:M      V modulo M has highest power minus lowest power at most S
  all           every word, with V over the integers; at most 60 letters and strands together
Options:
  --links           visit all closures, not only knots
  --class CLASS     visit only words that act trivially on 3-colourings, on 2 to 5 strands:
                    `trivial` (exponent sum divisible by 3) or `chen` (not divisible by 3)
  --threads N       the number of worker threads (default 1)
  --parts P         cut the search into P parts (default 256)
  --only FIRST/STEP do only the parts FIRST, FIRST + STEP, ..., to share a search among computers
  --out FILE        write to FILE instead of standard output. If the run is stopped, start it again
                    with the same arguments, and it goes on where it was
Every output line is `COUNT,LOWEST POWER|COEFFICIENTS,WORD`. Within one part, words with the same
polynomial share a line with one of the words and the number of words. For span the polynomial is
the one modulo M, otherwise it is the one over the integers.
A class of words that differ only by the changes above may be visited more than once. It may be missed
when one of its words has a letter next to its inverse, because a word that is two letters shorter then
has the same closure. To cover all closed braids up to a length, search the shorter lengths as well.
";

#[derive(Clone, Copy)]
enum Property {
    One(u32),
    Unit(u32),
    Span(usize, u32),
    All,
}

fn parse_property(text: &str) -> Option<Property> {
    let fields: Vec<&str> = text.split(':').collect();
    let modulus = |m: &str| m.parse().ok().filter(|m| (2..=Mod32::LARGEST).contains(m));
    Some(match fields[..] {
        ["one", m] => Property::One(modulus(m)?),
        ["unit", m] => Property::Unit(modulus(m)?),
        ["span", s, m] => Property::Span(s.parse().ok()?, modulus(m)?),
        ["all"] => Property::All,
        _ => return None,
    })
}

type Found = HashMap<Jones, (u64, Vec<i32>)>;

/// Search one part and collect the polynomials with the property.
fn search_part<R: Ring>(search: &Search, ring: R, part: usize, property: Property) -> (Counts, Found) {
    let mut found = Found::new();
    let mut keep = |jones: Jones, word: Vec<i32>| {
        found.entry(jones).or_insert((0, word)).0 += 1;
    };
    let exact = |leaf: &Leaf<R>| search.algebra.jones(&leaf.word()).expect("the lengths were checked at the start");
    let counts = search.run(ring, part, |leaf| match property {
        Property::One(m) => {
            if leaf.terms() == 1 && leaf.jones().is_one_mod(m) {
                let jones = exact(leaf);
                if jones != Jones::one() {
                    keep(jones, leaf.word());
                }
            }
        }
        Property::Unit(m) => {
            if leaf.terms() == 1 && leaf.jones().unit_mod(m).is_some() {
                let jones = exact(leaf);
                if jones.coefficients.len() > 1 {
                    keep(jones, leaf.word());
                }
            }
        }
        Property::Span(largest, m) => {
            if leaf.span() <= largest {
                keep(leaf.jones().reduce(m), leaf.word());
            }
        }
        Property::All => keep(leaf.jones(), leaf.word()),
    });
    (counts.expect("the arguments were checked at the start"), found)
}

fn main() {
    let mut options = Options::from_command_line(USAGE);
    let (Some(strands), Some(length)) = (options.number("--strands"), options.number("--length")) else {
        options.fail("--strands and --length are needed")
    };
    let Some(property_text) = options.value("--property") else { options.fail("--property is missing") };
    let Some(property) = parse_property(&property_text) else {
        options.fail(&format!("the property `{property_text}` is not known"))
    };
    if !(2..=10).contains(&strands) || !(2..=64).contains(&length) || length + strands > 60 {
        options.fail("the search is for 2 to 10 strands, at least 2 letters, and at most 60 of both together");
    }
    let links = options.flag("--links");
    let class_text = options.value("--class");
    let class = class_text.as_deref().map(|text| {
        let class = match text {
            "trivial" => Class::Trivial,
            "chen" => Class::Chen,
            _ => options.fail("--class must be trivial or chen"),
        };
        ThreeMoves::new(strands, class).unwrap_or_else(|message| options.fail(&message))
    });
    let threads = options.number("--threads").unwrap_or(1).max(1);
    let parts = options.number("--parts").unwrap_or(256).max(1);
    let (first, step) = match options.value("--only") {
        None => (0, 1),
        Some(text) => match text.split_once('/').map(|(a, b)| (a.parse(), b.parse())) {
            Some((Ok(first), Ok(step))) if step > 0 => (first, step),
            _ => options.fail("--only needs two numbers such as 0/28"),
        },
    };
    let output = match options.value("--out") {
        None => Output::standard(),
        Some(path) => {
            let task = format!(
                "braid-search strands {strands} length {length} {property_text} class {} links {links} parts {parts}",
                class_text.as_deref().unwrap_or("none")
            );
            Output::file(&path, &task).unwrap_or_else(|message| options.fail(&message))
        }
    };
    options.finish();
    if !output.done().is_empty() {
        eprintln!("continuing: {} parts are finished already", output.done().len());
    }

    let algebra = TemperleyLieb::new(strands);
    let search = Search { algebra: &algebra, length, knots_only: !links, class: class.as_ref(), parts };
    let totals = std::sync::Mutex::new(Counts::default());
    let started = std::time::Instant::now();
    let work = |_: &mut (), part: usize, _: (), out: &mut Vec<u8>| {
        let (counts, found) = match property {
            Property::One(m) | Property::Unit(m) | Property::Span(_, m) if m <= Mod8::LARGEST => {
                search_part(&search, Mod8::new(m), part, property)
            }
            Property::One(m) | Property::Unit(m) | Property::Span(_, m) => {
                search_part(&search, Mod32::new(m), part, property)
            }
            Property::All => search_part(&search, Exact64, part, property),
        };
        let mut lines: Vec<_> = found.into_iter().collect();
        lines.sort_by(|a, b| a.1 .1.cmp(&b.1 .1));
        for (jones, (count, word)) in lines {
            let word: Vec<String> = word.iter().map(|w| w.to_string()).collect();
            writeln!(out, "{count},{},{}", jones.table_form(), word.join(" ")).expect("writing to memory cannot fail");
        }
        let mut totals = totals.lock().unwrap();
        totals.words += counts.words;
        totals.visited += counts.visited;
        format!("words {} visited {}", counts.words, counts.visited)
    };
    let blocks = (first..parts).step_by(step).map(|part| (part, ()));
    output.run(threads, blocks, || (), work).expect("cannot write the output");
    let totals = totals.lock().unwrap();
    eprintln!(
        "finished: {} words in this run, {} polynomials computed, {:.1} seconds",
        totals.words,
        totals.visited,
        started.elapsed().as_secs_f64()
    );
}
