//! Print the Jones polynomial of a braid closure or of a link diagram.
//!
//! Build: cargo build --release. Run: target/release/jones --help.
//! It replaces the one-off programs sig-jones, M6_jones and jones_check.py; INVENTORY.md says which
//! result used which of them.

use jones_mod_p::braid::TemperleyLieb;
use jones_mod_p::contract::Engine;
use jones_mod_p::diagram::Diagram;
use jones_mod_p::options::{parse_word, Options};
use jones_mod_p::Jones;
use std::collections::HashMap;
use std::io::{BufRead, Write};

const USAGE: &str = "\
Print the Jones polynomial of a link.

  jones --braid \"1 -2 1 -2\" [--strands N]    the closure of a braid word
  jones --pd \"X[1,4,2,5] X[3,6,4,1] ...\"     a planar diagram code
  jones --sig SIGNATURE                       a knot signature of the census tables
  jones --lines braid|pd|sig                  many links from standard input, one per line:
                                              `NAME N LETTERS...`, `NAME,CODE` or `NAME,SIGNATURE,...`
Options:
  --mod M       compute modulo M (from 2 to 2147483648) instead of over the integers
  --more        also print the number of components, the largest m with V = 1 modulo m, the numbers
                c_0, c_1, ... of the expansion in x = t + 1 (after the lowest power is divided out),
                and d, where |V(e^(i pi/3))|^2 = 3^d; d and m need integer coefficients
  --diagram     compute a braid closure from its diagram; on up to 5 strands the default is the quicker
                Temperley-Lieb algebra

The unknot has V = 1, and the braid word 1 1 1 gives the right-handed trefoil, t + t^3 - t^4.
With --lines every output line is `NAME,LOWEST POWER|COEFFICIENTS`.
";

struct Calculator {
    engine: Engine,
    algebras: HashMap<usize, TemperleyLieb>,
    modulus: Option<u32>,
    use_diagram: bool,
}

impl Calculator {
    fn diagram(&mut self, diagram: &Diagram) -> Result<(Jones, usize), String> {
        let jones = match self.modulus {
            Some(m) => self.engine.jones_mod(diagram, m)?,
            None => self.engine.jones(diagram)?,
        };
        Ok((jones, diagram.components))
    }

    fn braid(&mut self, strands: Option<usize>, word: &[i32]) -> Result<(Jones, usize), String> {
        let least = word.iter().map(|w| w.unsigned_abs() as usize + 1).max().unwrap_or(1);
        let strands = strands.unwrap_or(least);
        jones_mod_p::braid::check_word(strands, word)?;
        // On up to 5 strands the algebra is quicker, on 6 or more the diagram (see BENCHMARKS.md).
        if self.use_diagram || strands > 5 {
            return self.diagram(&Diagram::from_braid(strands, word)?);
        }
        let algebra = self.algebras.entry(strands).or_insert_with(|| TemperleyLieb::new(strands));
        let jones = match self.modulus {
            Some(m) => algebra.jones_mod(word, m)?,
            None => algebra.jones(word)?,
        };
        Ok((jones, jones_mod_p::braid::components(strands, word)))
    }

    fn line(&mut self, kind: &str, line: &str) -> Result<(String, Jones), String> {
        if kind == "braid" {
            let mut words = line.split_whitespace();
            let name = words.next().unwrap_or("").to_string();
            let strands = words.next().and_then(|w| w.parse().ok()).ok_or("the number of strands is missing")?;
            let word = parse_word(&words.collect::<Vec<_>>().join(" "))?;
            return Ok((name, self.braid(Some(strands), &word)?.0));
        }
        let (name, code) = line.split_once(',').ok_or("the line has no comma")?;
        let diagram = match kind {
            "pd" => Diagram::from_pd_text(code)?,
            _ => Diagram::from_signature(code.split(',').next().unwrap_or(""))?,
        };
        Ok((name.to_string(), self.diagram(&diagram)?.0))
    }
}

fn main() {
    let mut options = Options::from_command_line(USAGE);
    let modulus = options.number("--mod").map(|m| match u32::try_from(m) {
        Ok(m) if m >= 2 => m,
        _ => options.fail("the modulus must be from 2 to 2147483648"),
    });
    let more = options.flag("--more");
    let use_diagram = options.flag("--diagram");
    let strands = options.number("--strands");
    let (braid, pd, sig, lines) =
        (options.value("--braid"), options.value("--pd"), options.value("--sig"), options.value("--lines"));
    let mut calculator = Calculator { engine: Engine::new(), algebras: HashMap::new(), modulus, use_diagram };

    if let Some(kind) = lines {
        if !["braid", "pd", "sig"].contains(&kind.as_str()) {
            options.fail("--lines needs one of the words braid, pd and sig");
        }
        options.finish();
        let mut out = std::io::BufWriter::new(std::io::stdout().lock());
        let mut failed = false;
        for line in std::io::stdin().lock().lines() {
            let line = line.expect("cannot read the input");
            if line.trim().is_empty() || line.starts_with('#') || line.starts_with("name,") {
                continue;
            }
            match calculator.line(&kind, &line) {
                Ok((name, jones)) => writeln!(out, "{name},{}", jones.table_form()).expect("cannot write"),
                Err(message) => {
                    failed = true;
                    eprintln!("error in the line `{line}`: {message}");
                }
            }
        }
        out.flush().expect("cannot write");
        std::process::exit(failed as i32);
    }

    let result = match (&braid, &pd, &sig) {
        (Some(text), None, None) => parse_word(text).and_then(|word| calculator.braid(strands, &word)),
        (None, Some(text), None) => Diagram::from_pd_text(text).and_then(|d| calculator.diagram(&d)),
        (None, None, Some(text)) => Diagram::from_signature(text).and_then(|d| calculator.diagram(&d)),
        _ => options.fail("give exactly one of --braid, --pd, --sig and --lines"),
    };
    let (jones, components) = result.unwrap_or_else(|message| options.fail(&message));
    options.finish();
    println!("{jones}");
    if !more {
        return;
    }
    println!("components: {components}");
    let expansion = jones.expansion_at_minus_one(8.min(jones.coefficients.len()));
    match (expansion, modulus) {
        (Some(c), None) => println!("expansion at t = -1: {c:?}"),
        (Some(c), Some(m)) => {
            println!("expansion at t = -1: {:?}", c.iter().map(|x| x.rem_euclid(m as i128)).collect::<Vec<_>>())
        }
        (None, _) => println!("expansion at t = -1: the numbers are too large"),
    }
    if modulus.is_none() {
        match jones.gcd_of_v_minus_one() {
            0 => println!("V = 1"),
            1 => println!("V is not 1 modulo any m of 2 or more"),
            g => println!("V = 1 modulo {g} and its divisors, and modulo nothing else"),
        }
        match jones.lickorish_millett_d() {
            Some(d) => println!("d: {d}"),
            None => println!("d: not known, the numbers are too large"),
        }
    }
}
