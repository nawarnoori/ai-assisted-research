// Paper A uses this for the search that found the braid of Theorem A (the search is not part of the proof). How to run it: see README.md of the paper folder.
//! Search for four-strand braids whose Burau matrix is trivial modulo a prime.
//!
//! This is our own implementation of the search method of Gibson, Williamson and Yacobi
//! ("4-strand Burau is unfaithful modulo 5", arXiv 2310.02403). It uses no outside packages.
//!
//! The idea. Every positive braid can be written in exactly one way as a sequence of
//! "pieces", where each piece is one of the 24 ways of rearranging four strands, drawn as a
//! braid in which any two strands cross at most once. This is Garside's normal form, and the
//! number of pieces is the Garside length. The search grows braids one piece at a time and
//! keeps the Burau matrix of each braid as it grows.
//!
//! A Burau matrix is a 3 by 3 table of polynomials in v. Its "spread" is the highest power of
//! v that appears minus the lowest, plus one. A braid whose matrix has spread 1 is a single
//! power of v times a table of numbers, and that is what a kernel braid looks like after it
//! is multiplied by a power of the half twist. Braids with small spread are the promising
//! ones, so at each length the search keeps the braids with the smallest spread.
//!
//! There are far too many braids to keep them all. Braids are grouped by spread, each group
//! has a fixed capacity, and once a group is full it keeps a uniformly random sample of the
//! braids offered to it.
//!
//! In practice only the last group chosen is ever full, so runs with different seeds keep
//! almost the same braids. The --jitter option ranks each braid by its spread plus a small
//! random number, which makes runs with different seeds really differ.

//!
//! The --direct option adds a second test. Replacing sigma_3 by sigma_1 turns a four-strand
//! braid into a three-strand braid, which has a 2 by 2 Burau matrix. A braid that is trivial
//! in both matrices closes up, after s1 s2 s3 is added, into a knot whose HOMFLY-PT
//! polynomial is 1 modulo the prime, with no commutator needed. The search then steers by
//! the spread of the 3 by 3 matrix plus the extra width of the 2 by 2 one.

mod poly;
mod search;

use std::process::ExitCode;

fn usage() -> ! {
    eprintln!(
        "usage: burau-search --prime P [options]

  --prime P            the prime to work modulo (required)
  --seed N             random seed (default 1)
  --bucket-size N      capacity of each group of braids (default 3000)
  --use-best N         how many braids to extend at each length (default 50000)
  --bootstrap-length N lengths up to this are searched without the --use-best cut (default 5)
  --max-length N       stop after this Garside length (default 100)
  --max-seconds N      stop after this many seconds (default 600)
  --extra-levels N     after the first find, continue this many more lengths (default 0)
  --jitter N           rank each braid by its spread plus a random number from 0 to N, so
                       that runs with different seeds follow different paths (default 0)
  --direct             look for braids that also pass the 2 by 2 test described above
  --use-larger         with --direct, steer by the larger of the two spreads and not their sum
  --output FILE        append each braid found to this file, one JSON object per line"
    );
    std::process::exit(2);
}

fn main() -> ExitCode {
    let mut config = search::Config::default();
    let mut args = std::env::args().skip(1);
    let mut have_prime = false;

    while let Some(flag) = args.next() {
        let mut number = |name: &str| -> u64 {
            let value = args.next().unwrap_or_else(|| {
                eprintln!("missing value for {name}");
                usage()
            });
            value.parse().unwrap_or_else(|_| {
                eprintln!("{name} needs a whole number, got {value}");
                usage()
            })
        };
        match flag.as_str() {
            "--prime" => {
                config.prime = number("--prime") as u16;
                have_prime = true;
            }
            "--seed" => config.seed = number("--seed"),
            "--bucket-size" => config.bucket_size = number("--bucket-size") as usize,
            "--use-best" => config.use_best = number("--use-best") as usize,
            "--bootstrap-length" => config.bootstrap_length = number("--bootstrap-length") as usize,
            "--max-length" => config.max_length = number("--max-length") as usize,
            "--max-seconds" => config.max_seconds = number("--max-seconds"),
            "--extra-levels" => config.extra_levels = number("--extra-levels") as usize,
            "--jitter" => config.jitter = number("--jitter") as usize,
            "--direct" => config.direct = true,
            "--use-larger" => config.use_larger = true,
            "--output" => config.output = Some(args.next().unwrap_or_else(|| usage())),
            _ => {
                eprintln!("unknown option {flag}");
                usage()
            }
        }
    }
    if !have_prime || config.prime < 2 || config.prime > poly::LARGEST_SAFE_PRIME {
        eprintln!("--prime is required and must be between 2 and {}", poly::LARGEST_SAFE_PRIME);
        usage();
    }

    match search::run(&config) {
        search::Outcome::Found => ExitCode::from(0),
        search::Outcome::NothingFound => ExitCode::from(1),
        search::Outcome::TimeLimit => ExitCode::from(3),
    }
}
