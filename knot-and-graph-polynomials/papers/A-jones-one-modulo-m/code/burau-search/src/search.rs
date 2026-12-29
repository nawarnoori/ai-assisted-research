// Paper A uses this for the search that found the braid of Theorem A (the search is not part of the proof). How to run it: see README.md of the paper folder.
//! The search loop: grow braids one piece at a time and keep the ones with the smallest spread.

use crate::poly::{multiply_fast, multiply_fast_small, Matrix, Pieces, Scratch, ENTRIES};
use std::collections::BTreeMap;
use std::io::Write;
use std::time::Instant;

pub struct Config {
    pub prime: u16,
    pub seed: u64,
    pub bucket_size: usize,
    pub use_best: usize,
    pub bootstrap_length: usize,
    pub max_length: usize,
    pub max_seconds: u64,
    pub extra_levels: usize,
    /// Each new braid is ranked by its spread plus a random whole number from 0 to this
    /// value. With 0 the ranking is by spread alone, as in the authors' method.
    pub jitter: usize,
    /// Look for "direct" braids: ones that pass the 2 by 2 test as well as the Burau test.
    pub direct: bool,
    /// In a direct search, judge a braid by the larger of its two spreads, not their sum.
    pub use_larger: bool,
    pub output: Option<String>,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            prime: 0,
            seed: 1,
            bucket_size: 3000,
            use_best: 50_000,
            bootstrap_length: 5,
            max_length: 100,
            max_seconds: 600,
            extra_levels: 0,
            jitter: 0,
            direct: false,
            use_larger: false,
            output: None,
        }
    }
}

pub enum Outcome {
    Found,
    NothingFound,
    TimeLimit,
}

/// A small random number generator (xoshiro256**, seeded with splitmix64).
/// It is written out here so that the program needs no outside package.
struct Random {
    state: [u64; 4],
}

impl Random {
    fn new(seed: u64) -> Random {
        let mut x = seed;
        let mut next = || {
            x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = x;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        Random { state: [next(), next(), next(), next()] }
    }

    fn next(&mut self) -> u64 {
        let s = &mut self.state;
        let result = s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = s[3].rotate_left(45);
        result
    }

    /// A uniformly random whole number from 0 up to but not including `bound`.
    fn below(&mut self, bound: u64) -> u64 {
        // Throw away the few values that would make some results more likely than others.
        let limit = u64::MAX - u64::MAX % bound;
        loop {
            let value = self.next();
            if value < limit {
                return value % bound;
            }
        }
    }
}

/// One braid being tracked: its pieces in order, and its Burau matrix.
struct Item {
    pieces: Vec<u8>,
    matrix: Matrix,
    /// The 2 by 2 matrix of the braid after sigma_3 is replaced by sigma_1. It is only
    /// tracked in a direct search.
    small: Option<Matrix>,
}

/// A group of braids that all have the same Garside length and the same rank. The rank is
/// the spread, plus a random amount if the jitter option is used.
struct Bucket {
    items: Vec<Item>,
    /// How many braids have been offered to this group, including the ones not kept.
    offered: u64,
}

/// What the Burau matrix of a braid with spread 1 turned out to be.
enum Kind {
    /// The braid is a power of the half twist times a braid with identity Burau matrix.
    Kernel { half_twists: usize },
    /// As above, except the matrix is a number other than 1 times the expected one.
    ScalarMultiple { half_twists: usize, scalar: u8 },
    /// A single power of v times a table of numbers, but not of the expected form.
    Other,
}

pub fn run(config: &Config) -> Outcome {
    let started = Instant::now();
    let pieces = Pieces::new(config.prime);
    let mut random = Random::new(config.seed);
    let mut scratch = Scratch::new();
    let mut small_scratch = Scratch::new();
    let crossings: Vec<usize> = pieces.words.iter().map(|w| w.len()).collect();

    println!(
        "prime {}, seed {}, bucket size {}, use best {}, bootstrap length {}, max length {}, max seconds {}, jitter {}, direct {}",
        config.prime, config.seed, config.bucket_size, config.use_best, config.bootstrap_length,
        config.max_length, config.max_seconds, config.jitter,
        if !config.direct { "no" } else if config.use_larger { "yes, by the larger spread" } else { "yes, by the sum of spreads" }
    );

    // The braids of the current length, grouped by spread. A BTreeMap keeps the groups in
    // increasing order of spread, which is the order of "most promising first".
    let mut current: BTreeMap<usize, Bucket> = BTreeMap::new();
    current.insert(1, Bucket { items: vec![Item { pieces: Vec::new(), matrix: Matrix::identity(), small: config.direct.then(Matrix::identity_small) }], offered: 1 });

    let mut found_any = false;
    let mut levels_after_find = 0;
    let mut work_since_clock_check = 0u32;

    for length in 0..config.max_length {
        // Choose which braids to extend: whole groups, smallest spread first, until taking
        // another group would exceed `use_best`. Below the bootstrap length every group is
        // taken, so short braids are searched completely.
        let mut selected: Vec<usize> = Vec::new();
        let mut selected_count = 0;
        for (&spread, bucket) in &current {
            let fits = selected_count + bucket.items.len() <= config.use_best;
            if length < config.bootstrap_length || fits || selected.is_empty() {
                selected.push(spread);
                selected_count += bucket.items.len();
            } else {
                break;
            }
        }

        let mut next: BTreeMap<usize, Bucket> = BTreeMap::new();
        // Groups with a spread above `cutoff` can no longer be among the ones chosen at the
        // next length, so braids that would land there are dropped at once. This saves most
        // of the memory. Below the bootstrap length every group is chosen, so nothing is cut.
        let prune = length + 1 >= config.bootstrap_length;
        let mut cutoff = usize::MAX;
        let mut offers_since_cutoff_check = 0u32;
        for spread in &selected {
            for item in &current[spread].items {
                let allowed = match item.pieces.last() {
                    Some(&last) => &pieces.followers[last as usize],
                    None => &pieces.starters,
                };
                for &piece in allowed {
                    let right = &pieces.sparse[piece as usize];
                    let (width, lo, hi) = multiply_fast(&item.matrix, right, config.prime, &mut scratch);
                    let new_spread = hi - lo + 1;
                    // In a direct search the braid is judged on both matrices. Its measure
                    // is the spread of the 3 by 3 matrix plus the extra width of the 2 by 2
                    // one, so the measure is 1 exactly when both are a single power of v.
                    let small_range = item.small.as_ref().map(|small| {
                        multiply_fast_small(small, &pieces.small_sparse[piece as usize], config.prime, &mut small_scratch)
                    });
                    let measure = match small_range {
                        Some((_, small_lo, small_hi)) if config.use_larger => new_spread.max(small_hi - small_lo + 1),
                        Some((_, small_lo, small_hi)) => new_spread + small_hi - small_lo,
                        None => new_spread,
                    };
                    // The rank decides which group the braid joins, and groups are chosen
                    // smallest rank first. Without jitter the rank is the spread, and runs
                    // with different seeds then keep almost the same braids, because the
                    // seed only matters inside a full group. Adding a random amount lets a
                    // braid with a slightly larger spread be preferred over a better one,
                    // so that different seeds follow different paths. A braid with spread 1
                    // is never given jitter, so group 1 holds exactly the braids to report.
                    let rank = if config.jitter > 0 && measure > 1 {
                        measure + random.below(config.jitter as u64 + 1) as usize
                    } else {
                        measure
                    };
                    if rank > cutoff {
                        continue;
                    }
                    offers_since_cutoff_check += 1;
                    if prune && offers_since_cutoff_check >= 8192 {
                        offers_since_cutoff_check = 0;
                        // Find the first group at which the running total of kept braids
                        // passes `use_best`. The groups are only ever chosen smallest spread
                        // first and the totals only grow, so every group after that one is
                        // certain to be left out and can be deleted now.
                        let mut total = 0;
                        for (&spread, bucket) in &next {
                            total += bucket.items.len();
                            if total > config.use_best {
                                cutoff = spread;
                                break;
                            }
                        }
                        if cutoff != usize::MAX {
                            next.split_off(&(cutoff + 1));
                            if rank > cutoff {
                                continue;
                            }
                        }
                    }
                    let bucket = next.entry(rank).or_insert_with(|| Bucket { items: Vec::new(), offered: 0 });
                    bucket.offered += 1;

                    // Reservoir sampling: while the group has room, keep everything. Once it
                    // is full, the n-th braid offered replaces a random kept braid with
                    // probability capacity / n. Every braid offered then has the same chance
                    // of being in the group at the end.
                    let slot = if bucket.items.len() < config.bucket_size {
                        Some(bucket.items.len())
                    } else {
                        let pick = random.below(bucket.offered) as usize;
                        (pick < config.bucket_size).then_some(pick)
                    };
                    if let Some(slot) = slot {
                        let mut coeffs = Vec::with_capacity(ENTRIES * new_spread);
                        for entry in 0..ENTRIES {
                            coeffs.extend_from_slice(&scratch.reduced[entry * width + lo..entry * width + hi + 1]);
                        }
                        let mut new_pieces = Vec::with_capacity(item.pieces.len() + 1);
                        new_pieces.extend_from_slice(&item.pieces);
                        new_pieces.push(piece);
                        let new_small = small_range.map(|(small_width, small_lo, small_hi)| {
                            let small_len = small_hi - small_lo + 1;
                            let mut small_coeffs = Vec::with_capacity(4 * small_len);
                            for entry in 0..4 {
                                small_coeffs.extend_from_slice(
                                    &small_scratch.reduced[entry * small_width + small_lo..entry * small_width + small_hi + 1],
                                );
                            }
                            let before = item.small.as_ref().unwrap();
                            Matrix {
                                shift: before.shift + pieces.small_sparse[piece as usize].shift + small_lo as u32,
                                len: small_len,
                                coeffs: small_coeffs,
                            }
                        });
                        let new_item = Item {
                            small: new_small,
                            pieces: new_pieces,
                            matrix: Matrix { shift: item.matrix.shift + right.shift + lo as u32, len: new_spread, coeffs },
                        };
                        if slot == bucket.items.len() {
                            bucket.items.push(new_item);
                        } else {
                            bucket.items[slot] = new_item;
                        }
                    }
                }

                // Looking at the clock is slow compared with one multiplication, so do it rarely.
                work_since_clock_check += 1;
                if work_since_clock_check >= 256 {
                    work_since_clock_check = 0;
                    if started.elapsed().as_secs() >= config.max_seconds {
                        println!("Stopped: reached the limit of {} seconds at length {}.", config.max_seconds, length + 1);
                        return if found_any { Outcome::Found } else { Outcome::TimeLimit };
                    }
                }
            }
        }

        let new_length = length + 1;
        let smallest: Vec<String> = next
            .iter()
            .take(6)
            .map(|(spread, bucket)| format!("{}:{}/{}", spread, bucket.items.len(), bucket.offered))
            .collect();
        println!(
            "length {:3}: extended {:6} braids, {:5.1}s elapsed, smallest spreads (spread:kept/offered) {}",
            new_length,
            selected_count,
            started.elapsed().as_secs_f64(),
            smallest.join(" ")
        );

        if let Some(bucket) = next.get(&1) {
            for item in &bucket.items {
                let kind = classify(item, &pieces, &crossings, config.prime);
                report(config, item, &pieces, &kind, new_length);
                if matches!(kind, Kind::Kernel { .. }) {
                    found_any = true;
                }
            }
        }

        if found_any {
            if levels_after_find >= config.extra_levels {
                return Outcome::Found;
            }
            levels_after_find += 1;
        }
        current = next;
        if current.is_empty() {
            break;
        }
    }

    println!("Stopped: reached the maximum length {}.", config.max_length);
    if found_any { Outcome::Found } else { Outcome::NothingFound }
}

/// Decide what a braid with spread 1 is, by comparing its matrix with a power of the half twist.
///
/// The Burau matrix of any braid with c crossings has determinant (-1)^c v^(2c). A kernel
/// braid has determinant 1, and the half twist has 6 crossings, so a positive braid that is
/// a kernel braid times the m-th power of the half twist must have exactly 6m crossings.
fn classify(item: &Item, pieces: &Pieces, crossings: &[usize], prime: u16) -> Kind {
    let total: usize = item.pieces.iter().map(|&p| crossings[p as usize]).sum();
    if total % 6 != 0 {
        return Kind::Other;
    }
    let half_twists = total / 6;
    let twist = &pieces.matrices[pieces.half_twist];
    let power = (0..half_twists).fold(Matrix::identity(), |m, _| m.multiply(twist, prime));
    if item.matrix.shift != power.shift || item.matrix.len != 1 {
        return Kind::Other;
    }
    // In a direct search the 2 by 2 matrix must also be that of the same power of the half
    // twist, which is v^6 to that power times the identity.
    if let Some(small) = &item.small {
        if small.shift as usize != 6 * half_twists || small.len != 1 || small.coeffs != [1, 0, 0, 1] {
            return Kind::Other;
        }
    }
    // Look for a number s with matrix = s * power, comparing all 9 entries.
    for scalar in 1..prime {
        let matches = (0..ENTRIES)
            .all(|e| item.matrix.coeffs[e] as u16 == (power.coeffs[e] as u16 * scalar) % prime);
        if matches {
            return if scalar == 1 {
                Kind::Kernel { half_twists }
            } else {
                Kind::ScalarMultiple { half_twists, scalar: scalar as u8 }
            };
        }
    }
    Kind::Other
}

/// Print a braid with spread 1 and, if an output file was given, append it there.
fn report(config: &Config, item: &Item, pieces: &Pieces, kind: &Kind, length: usize) {
    let positive_word: Vec<u8> = item.pieces.iter().flat_map(|&p| pieces.words[p as usize].iter().copied()).collect();
    let (label, half_twists, scalar) = match kind {
        Kind::Kernel { half_twists } => (if config.direct { "direct" } else { "kernel" }, *half_twists, 1),
        Kind::ScalarMultiple { half_twists, scalar } => ("scalar_multiple", *half_twists, *scalar),
        Kind::Other => ("other", 0, 0),
    };
    let word_text: Vec<String> = positive_word.iter().map(|g| g.to_string()).collect();
    let line = format!(
        "{{\"prime\":{},\"seed\":{},\"kind\":\"{}\",\"garside_length\":{},\"crossings\":{},\"half_twists\":{},\"scalar\":{},\"positive_word\":[{}]}}",
        config.prime,
        config.seed,
        label,
        length,
        positive_word.len(),
        half_twists,
        scalar,
        word_text.join(",")
    );
    match kind {
        Kind::Kernel { half_twists } => println!(
            "FOUND a {label} braid at Garside length {length}: the half twist to the power -{half_twists}, times a positive braid with {} crossings.",
            positive_word.len()
        ),
        Kind::ScalarMultiple { scalar, .. } => println!(
            "Near miss at Garside length {length}: matrix is {scalar} times that of a power of the half twist."
        ),
        Kind::Other => println!("Spread 1 at Garside length {length}, but not a power of the half twist."),
    }
    println!("{line}");
    if let Some(path) = &config.output {
        let file = std::fs::OpenOptions::new().create(true).append(true).open(path);
        match file {
            Ok(mut file) => {
                let _ = writeln!(file, "{line}");
            }
            Err(error) => eprintln!("could not write to {path}: {error}"),
        }
    }
}
