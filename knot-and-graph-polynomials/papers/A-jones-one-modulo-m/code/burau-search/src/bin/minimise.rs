// Paper A uses this for the search that found the braid of Theorem A (the search is not part of the proof). How to run it: see README.md of the paper folder.
//! Look for the knot with the fewest crossings that our construction gives.
//!
//! This is the Rust version of minimise_knot.py, with one more stage added. It uses no
//! outside packages. Nothing it prints is taken on trust: knot_io.py checks the result from
//! scratch with the independent Python code.
//!
//! Input: a text file with one kernel braid per line, written as whole numbers separated by
//! spaces. The first number is how many copies of Delta^-1 the braid starts with, and the
//! rest are the letters of the positive word that follows (1, 2 or 3).
//!
//! Stage 1 tries every way of writing the braid that minimise_knot.py describes: every
//! conjugate obtained by moving letters from the front to the back, the best way of merging
//! stretches of the word with copies of Delta^-1, both copies of the three-strand full
//! twist, and all 48 tails.
//!
//! Stage 2 takes the shortest closed braid words from stage 1 and shortens them further by
//! a long random walk. Each step rewrites the word with a rule that does not change the
//! knot, and then cancels any letter that ends up next to its inverse:
//!   - two neighbouring letters that involve separate pairs of strands swap places;
//!   - three letters i j i become j i j, with the signs carried over as the braid relation allows;
//!   - the word, read as a closed loop, is rotated, which is a conjugation.
//! These steps never make the word longer, so a walk that used only them would get stuck at
//! a word that no single step can shorten. To escape, the walk sometimes inserts a letter
//! next to its own inverse, which makes the word two letters longer without changing the
//! knot. The inserted pair can then drift apart and let other letters cancel. The word is
//! never allowed to grow more than `slack` letters beyond the shortest one seen, and the
//! shortest one seen is what is returned.

use std::collections::BTreeMap;
use std::time::Instant;

type Word = Vec<i8>;

fn flip(word: &[i8]) -> Word {
    word.iter().map(|&g| g.signum() * (4 - g.abs())).collect()
}

fn inverse(word: &[i8]) -> Word {
    word.iter().rev().map(|&g| -g).collect()
}

/// Cancel neighbouring inverse letters, also across the join of the closed braid.
fn reduce_closed(word: &[i8]) -> Word {
    let mut out: Word = Vec::with_capacity(word.len());
    for &g in word {
        if out.last() == Some(&-g) {
            out.pop();
        } else {
            out.push(g);
        }
    }
    let mut start = 0;
    let mut end = out.len();
    while end - start >= 2 && out[start] == -out[end - 1] {
        start += 1;
        end -= 1;
    }
    out[start..end].to_vec()
}

/// For a positive word x in which no two strands cross twice, a positive y with x y = Delta.
fn complement(word: &[i8]) -> Word {
    let mut strands = [0usize, 1, 2, 3];
    let mut crossed = [[false; 4]; 4];
    let mut count = 0;
    for &g in word {
        let i = g as usize;
        let (a, b) = (strands[i - 1], strands[i]);
        crossed[a.min(b)][a.max(b)] = true;
        count += 1;
        strands.swap(i - 1, i);
    }
    let mut result = Vec::new();
    while count < 6 {
        for i in 1..=3usize {
            let (a, b) = (strands[i - 1], strands[i]);
            if !crossed[a.min(b)][a.max(b)] {
                crossed[a.min(b)][a.max(b)] = true;
                count += 1;
                strands.swap(i - 1, i);
                result.push(i as i8);
                break;
            }
        }
    }
    result
}

/// How many letters starting at `start` form a stretch in which no two strands cross twice.
fn longest_simple_stretch(word: &[i8], start: usize) -> usize {
    let mut strands = [0usize, 1, 2, 3];
    let mut crossed = [[false; 4]; 4];
    let mut length = 0;
    while length < 6 && start + length < word.len() {
        let i = word[start + length] as usize;
        let (a, b) = (strands[i - 1], strands[i]);
        if crossed[a.min(b)][a.max(b)] {
            break;
        }
        crossed[a.min(b)][a.max(b)] = true;
        strands.swap(i - 1, i);
        length += 1;
    }
    length
}

/// Shortest word for Delta^-k times `positive`, over all k of the given parity and all ways
/// of cutting the positive word into stretches. A stretch x merged with one Delta^-1 becomes
/// the inverse of its complement, which has 6 - len(x) letters.
fn best_writing(positive: &[i8], parity: usize) -> Option<Word> {
    const INFINITY: u32 = u32::MAX / 2;
    let n = positive.len();
    // best[j][p]: fewest letters for the first j letters, p = parity of merged stretches.
    let mut best = vec![[INFINITY; 2]; n + 1];
    let mut choice = vec![[(0usize, 0usize, false); 2]; n + 1];
    best[0][0] = 0;
    for j in 0..n {
        let longest = longest_simple_stretch(positive, j);
        for p in 0..2 {
            if best[j][p] >= INFINITY {
                continue;
            }
            for length in 1..=longest {
                for merged in [false, true] {
                    let cost = if merged { 6 - length } else { length } as u32;
                    let q = p ^ merged as usize;
                    if best[j][p] + cost < best[j + length][q] {
                        best[j + length][q] = best[j][p] + cost;
                        choice[j + length][q] = (j, p, merged);
                    }
                }
            }
        }
    }
    if best[n][parity] >= INFINITY {
        return None;
    }
    let mut pieces = Vec::new();
    let (mut j, mut p) = (n, parity);
    while j > 0 {
        let (i, q, merged) = choice[j][p];
        pieces.push((i, j, merged));
        j = i;
        p = q;
    }
    pieces.reverse();
    let mut pending = pieces.iter().filter(|piece| piece.2).count();
    let mut word = Vec::new();
    for (i, j, merged) in pieces {
        let part = if merged {
            // Delta^-pending x = flip^(pending-1)(inverse of the complement of x) Delta^-(pending-1)
            pending -= 1;
            inverse(&complement(&positive[i..j]))
        } else {
            positive[i..j].to_vec()
        };
        if pending % 2 == 1 {
            word.extend(flip(&part));
        } else {
            word.extend(part);
        }
    }
    Some(word)
}

/// The same small random number generator as in the search program (xoshiro256**).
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

    /// A random whole number below `bound`. The slight unevenness of `%` does not matter here.
    fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }
}

/// Remove letters that sit next to their inverse, looking only near position `at`.
fn cancel_near(word: &mut Word, at: usize) {
    let mut i = at.saturating_sub(2);
    let mut checked = 0;
    while i + 1 < word.len() && checked < 6 {
        if word[i] == -word[i + 1] {
            word.drain(i..i + 2);
            i = i.saturating_sub(1);
            checked = 0;
        } else {
            i += 1;
            checked += 1;
        }
    }
}

/// One long random walk of rewriting steps. Returns the shortest word seen.
/// With `slack` 0 the walk never lengthens the word.
fn random_walk(start: &[i8], seed: u64, steps: u64, slack: usize) -> Word {
    let mut random = Random::new(seed);
    let mut word = start.to_vec();
    let mut best = word.clone();
    for step in 0..steps {
        let n = word.len();
        if n < 4 {
            break;
        }
        if step % 64 == 0 {
            // Rotate the closed word, then cancel across what used to be the join.
            let shift = random.below(n);
            word.rotate_left(shift);
            word = reduce_closed(&word);
            continue;
        }
        if slack > 0 && step % 16 == 5 && n + 2 <= best.len() + slack {
            let at = random.below(n + 1);
            let letter = (1 + random.below(3)) as i8 * if random.below(2) == 0 { 1 } else { -1 };
            word.insert(at, -letter);
            word.insert(at, letter);
            continue;
        }
        let i = random.below(n - 1);
        let (x, y) = (word[i], word[i + 1]);
        if (x.abs() - y.abs()).abs() == 2 {
            word.swap(i, i + 1);
            cancel_near(&mut word, i);
        } else if i + 2 < n {
            let z = word[i + 2];
            let neighbours = (x.abs() - y.abs()).abs() == 1 && x.abs() == z.abs();
            let same_xy = x.signum() == y.signum();
            let same_yz = y.signum() == z.signum();
            if neighbours && (same_xy || same_yz) {
                // i^a j^b i^c equals j^c i^b j^a whenever a = b or b = c.
                word[i] = y.abs() * z.signum();
                word[i + 1] = x.abs() * y.signum();
                word[i + 2] = y.abs() * x.signum();
                cancel_near(&mut word, i);
            }
        }
        if word.len() < best.len() {
            let reduced = reduce_closed(&word);
            if reduced.len() < best.len() {
                best = reduced.clone();
                word = reduced;
            }
        }
    }
    best
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    // A second use of the program: shorten one closed braid word and nothing else.
    //     minimise --shorten WORD_FILE OUTPUT_FILE THREADS SECONDS
    // The result is a conjugate of the given braid, written as letters separated by spaces.
    if args.len() == 6 && args[1] == "--shorten" {
        let text = std::fs::read_to_string(&args[2]).expect("cannot read the word file");
        let word: Word = text.split_whitespace().map(|x| x.parse().expect("bad letter")).collect();
        let threads: usize = args[4].parse().expect("THREADS must be a whole number");
        let seconds: u64 = args[5].parse().expect("SECONDS must be a whole number");
        let started = Instant::now();
        let word = &reduce_closed(&word);
        let results: Vec<Word> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..threads)
                .map(|thread| {
                    scope.spawn(move || {
                        let mut best = word.clone();
                        let mut round = 0u64;
                        while started.elapsed().as_secs() < seconds {
                            let slack = [2, 4, 6, 8, 12, 16][thread % 6];
                            let found = random_walk(&best, 0x51de ^ (thread as u64) << 32 ^ round, 2_000_000, slack);
                            if found.len() < best.len() {
                                best = found;
                            }
                            round += 1;
                        }
                        best
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let best = results.into_iter().min_by_key(|w| w.len()).unwrap();
        println!("shortened from {} to {} letters", word.len(), best.len());
        let line: Vec<String> = best.iter().map(|g| g.to_string()).collect();
        std::fs::write(&args[3], line.join(" ") + "\n").expect("cannot write the output file");
        return;
    }
    if args.len() < 5 {
        eprintln!("usage: minimise INPUT_FILE OUTPUT_FILE THREADS SECONDS [SEED] [START_WORD_FILE]");
        std::process::exit(2);
    }
    let threads: usize = args[3].parse().expect("THREADS must be a whole number");
    let seconds: u64 = args[4].parse().expect("SECONDS must be a whole number");
    let seed_base: u64 = args.get(5).map(|x| x.parse().expect("SEED must be a whole number")).unwrap_or(0);
    let started = Instant::now();

    let text = std::fs::read_to_string(&args[1]).expect("cannot read the input file");
    let mut sources: Vec<(usize, Word)> = Vec::new();
    for line in text.lines() {
        let numbers: Vec<i64> = line.split_whitespace().map(|x| x.parse().expect("bad number")).collect();
        if numbers.len() > 1 {
            sources.push((numbers[0] as usize, numbers[1..].iter().map(|&g| g as i8).collect()));
        }
    }

    // The braid T in the commutator [T, kappa]. The proof needs T to act as a central element
    // after the two outer strands' generators are identified (s3 sent to s1). The full twists
    // on three strands do that, and so does every braid that this identification sends to
    // the trivial braid, such as s1 s3^-1 and its conjugates. The shorter ones leave fewer
    // crossings. hecke_check.py confirmed that s1 s3^-1 gives the identity modulo 5.
    let twists: Vec<Word> = vec![
        vec![1, 2, 1, 2, 1, 2],
        vec![2, 3, 2, 3, 2, 3],
        vec![1, -3],
        vec![2, 1, -3, -2],
        vec![-2, 1, -3, 2],
        vec![1, 1, -3, -3],
    ];
    let mut tails: Vec<Word> = Vec::new();
    for order in [[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]] {
        for signs in 0..8 {
            tails.push((0..3).map(|k| if signs >> k & 1 == 1 { -order[k] } else { order[k] }).collect());
        }
    }

    // Stage 1. For every kernel braid keep its 16 shortest different closed words, so that
    // stage 2 also starts from braids whose stage 1 words are not the very shortest.
    let mut starts: Vec<Word> = Vec::new();
    let mut kappas: BTreeMap<(usize, Word), ()> = BTreeMap::new();
    for (copies, positive) in &sources {
        let mut shortest: BTreeMap<(usize, Word), ()> = BTreeMap::new();
        for rotation in 0..positive.len() {
            let front = &positive[..rotation];
            let mut rotated = positive[rotation..].to_vec();
            rotated.extend(if copies % 2 == 1 { flip(front) } else { front.to_vec() });
            for candidate in [rotated.clone(), flip(&rotated)] {
                let Some(kappa) = best_writing(&candidate, copies % 2) else { continue };
                let kappa_inverse = inverse(&kappa);
                kappas.insert((kappa.len(), kappa.clone()), ());
                if kappas.len() > 64 {
                    kappas.pop_last();
                }
                for twist in &twists {
                    for t in [twist.clone(), inverse(twist)] {
                        let mut body = t.clone();
                        body.extend(&kappa);
                        body.extend(inverse(&t));
                        body.extend(&kappa_inverse);
                        for tail in &tails {
                            let mut word = body.clone();
                            word.extend(tail);
                            let word = reduce_closed(&word);
                            shortest.insert((word.len(), word), ());
                            if shortest.len() > 16 {
                                shortest.pop_last();
                            }
                        }
                    }
                }
            }
        }
        starts.extend(shortest.into_keys().map(|(_, word)| word));
    }

    // Stage 1b. Shorten kappa on its own before building the knot. Every conjugate of a
    // kernel braid is a kernel braid, so kappa may be treated as a closed word and shortened
    // with the same random walk. The knot has roughly twice as many crossings as kappa has
    // letters, so each letter saved here saves two. From each shortened kappa, and each way
    // of rotating it, the knot words are then built as in stage 1.
    let kappa_starts: Vec<Word> = kappas.into_keys().map(|(_, word)| word).collect();
    let kappa_seconds = seconds / 3;
    let short_kappas: Vec<Word> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|thread| {
                let kappa_starts = &kappa_starts;
                scope.spawn(move || {
                    let mut best = kappa_starts[thread % kappa_starts.len()].clone();
                    let mut round = 0u64;
                    while started.elapsed().as_secs() < kappa_seconds {
                        let slack = [2, 4, 6, 8, 12, 16][thread % 6];
                        let found = random_walk(&best, seed_base ^ 0x5eed ^ (thread as u64) << 32 ^ round, 2_000_000, slack);
                        if found.len() < best.len() {
                            best = found;
                        }
                        round += 1;
                    }
                    best
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let shortest_kappa = short_kappas.iter().map(|k| k.len()).min().unwrap_or(0);
    println!("stage 1b: shortest kappa has {} letters, {:.1}s", shortest_kappa, started.elapsed().as_secs_f64());
    // If the environment variable KAPPA_OUT names a file, the shortened kernel braids are
    // written there, one per line, so that other programs can build on them.
    if let Ok(path) = std::env::var("KAPPA_OUT") {
        let lines: Vec<String> = short_kappas
            .iter()
            .map(|kappa| kappa.iter().map(|g| g.to_string()).collect::<Vec<_>>().join(" "))
            .collect();
        std::fs::write(&path, lines.join("\n") + "\n").expect("cannot write the KAPPA_OUT file");
    }
    for kappa in &short_kappas {
        let mut shortest: BTreeMap<(usize, Word), ()> = BTreeMap::new();
        for rotation in 0..kappa.len() {
            let mut rotated = kappa[rotation..].to_vec();
            rotated.extend(&kappa[..rotation]);
            let rotated_inverse = inverse(&rotated);
            for twist in &twists {
                for t in [twist.clone(), inverse(twist)] {
                    let mut body = t.clone();
                    body.extend(&rotated);
                    body.extend(inverse(&t));
                    body.extend(&rotated_inverse);
                    for tail in &tails {
                        let mut word = body.clone();
                        word.extend(tail);
                        let word = reduce_closed(&word);
                        shortest.insert((word.len(), word), ());
                        if shortest.len() > 8 {
                            shortest.pop_last();
                        }
                    }
                }
            }
        }
        starts.extend(shortest.into_keys().map(|(_, word)| word));
    }
    starts.sort_by_key(|word| word.len());
    starts.dedup();
    starts.truncate(256);
    // A word from an earlier run can be given as one more starting point, placed first.
    if let Some(path) = args.get(6) {
        let text = std::fs::read_to_string(path).expect("cannot read the start word file");
        let word: Word = text.split_whitespace().map(|x| x.parse().expect("bad letter")).collect();
        starts.insert(0, word);
        starts.sort_by_key(|word| word.len());
    }
    println!(
        "stage 1: {} kernel braids, shortest closed word has {} letters, {:.1}s",
        sources.len(),
        starts[0].len(),
        started.elapsed().as_secs_f64()
    );

    // Stage 2. Each thread repeats random walks from the stage 1 words until the time is up.
    let mut best = starts[0].clone();
    let results: Vec<Word> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|thread| {
                let starts = &starts;
                scope.spawn(move || {
                    let mut best = starts[0].clone();
                    let mut round = 0u64;
                    while started.elapsed().as_secs() < seconds {
                        // One round in four starts afresh from a stage 1 word. The others
                        // continue from this thread's best word. Threads use different slack.
                        let start = if round % 4 == 0 { &starts[(thread * 7 + round as usize) % starts.len()] } else { &best };
                        let slack = [0, 2, 4, 6, 8, 12][thread % 6];
                        let found = random_walk(start, seed_base ^ (thread as u64) << 32 ^ round, 2_000_000, slack);
                        if found.len() < best.len() {
                            best = found;
                        }
                        round += 1;
                    }
                    best
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for word in results {
        if word.len() < best.len() {
            best = word;
        }
    }
    println!("stage 2: shortest closed word has {} letters, {:.1}s", best.len(), started.elapsed().as_secs_f64());
    let text: Vec<String> = best.iter().map(|g| g.to_string()).collect();
    std::fs::write(&args[2], text.join(" ") + "\n").expect("cannot write the output file");
}
