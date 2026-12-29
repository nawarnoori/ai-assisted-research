//! This package made the searches with 20 and 24 letters of Remark 6.4 of the paper. It is a faster copy of the package
//! tools/jones-mod-p; the computations differ only in this file and in three_moves.rs. The letters that may follow a word
//! are found with one bit operation, which makes the search about one third faster. The output was equal for all words with
//! 18 letters, for one part of the search with 22 letters and for one part of the search with 24 letters.
//! Build: cargo build --release. Run: target/release/braid-search --help.
//!
//! List all braid words of a given length up to the obvious symmetries, with their polynomials.
//!
//! These changes of a word do not change the closure, apart from its direction and mirror image:
//! rotating the word, exchanging neighbouring letters that commute, reading the word backwards,
//! turning the braid over (generator i becomes generator n - i), and the mirror image (every letter
//! becomes its inverse). The search visits only words that can still be the alphabetically smallest
//! among all words obtained in these ways, and leaves out words in which a letter stands next to its
//! inverse. The first conditions are necessary for being the smallest, not sufficient. So every class
//! in which no word has a letter next to its inverse is visited at least once, and some are visited
//! more than once. The other classes may be missed: they have the closure of a word that is two
//! letters shorter. To cover all closed braids of a length, search the shorter lengths as well.
//!
//! Letters are numbered 0, 1, 2, 3, ... for the braid letters 1, -1, 2, -2, ...

use crate::braid::{TemperleyLieb, MARGIN};
use crate::contract::with_width;
use crate::laurent::Jones;
use crate::ring::Ring;
use crate::three_moves::ThreeMoves;

/// What to search.
pub struct Search<'a> {
    pub algebra: &'a TemperleyLieb,
    /// The number of letters of the words.
    pub length: usize,
    /// Visit only words whose closure is a knot.
    pub knots_only: bool,
    /// Visit only words of one 3-move class.
    pub class: Option<&'a ThreeMoves>,
    /// The search is cut into this many parts, which can be done in any order and place.
    pub parts: usize,
}

/// How many words one part has seen.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Words that satisfy all conditions.
    pub words: u64,
    /// Words whose polynomial was computed: with `knots_only` those that close to a knot.
    pub visited: u64,
}

/// A visited word with its polynomial, still in the form in which the search holds it.
pub struct Leaf<'a, R: Ring> {
    pub ring: R,
    algebra: &'a TemperleyLieb,
    letters: &'a [u8],
    cells: &'a [R::E],
    offset: usize,
    writhe: i32,
}

impl<R: Ring> Leaf<'_, R> {
    /// The braid word with letters 1, -1, 2, -2, ...
    pub fn word(&self) -> Vec<i32> {
        self.letters.iter().map(|&l| if l % 2 == 0 { l as i32 / 2 + 1 } else { -(l as i32 / 2) - 1 }).collect()
    }

    /// The polynomial. Modulo m the coefficients may still be negative; `reduce` tidies them.
    pub fn jones(&self) -> Jones {
        self.algebra.finish(self.ring, self.cells, self.offset, self.writhe)
    }

    /// The number of coefficients that are not zero.
    #[inline]
    pub fn terms(&self) -> usize {
        self.cells.iter().map(|&c| (c != R::E::default()) as usize).sum()
    }

    /// Highest power minus lowest power.
    #[inline]
    pub fn span(&self) -> usize {
        let used = |c: &R::E| *c != R::E::default();
        match (self.cells.iter().position(used), self.cells.iter().rposition(used)) {
            (Some(first), Some(last)) => last - first,
            _ => 0,
        }
    }
}

/// The ways to read a letter: as its mirror image, with the braid turned over, both, and plainly.
/// Reading forwards uses only the first three, because plain rotations are dealt with separately.
const READINGS: usize = 4;
const FORWARD: u8 = 0b0111;

struct Walk<'a, R: Ring, F, const W: usize> {
    search: &'a Search<'a>,
    ring: R,
    visit: F,
    part: usize,
    depth: usize,
    prefixes: usize,
    counts: Counts,
    letters: Vec<u8>,
    writhe: Vec<i32>,
    /// Where each strand has gone, after every prefix.
    places: Vec<[u8; 16]>,
    element: Vec<u32>,
    /// Bit j says that the reading that starts with letter j agrees so far with the word itself.
    ties: Vec<[u64; READINGS]>,
    read_as: [[u8; 32]; READINGS],
    /// Bit r says that reading r turns the letter into letter 0, with which every visited word begins.
    /// In all other readings a word that starts with this letter is larger than the word itself.
    reads_as_first: [u8; 32],
    /// For every letter the set of letters that may stand after it; entry 31 is for the first place.
    may_follow: [u32; 32],
    /// The Temperley-Lieb vectors of the prefixes, up to `valid` letters.
    vectors: Vec<Vec<R::E>>,
    offsets: Vec<usize>,
    valid: usize,
    /// The closures needed for the last letter: entry 0 without it, entry i + 1 after U_i.
    closures: Vec<Vec<R::E>>,
    closure_known: u32,
    work: Vec<R::E>,
    leaf: Vec<R::E>,
}

impl<'a> Search<'a> {
    fn check(&self) -> Result<(), String> {
        if !(2..=64).contains(&self.length) {
            return Err("the length must be from 2 to 64".into());
        }
        if self.algebra.strands < 2 || self.parts == 0 {
            return Err("a search needs at least 2 strands and at least one part".into());
        }
        Ok(())
    }

    /// Search one part and call `visit` for every word. The coefficients are those of `ring`; for
    /// exact coefficients the ring has to have at least length + strands + 1 bits.
    pub fn run<R: Ring>(&self, ring: R, part: usize, visit: impl FnMut(&Leaf<R>)) -> Result<Counts, String> {
        self.check()?;
        let n = self.algebra.strands;
        // A closed braid can be a knot only if length and strands - 1 are both even or both odd.
        if self.knots_only && (self.length + n) % 2 == 0 {
            return Ok(Counts::default());
        }
        with_width!(self.length + 3, W => {
            let size = self.algebra.cells::<R, W>();
            let long = W + 2 * MARGIN;
            let zero = R::E::default();
            let mut read_as = [[0u8; 32]; READINGS];
            let mut reads_as_first = [0u8; 32];
            for letter in 0..2 * (n as u8 - 1) {
                let turned = 2 * (n as u8 - 2 - letter / 2) + letter % 2;
                for (row, value) in read_as.iter_mut().zip([letter ^ 1, turned, turned ^ 1, letter]) {
                    row[letter as usize] = value;
                }
                for (r, row) in read_as.iter().enumerate() {
                    reads_as_first[letter as usize] |= ((row[letter as usize] == 0) as u8) << r;
                }
            }
            // Not the inverse, and commuting neighbours only in increasing order.
            let all = (1u32 << (2 * (n - 1))) - 1;
            let may_follow = std::array::from_fn(|last| {
                if last == 31 { 1 } else { all & !(1 << (last ^ 1)) & !((1u32 << ((last / 2).saturating_sub(1) * 2)) - 1) }
            });
            let mut places = [0u8; 16];
            for (i, place) in places.iter_mut().enumerate() {
                *place = i as u8;
            }
            let mut walk = Walk::<R, _, W> {
                search: self,
                ring,
                visit,
                part,
                depth: (self.length / 2).min(9),
                prefixes: 0,
                counts: Counts::default(),
                letters: vec![0; self.length + 1],
                writhe: vec![0; self.length + 1],
                places: vec![places; self.length + 1],
                element: vec![self.class.map_or(0, |c| c.start); self.length + 1],
                ties: vec![[0; READINGS]; self.length + 1],
                read_as,
                reads_as_first,
                may_follow,
                vectors: vec![vec![zero; size]; self.length],
                offsets: vec![W / 2; self.length],
                valid: 0,
                closures: vec![vec![zero; long]; n],
                closure_known: 0,
                work: Vec::new(),
                leaf: vec![zero; long],
            };
            walk.vectors[0][W + W / 2] = ring.one();
            walk.extend(1, 1);
            Ok(walk.counts)
        })
    }
}

impl<R: Ring, F: FnMut(&Leaf<R>), const W: usize> Walk<'_, R, F, W> {
    /// Choose letter t. `period` is the length of the longest prefix that is smaller than all its
    /// own rotations; this is the usual way to list words that are the smallest of their rotations.
    fn extend(&mut self, t: usize, period: usize) {
        let lowest = self.letters[t - period];
        // The letters that pass the simple rules are found together, as a set of bits.
        let mut choices = self.may_follow[if t == 1 { 31 } else { self.letters[t - 1] as usize }] >> lowest << lowest;
        if let Some(class) = self.search.class {
            choices &= class.within(self.element[t - 1], self.search.length - t);
        }
        while choices != 0 {
            let letter = choices.trailing_zeros() as u8;
            choices &= choices - 1;
            if !self.place(t, letter) {
                continue;
            }
            let period = if letter == lowest { period } else { t };
            if t < self.search.length {
                self.extend(t + 1, period);
            } else if t % period == 0 {
                self.finish_word();
            }
            // The smallest of the mirror images starts with the letter 1.
            if t == 1 {
                break;
            }
        }
    }

    /// Put a letter in place t. Returns false if no word that begins like this has to be visited.
    #[inline(always)]
    fn place(&mut self, t: usize, letter: u8) -> bool {
        let length = self.search.length;
        self.letters[t] = letter;
        if let Some(class) = self.search.class {
            self.element[t] = class.next[self.element[t - 1] as usize].0[letter as usize];
        }
        // Compare the other readings of the word with the word itself, as far as they are known.
        // Forwards: the readings that were equal so far, and the one that starts with this letter.
        let as_first = self.reads_as_first[letter as usize];
        let mut ties = self.ties[t - 1];
        for (r, ties) in ties.iter_mut().enumerate().take(READINGS - 1) {
            let mut open = *ties;
            if open != 0 {
                let read = self.read_as[r][letter as usize];
                while open != 0 {
                    let start = open.trailing_zeros() as usize;
                    open &= open - 1;
                    let own = self.letters[t - start];
                    if read < own {
                        return false;
                    }
                    if read > own {
                        *ties &= !(1 << start);
                    }
                }
            }
            *ties |= ((as_first & FORWARD) as u64 >> r & 1) << (t - 1);
        }
        self.ties[t] = ties;
        // Backwards from this letter, in all four readings.
        let mut readings = as_first;
        while readings != 0 {
            let read_as = &self.read_as[readings.trailing_zeros() as usize];
            readings &= readings - 1;
            for i in 1..t {
                let (read, own) = (read_as[self.letters[t - i] as usize], self.letters[i + 1]);
                if read < own {
                    return false;
                }
                if read > own {
                    break;
                }
            }
        }
        if t == self.depth {
            let mine = self.prefixes % self.search.parts == self.part;
            self.prefixes += 1;
            if !mine {
                return false;
            }
        }
        if t < length {
            self.valid = self.valid.min(t - 1);
        }
        let mut places = self.places[t - 1];
        places.swap(letter as usize / 2, letter as usize / 2 + 1);
        self.places[t] = places;
        self.writhe[t] = self.writhe[t - 1] + if letter % 2 == 0 { 1 } else { -1 };
        true
    }

    fn is_knot(&self) -> bool {
        let places = &self.places[self.search.length];
        let (mut at, mut steps) = (places[0], 1);
        while at != 0 {
            at = places[at as usize & 15];
            steps += 1;
        }
        steps == self.search.algebra.strands
    }

    fn finish_word(&mut self) {
        let length = self.search.length;
        let last = self.letters[length];
        if last == self.letters[1] ^ 1 {
            return;
        }
        self.counts.words += 1;
        if self.search.knots_only && !self.is_knot() {
            return;
        }
        self.counts.visited += 1;
        let algebra = self.search.algebra;
        if self.valid < length - 1 {
            for t in self.valid + 1..length {
                self.step_vector(t);
            }
            self.valid = length - 1;
            self.closure_known = 0;
        }
        // The last letter is 1 + t^(+-1/2) U_i, so the closure is a sum of two closures of the word
        // without its last letter. Both are shared by all words with the same beginning.
        let generator = last as usize / 2;
        for which in [0, generator + 1] {
            if self.closure_known >> which & 1 == 0 {
                self.closure_known |= 1 << which;
                algebra.close::<R, W>(
                    self.ring,
                    &self.vectors[length - 1],
                    &algebra.circles[which],
                    &mut self.work,
                    &mut self.closures[which],
                );
            }
        }
        let long = W + 2 * MARGIN;
        let positive = last % 2 == 0;
        let half = !algebra.closed_is_half();
        let shift = match (positive, half) {
            (true, false) | (false, true) => 1,
            (true, true) => 0,
            (false, false) => 2,
        };
        let plain = &self.closures[0][1..long - 1];
        let after = &self.closures[generator + 1][shift..shift + long - 2];
        for ((cell, &x), &y) in self.leaf[1..long - 1].iter_mut().zip(plain).zip(after) {
            *cell = self.ring.add(x, y);
        }
        let leaf = Leaf {
            ring: self.ring,
            algebra,
            letters: &self.letters[1..],
            cells: &self.leaf,
            offset: self.offsets[length - 1],
            writhe: self.writhe[length],
        };
        (self.visit)(&leaf);
    }

    /// Compute the vector of the first t letters from that of the first t - 1.
    fn step_vector(&mut self, t: usize) {
        let letter = self.letters[t];
        let (before, rest) = self.vectors.split_at_mut(t);
        let (old, new) = (&before[t - 1], &mut rest[0]);
        // With N negative and P positive letters the powers lie between -N and P. Keep them away
        // from the first and the last cell, and move everything to the middle when they come close.
        let (length, writhe) = (t as i32, self.writhe[t]);
        let (negative, positive) = (((length - writhe) / 2) as usize, ((length + writhe) / 2) as usize);
        let offset = self.offsets[t - 1];
        if offset > negative && offset + positive < W - 1 {
            new.copy_from_slice(old);
            self.offsets[t] = offset;
        } else {
            let middle = negative + (W - t) / 2;
            for (from, to) in old.chunks_exact(W).zip(new.chunks_exact_mut(W)) {
                to.fill(R::E::default());
                if middle > offset {
                    to[middle - offset..].copy_from_slice(&from[..W - (middle - offset)]);
                } else {
                    to[..W - (offset - middle)].copy_from_slice(&from[offset - middle..]);
                }
            }
            self.offsets[t] = middle;
        }
        self.search.algebra.apply::<R, W>(self.ring, new, letter as usize / 2, letter % 2 == 0);
    }
}
