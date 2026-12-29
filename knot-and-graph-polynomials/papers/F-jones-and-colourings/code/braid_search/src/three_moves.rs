//! Restrict a braid search to words that act trivially on the 3-colourings of the strands.
//!
//! The braid group on at most five strands, divided by the cubes of its generators, is a finite
//! group (Coxeter), with 155520 elements for five strands. An element is given by its action on
//! 3-colourings together with its exponent sum modulo 3. The words that act trivially are the
//! trivial class when the exponent sum is divisible by 3; their closures reduce to a trivial link by
//! 3-moves. On five strands the others are the class of Chen's link and its mirror image.

use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// Trivial action and exponent sum divisible by 3.
    Trivial,
    /// Trivial action and exponent sum not divisible by 3.
    Chen,
}

/// A table that tells for every element how many letters are needed to get into the class.
pub struct ThreeMoves {
    /// The element after one more letter, and in one byte for each letter how many letters that
    /// element is away from the class. Letters are numbered as in [`crate::search`].
    pub(crate) next: Vec<([u32; 8], u64)>,
    pub(crate) start: u32,
}

/// The images of the n basis colourings, each a vector of n digits in base 3, and the exponent sum.
type Element = ([u8; 5], u8);

fn step(&(mut images, sum): &Element, letter: usize) -> Element {
    // The third colour at a crossing of the colours x and y is 2x + 2y modulo 3.
    let third = |mut x: u8, mut y: u8| {
        let (mut out, mut place) = (0u32, 1u32);
        for _ in 0..5 {
            out += place * ((2 * (x % 3) + 2 * (y % 3)) % 3) as u32;
            (x, y, place) = (x / 3, y / 3, place * 3);
        }
        out as u8
    };
    let i = letter / 2;
    let (x, y) = (images[i], images[i + 1]);
    if letter % 2 == 0 {
        (images[i], images[i + 1]) = (third(x, y), x);
        (images, (sum + 1) % 3)
    } else {
        (images[i], images[i + 1]) = (y, third(x, y));
        (images, (sum + 2) % 3)
    }
}

impl ThreeMoves {
    pub fn new(strands: usize, class: Class) -> Result<ThreeMoves, String> {
        if !(2..=5).contains(&strands) {
            return Err("the restriction to a 3-move class needs from 2 to 5 strands".into());
        }
        let letters = 2 * (strands - 1);
        let identity = [1, 3, 9, 27, 81];
        let targets: &[u8] = if class == Class::Trivial { &[0] } else { &[1, 2] };
        let mut queue: Vec<Element> = targets.iter().map(|&sum| (identity, sum)).collect();
        let mut distance = vec![0u8; queue.len()];
        let mut number: HashMap<Element, u32> = queue.iter().copied().zip(0..).collect();
        let mut next = Vec::new();
        while next.len() < queue.len() {
            let element = queue[next.len()];
            let mut row = [0u32; 8];
            for (letter, entry) in row[..letters].iter_mut().enumerate() {
                let image = step(&element, letter);
                *entry = *number.entry(image).or_insert_with(|| {
                    queue.push(image);
                    distance.push(distance[next.len()] + 1);
                    queue.len() as u32 - 1
                });
            }
            next.push(row);
        }
        let next = next
            .into_iter()
            .map(|row: [u32; 8]| {
                let far = |letter: usize| if letter < letters { distance[row[letter] as usize] } else { 127 };
                (row, (0..8).fold(0, |bytes, letter| bytes | (far(letter) as u64) << (8 * letter)))
            })
            .collect();
        let start = number[&(identity, 0)];
        Ok(ThreeMoves { next, start })
    }

    /// The set of letters after which the class can still be reached with `rest` more letters.
    #[inline(always)]
    pub(crate) fn within(&self, element: u32, rest: usize) -> u32 {
        const ONES: u64 = 0x0101010101010101;
        // In every byte: 128 + rest - distance, which has its highest bit set when distance <= rest.
        let bytes = (128 + rest as u64) * ONES - self.next[element as usize].1;
        ((((bytes >> 7) & ONES).wrapping_mul(0x0102040810204080)) >> 56) as u32
    }

    /// The number of elements of the finite group.
    pub fn order(&self) -> usize {
        self.next.len()
    }
}
