// Used for: Proposition prop:values, rank 7, program A with Naji's equations.
// Build and run: cargo build --release --offline.
//! Sets of up to 256 cuts, as two 128-bit numbers. Rank 8 has 255 cuts.
use std::ops::*;
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Set(pub u128, pub u128);
impl Set {
    pub const EMPTY: Set = Set(0, 0);
    #[inline(always)] pub fn one(i: usize) -> Set { if i < 128 { Set(1 << i, 0) } else { Set(0, 1 << (i - 128)) } }
    #[inline(always)] pub fn has(self, i: usize) -> bool { if i < 128 { self.0 >> i & 1 == 1 } else { self.1 >> (i - 128) & 1 == 1 } }
    #[inline(always)] pub fn add(&mut self, i: usize) { *self |= Set::one(i); }
    #[inline(always)] pub fn remove(&mut self, i: usize) { *self &= !Set::one(i); }
    #[inline(always)] pub fn size(self) -> u32 { self.0.count_ones() + self.1.count_ones() }
    #[inline(always)] pub fn is_empty(self) -> bool { self.0 | self.1 == 0 }
}
impl BitAnd for Set { type Output = Set; #[inline(always)] fn bitand(self, o: Set) -> Set { Set(self.0 & o.0, self.1 & o.1) } }
impl BitOr for Set { type Output = Set; #[inline(always)] fn bitor(self, o: Set) -> Set { Set(self.0 | o.0, self.1 | o.1) } }
impl Not for Set { type Output = Set; #[inline(always)] fn not(self) -> Set { Set(!self.0, !self.1) } }
impl BitAndAssign for Set { #[inline(always)] fn bitand_assign(&mut self, o: Set) { *self = *self & o; } }
impl BitOrAssign for Set { #[inline(always)] fn bitor_assign(&mut self, o: Set) { *self = *self | o; } }
/// Goes through the members from the smallest to the largest.
impl Iterator for Set { type Item = usize;
    #[inline(always)] fn next(&mut self) -> Option<usize> {
        if self.0 != 0 { let i = self.0.trailing_zeros(); self.0 &= self.0 - 1; Some(i as usize) }
        else if self.1 != 0 { let i = self.1.trailing_zeros(); self.1 &= self.1 - 1; Some(128 + i as usize) } else { None } } }
