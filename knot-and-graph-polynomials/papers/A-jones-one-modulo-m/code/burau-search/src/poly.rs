// Paper A uses this for the search that found the braid of Theorem A (the search is not part of the proof). How to run it: see README.md of the paper folder.
//! 3 by 3 matrices of polynomials in v with coefficients modulo a prime, and the 24 pieces.

/// Number of strands.
pub const STRANDS: usize = 4;
/// The Burau matrices for four strands are 3 by 3, so they have 9 entries.
pub const ENTRIES: usize = 9;

/// A 3 by 3 matrix of polynomials, stored as `v^shift` times a matrix whose lowest power is 0.
///
/// `coeffs` holds the 9 entries one after another, each as `len` coefficients from the
/// constant term upwards. Entry (row, column) starts at index `(3 * row + column) * len`.
/// The matrix is kept "trimmed": some entry has a non-zero constant term and some entry has
/// a non-zero coefficient of `v^(len - 1)`. So `len` is the spread described in main.rs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Matrix {
    pub shift: u32,
    pub len: usize,
    pub coeffs: Vec<u8>,
}

impl Matrix {
    pub fn identity() -> Matrix {
        let mut coeffs = vec![0u8; ENTRIES];
        coeffs[0] = 1;
        coeffs[4] = 1;
        coeffs[8] = 1;
        Matrix { shift: 0, len: 1, coeffs }
    }

    /// The 2 by 2 identity matrix, for the second test of the direct search (see main.rs).
    pub fn identity_small() -> Matrix {
        Matrix { shift: 0, len: 1, coeffs: vec![1, 0, 0, 1] }
    }

    /// Build a matrix from untrimmed entries, removing unused low and high powers of v.
    pub fn from_untrimmed(shift: u32, len: usize, coeffs: &[u8]) -> Matrix {
        let (lo, hi) = nonzero_range(coeffs, len).expect("the zero matrix cannot be trimmed");
        let new_len = hi - lo + 1;
        let entries = coeffs.len() / len;
        let mut trimmed = Vec::with_capacity(entries * new_len);
        for entry in 0..entries {
            trimmed.extend_from_slice(&coeffs[entry * len + lo..entry * len + hi + 1]);
        }
        Matrix { shift: shift + lo as u32, len: new_len, coeffs: trimmed }
    }

    /// Plain matrix multiplication modulo `prime`. Slow but simple. It is used to set up the
    /// tables and to check the fast routine below, not in the main loop of the search.
    pub fn multiply(&self, other: &Matrix, prime: u16) -> Matrix {
        self.multiply_sized(other, prime, 3)
    }

    /// The same for 2 by 2 matrices.
    pub fn multiply_small(&self, other: &Matrix, prime: u16) -> Matrix {
        self.multiply_sized(other, prime, 2)
    }

    fn multiply_sized(&self, other: &Matrix, prime: u16, size: usize) -> Matrix {
        let len = self.len + other.len - 1;
        let mut out = vec![0u32; size * size * len];
        for i in 0..size {
            for k in 0..size {
                let a = &self.coeffs[(size * i + k) * self.len..][..self.len];
                for j in 0..size {
                    let b = &other.coeffs[(size * k + j) * other.len..][..other.len];
                    let target = &mut out[(size * i + j) * len..][..len];
                    for (d, &x) in a.iter().enumerate() {
                        for (e, &y) in b.iter().enumerate() {
                            target[d + e] += x as u32 * y as u32;
                        }
                    }
                }
            }
        }
        let reduced: Vec<u8> = out.iter().map(|&x| (x % prime as u32) as u8).collect();
        Matrix::from_untrimmed(self.shift + other.shift, len, &reduced)
    }
}

/// The lowest and highest power of v that has a non-zero coefficient in any of the 9 entries.
pub fn nonzero_range(coeffs: &[u8], len: usize) -> Option<(usize, usize)> {
    let mut lo = usize::MAX;
    let mut hi = 0;
    let mut any = false;
    for entry in coeffs.chunks_exact(len) {
        if let Some(first) = entry.iter().position(|&c| c != 0) {
            let last = entry.iter().rposition(|&c| c != 0).unwrap();
            lo = lo.min(first);
            hi = hi.max(last);
            any = true;
        }
    }
    any.then_some((lo, hi))
}

/// The Burau matrix of the generator `sigma_(index + 1)`, in the form used by Gibson,
/// Williamson and Yacobi. `index` is 0, 1 or 2.
///
///   sigma_1 = [ -v^2  -v   0 ]   sigma_2 = [  1    0    0 ]   sigma_3 = [ 1   0    0  ]
///             [   0    1   0 ]             [ -v  -v^2  -v ]             [ 0   1    0  ]
///             [   0    0   1 ]             [  0    0    1 ]             [ 0  -v  -v^2 ]
pub fn generator(index: usize, prime: u16) -> Matrix {
    let minus_one = (prime - 1) as u8;
    let len = 3;
    let mut coeffs = vec![0u8; ENTRIES * len];
    let mut set = |row: usize, column: usize, power: usize, value: u8| {
        coeffs[(3 * row + column) * len + power] = value;
    };
    for diagonal in 0..3 {
        if diagonal == index {
            set(diagonal, diagonal, 2, minus_one);
        } else {
            set(diagonal, diagonal, 0, 1);
        }
    }
    if index >= 1 {
        set(index, index - 1, 1, minus_one);
    }
    if index <= 1 {
        set(index, index + 1, 1, minus_one);
    }
    Matrix::from_untrimmed(0, len, &coeffs)
}

/// The 2 by 2 Burau matrix of the three-strand braid that `sigma_(index + 1)` becomes when
/// sigma_3 is replaced by sigma_1. So index 0 and index 2 give the same matrix.
///
///   sigma_1 and sigma_3 = [ -v^2  -v ]   sigma_2 = [  1    0  ]
///                         [   0    1 ]             [ -v  -v^2 ]
pub fn generator_small(index: usize, prime: u16) -> Matrix {
    let minus_one = (prime - 1) as u8;
    let len = 3;
    let mut coeffs = vec![0u8; 4 * len];
    let mut set = |row: usize, column: usize, power: usize, value: u8| {
        coeffs[(2 * row + column) * len + power] = value;
    };
    if index == 1 {
        set(0, 0, 0, 1);
        set(1, 0, 1, minus_one);
        set(1, 1, 2, minus_one);
    } else {
        set(0, 0, 2, minus_one);
        set(0, 1, 1, minus_one);
        set(1, 1, 0, 1);
    }
    Matrix::from_untrimmed(0, len, &coeffs)
}

/// A matrix prepared for fast multiplication on the right: only its non-zero terms are kept.
pub struct SparseMatrix {
    pub shift: u32,
    pub len: usize,
    /// Each term is (row, column, power of v, coefficient).
    pub terms: Vec<(u8, u8, u16, u16)>,
}

impl SparseMatrix {
    pub fn from_matrix(matrix: &Matrix) -> SparseMatrix {
        SparseMatrix::from_sized(matrix, 3)
    }

    /// The same for a 2 by 2 matrix.
    pub fn from_small(matrix: &Matrix) -> SparseMatrix {
        SparseMatrix::from_sized(matrix, 2)
    }

    fn from_sized(matrix: &Matrix, size: usize) -> SparseMatrix {
        let mut terms = Vec::new();
        for row in 0..size {
            for column in 0..size {
                let entry = &matrix.coeffs[(size * row + column) * matrix.len..][..matrix.len];
                for (power, &c) in entry.iter().enumerate() {
                    if c != 0 {
                        terms.push((row as u8, column as u8, power as u16, c as u16));
                    }
                }
            }
        }
        SparseMatrix { shift: matrix.shift, len: matrix.len, terms }
    }
}

/// Reusable working space for `multiply_fast`, so the main loop does not allocate memory.
pub struct Scratch {
    wide: Vec<u16>,
    pub reduced: Vec<u8>,
}

impl Scratch {
    pub fn new() -> Scratch {
        Scratch { wide: Vec::new(), reduced: Vec::new() }
    }
}

/// Multiply `left` by `right` modulo `prime` and leave the untrimmed result in `scratch.reduced`.
///
/// Returns `(width, lo, hi)`: the result has `width` coefficients per entry, and `lo` and `hi`
/// are the lowest and highest powers of v that are non-zero. The spread of the product is
/// `hi - lo + 1`. The caller decides whether the product is worth keeping before any memory
/// is allocated for it, which matters because most products are thrown away.
///
/// The sums are collected in 16-bit numbers and reduced modulo `prime` once at the end. Each
/// output coefficient is a sum of at most 3 * `right.len` products, each at most
/// `(prime - 1)^2`. A piece has at most 11 coefficients per entry, so the sum is at most
/// 33 * (prime - 1)^2, which stays below 2^16 as long as `prime` is at most 43.
/// The search refuses larger primes for this reason.
pub fn multiply_fast(left: &Matrix, right: &SparseMatrix, prime: u16, scratch: &mut Scratch) -> (usize, usize, usize) {
    multiply_fast_sized(left, right, prime, scratch, 3)
}

/// The same for 2 by 2 matrices. The sums are smaller here, so the same limit on the prime
/// is more than enough.
pub fn multiply_fast_small(left: &Matrix, right: &SparseMatrix, prime: u16, scratch: &mut Scratch) -> (usize, usize, usize) {
    multiply_fast_sized(left, right, prime, scratch, 2)
}

#[inline(always)]
fn multiply_fast_sized(left: &Matrix, right: &SparseMatrix, prime: u16, scratch: &mut Scratch, size: usize) -> (usize, usize, usize) {
    let width = left.len + right.len - 1;
    scratch.wide.clear();
    scratch.wide.resize(size * size * width, 0);

    for &(k, j, power, c) in &right.terms {
        for i in 0..size {
            let source = &left.coeffs[(size * i + k as usize) * left.len..][..left.len];
            let target = &mut scratch.wide[(size * i + j as usize) * width + power as usize..][..left.len];
            for (t, &s) in target.iter_mut().zip(source) {
                *t += c * s as u16;
            }
        }
    }

    scratch.reduced.clear();
    scratch.reduced.extend(scratch.wide.iter().map(|&x| (x % prime) as u8));
    let (lo, hi) = nonzero_range(&scratch.reduced, width).expect("a product of invertible matrices is not zero");
    (width, lo, hi)
}

/// The largest prime for which the 16-bit sums in `multiply_fast` cannot overflow.
pub const LARGEST_SAFE_PRIME: u16 = 43;

/// One of the 24 rearrangements of four strands, written as where each position's strand ends up.
pub type Perm = [u8; STRANDS];

/// Everything the search needs to know about the 24 pieces.
pub struct Pieces {
    /// All 24 rearrangements. Index 0 is the one that moves nothing.
    pub perms: Vec<Perm>,
    /// A shortest word in the generators for each piece, as generator numbers 1, 2, 3.
    pub words: Vec<Vec<u8>>,
    /// The Burau matrix of each piece.
    pub matrices: Vec<Matrix>,
    pub sparse: Vec<SparseMatrix>,
    /// The 2 by 2 matrix of each piece after sigma_3 is replaced by sigma_1.
    pub small_matrices: Vec<Matrix>,
    pub small_sparse: Vec<SparseMatrix>,
    /// `followers[a]` lists the pieces that may come directly after piece `a` in a normal form.
    pub followers: Vec<Vec<u8>>,
    /// The pieces that may come first: every piece except "move nothing" and the half twist.
    pub starters: Vec<u8>,
    /// Index of the half twist, the piece in which every pair of strands crosses.
    pub half_twist: usize,
}

/// The set of generators a piece's word can end with, as a bit mask. Generator `i + 1` can
/// end the word exactly when positions `i` and `i + 1` are out of order.
fn can_end_with(perm: &Perm) -> u8 {
    let mut mask = 0;
    for i in 0..STRANDS - 1 {
        if perm[i] > perm[i + 1] {
            mask |= 1 << i;
        }
    }
    mask
}

fn inverse(perm: &Perm) -> Perm {
    let mut out = [0u8; STRANDS];
    for (position, &value) in perm.iter().enumerate() {
        out[value as usize] = position as u8;
    }
    out
}

/// The set of generators a piece's word can start with. It equals `can_end_with` of the inverse.
fn can_start_with(perm: &Perm) -> u8 {
    can_end_with(&inverse(perm))
}

/// A shortest word for a rearrangement, found by repeatedly undoing an out-of-order pair.
fn reduced_word(perm: &Perm) -> Vec<u8> {
    let mut current = *perm;
    let mut reversed = Vec::new();
    loop {
        match (0..STRANDS - 1).find(|&i| current[i] > current[i + 1]) {
            Some(i) => {
                current.swap(i, i + 1);
                reversed.push(i as u8 + 1);
            }
            None => break,
        }
    }
    reversed.reverse();
    reversed
}

impl Pieces {
    pub fn new(prime: u16) -> Pieces {
        let mut perms: Vec<Perm> = Vec::new();
        for a in 0..4u8 {
            for b in 0..4u8 {
                for c in 0..4u8 {
                    for d in 0..4u8 {
                        let perm = [a, b, c, d];
                        let mut seen = [false; 4];
                        perm.iter().for_each(|&x| seen[x as usize] = true);
                        if seen.iter().all(|&s| s) {
                            perms.push(perm);
                        }
                    }
                }
            }
        }
        assert_eq!(perms.len(), 24);
        assert_eq!(perms[0], [0, 1, 2, 3]);
        let half_twist = perms.iter().position(|p| *p == [3, 2, 1, 0]).unwrap();

        let generators: Vec<Matrix> = (0..3).map(|i| generator(i, prime)).collect();
        let words: Vec<Vec<u8>> = perms.iter().map(reduced_word).collect();
        let matrices: Vec<Matrix> = words
            .iter()
            .map(|word| {
                word.iter()
                    .fold(Matrix::identity(), |m, &g| m.multiply(&generators[g as usize - 1], prime))
            })
            .collect();
        let sparse = matrices.iter().map(SparseMatrix::from_matrix).collect();
        let small_generators: Vec<Matrix> = (0..3).map(|i| generator_small(i, prime)).collect();
        let small_matrices: Vec<Matrix> = words
            .iter()
            .map(|word| {
                word.iter().fold(Matrix::identity_small(), |m, &g| {
                    m.multiply_small(&small_generators[g as usize - 1], prime)
                })
            })
            .collect();
        let small_sparse = small_matrices.iter().map(SparseMatrix::from_small).collect();

        // Piece b may follow piece a only if every generator that b can start with is one that
        // a can end with. Otherwise that generator could be moved from b into a, and the
        // sequence would not be the normal form. This rule is what makes each braid appear once.
        let is_real_piece = |index: usize| index != 0 && index != half_twist;
        let followers = (0..24)
            .map(|a| {
                (0..24)
                    .filter(|&b| is_real_piece(b) && can_start_with(&perms[b]) & !can_end_with(&perms[a]) == 0)
                    .map(|b| b as u8)
                    .collect()
            })
            .collect();
        let starters = (0..24).filter(|&b| is_real_piece(b)).map(|b| b as u8).collect();

        Pieces { perms, words, matrices, sparse, small_matrices, small_sparse, followers, starters, half_twist }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generators_satisfy_the_braid_relations() {
        for prime in [2u16, 3, 5, 7, 41] {
            let g: Vec<Matrix> = (0..3).map(|i| generator(i, prime)).collect();
            let m = |a: &Matrix, b: &Matrix| a.multiply(b, prime);
            assert_eq!(m(&m(&g[0], &g[1]), &g[0]), m(&m(&g[1], &g[0]), &g[1]));
            assert_eq!(m(&m(&g[1], &g[2]), &g[1]), m(&m(&g[2], &g[1]), &g[2]));
            assert_eq!(m(&g[0], &g[2]), m(&g[2], &g[0]));
        }
    }

    #[test]
    fn half_twist_is_minus_v4_times_the_reversal_matrix() {
        // The paper states this as equation 2.1. It also confirms our reduced words.
        for prime in [3u16, 5, 7] {
            let pieces = Pieces::new(prime);
            let m = &pieces.matrices[pieces.half_twist];
            let minus_one = (prime - 1) as u8;
            assert_eq!(m.shift, 4);
            assert_eq!(m.len, 1);
            assert_eq!(m.coeffs, vec![0, 0, minus_one, 0, minus_one, 0, minus_one, 0, 0]);
        }
    }

    #[test]
    fn small_matrices_respect_the_relations_and_the_half_twist_is_v6() {
        for prime in [2u16, 3, 5, 7] {
            let g: Vec<Matrix> = (0..3).map(|i| generator_small(i, prime)).collect();
            let m = |a: &Matrix, b: &Matrix| a.multiply_small(b, prime);
            assert_eq!(m(&m(&g[0], &g[1]), &g[0]), m(&m(&g[1], &g[0]), &g[1]));
            assert_eq!(m(&m(&g[1], &g[2]), &g[1]), m(&m(&g[2], &g[1]), &g[2]));
            assert_eq!(m(&g[0], &g[2]), m(&g[2], &g[0]));
            // The four-strand half twist becomes the three-strand full twist, which is v^6.
            let pieces = Pieces::new(prime);
            let twist = &pieces.small_matrices[pieces.half_twist];
            assert_eq!((twist.shift, twist.len, twist.coeffs.clone()), (6, 1, vec![1, 0, 0, 1]));
        }
    }

    #[test]
    fn fast_small_multiplication_agrees_with_plain_multiplication() {
        for prime in [2u16, 5, 43] {
            let pieces = Pieces::new(prime);
            let mut scratch = Scratch::new();
            let mut left = Matrix::identity_small();
            for step in 0..400usize {
                let piece = 1 + (step * 7 + step / 3) % 23;
                let expected = left.multiply_small(&pieces.small_matrices[piece], prime);
                let (width, _, _) = multiply_fast_small(&left, &pieces.small_sparse[piece], prime, &mut scratch);
                let got = Matrix::from_untrimmed(left.shift + pieces.small_sparse[piece].shift, width, &scratch.reduced);
                assert_eq!(got, expected);
                left = expected;
            }
        }
    }

    #[test]
    fn fast_multiplication_agrees_with_plain_multiplication() {
        for prime in [2u16, 5, 7, 43] {
            let pieces = Pieces::new(prime);
            let mut scratch = Scratch::new();
            let mut left = Matrix::identity();
            // Walk through a fixed long sequence of pieces and compare at every step.
            for step in 0..400usize {
                let piece = 1 + (step * 7 + step / 3) % 23;
                let expected = left.multiply(&pieces.matrices[piece], prime);
                let (width, lo, hi) = multiply_fast(&left, &pieces.sparse[piece], prime, &mut scratch);
                let got = Matrix::from_untrimmed(left.shift + pieces.sparse[piece].shift, width, &scratch.reduced);
                assert_eq!(got, expected);
                assert_eq!(hi - lo + 1, expected.len);
                left = expected;
            }
        }
    }

    /// Count braids by number of crossings and compare with the known formula.
    ///
    /// The number of positive four-strand braids with c crossings is the coefficient of t^c in
    /// 1 / (1 - 3t + t^2 + 2t^3 - t^6). Every positive braid is a power of the half twist
    /// (6 crossings each) followed by a normal form sequence of pieces. So counting our
    /// sequences must reproduce those coefficients. This tests the "may follow" rule, which is
    /// the part of the search where a mistake would silently lose or duplicate braids.
    #[test]
    fn normal_forms_count_every_positive_braid_once() {
        const MAX: usize = 14;
        let pieces = Pieces::new(5);
        let crossings: Vec<usize> = pieces.words.iter().map(|w| w.len()).collect();

        // without_twist[c] = number of normal form sequences with c crossings in total.
        let mut without_twist = vec![0u64; MAX + 1];
        without_twist[0] = 1;
        // ending[a][c] = number of sequences with c crossings whose last piece is a.
        let mut ending = vec![vec![0u64; MAX + 1]; 24];
        for &a in &pieces.starters {
            if crossings[a as usize] <= MAX {
                ending[a as usize][crossings[a as usize]] += 1;
            }
        }
        for _ in 0..MAX {
            for a in 0..24 {
                for c in 0..=MAX {
                    without_twist[c] += ending[a][c];
                }
            }
            let mut next = vec![vec![0u64; MAX + 1]; 24];
            for a in 0..24 {
                for &b in &pieces.followers[a] {
                    for c in 0..=MAX {
                        let total = c + crossings[b as usize];
                        if ending[a][c] > 0 && total <= MAX {
                            next[b as usize][total] += ending[a][c];
                        }
                    }
                }
            }
            ending = next;
        }

        let mut expected = vec![0i64; MAX + 1];
        expected[0] = 1;
        for c in 1..=MAX {
            let at = |k: usize| if c >= k { expected[c - k] } else { 0 };
            expected[c] = 3 * at(1) - at(2) - 2 * at(3) + at(6);
        }
        for c in 0..=MAX {
            let ours: u64 = (0..=c / 6).map(|twists| without_twist[c - 6 * twists]).sum();
            assert_eq!(ours as i64, expected[c], "number of braids with {c} crossings");
        }
    }
}
