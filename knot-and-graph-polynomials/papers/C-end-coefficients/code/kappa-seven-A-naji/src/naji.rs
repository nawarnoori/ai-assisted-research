// Used for: Proposition prop:values, rank 7, program A with Naji's equations.
// Build and run: cargo build --release --offline.
//! A second, much faster test "is this graph a circle graph", by Naji's theorem (W. Naji, 1985; a short proof is in
//! J. Geelen and E. Lee, "Naji's characterization of circle graphs", Journal of Graph Theory 93, 2020).
//! The theorem: a graph is a circle graph exactly when one can choose a number b(x,y) in {0,1} for every ordered pair
//! of different vertices such that, modulo 2,
//! (1) b(x,y) + b(y,x) = 1 for every edge xy;
//! (2) b(x,y) = b(x,z) for every edge yz and every x that is adjacent to neither y nor z;
//! (3) b(y,z) + b(z,y) + b(x,y) + b(x,z) = 1 whenever x is adjacent to y and z, and y and z are not adjacent.
//! For a chord diagram with a direction on each chord, b(x,y) says on which side of x the chord y starts or ends.
//!
//! By (2), b(x,.) is constant on each connected component of the graph without x and its neighbours, so one unknown
//! per component is enough. By (1), one unknown per edge is enough. The equations (3) are then solved by elimination.
use crate::circle::word_of;

/// Unknowns 0 to 254 and, in the last bit, the right-hand side.
type Row = [u64; 4];
const RIGHT: usize = 255;

/// Works only for bipartite graphs, where two neighbours of x are never adjacent.
pub fn is_circle(a: &[u64; 64], n: usize) -> bool {
    let all = if n == 64 { !0 } else { (1u64 << n) - 1 };
    let mut name = [[0u8; 64]; 64]; let mut count = 0usize;
    for x in 0..n {
        let mut m = a[x] >> x >> 1 << x << 1;
        while m != 0 { let y = m.trailing_zeros() as usize; m &= m - 1; name[x][y] = count as u8; name[y][x] = count as u8; count += 1; if count >= RIGHT { return word_of(a, n).is_some(); } }
        // The components of the graph without x and its neighbours.
        let mut rest = all & !a[x] & !(1 << x);
        while rest != 0 {
            let mut new = rest & rest.wrapping_neg(); let mut comp = 0;
            while new != 0 { let v = new.trailing_zeros() as usize; comp |= 1 << v; new = (new | a[v] & rest) & !comp; name[x][v] = count as u8; }
            rest &= !comp; count += 1; if count >= RIGHT { return word_of(a, n).is_some(); }
        }
    }
    // The system in echelon form: at[i] is the equation whose first unknown is i.
    let mut at = [[0u64; 4]; 256]; let mut used = [0u64; 4];
    for x in 0..n { let mut m = a[x];
        while m != 0 { let y = m.trailing_zeros() as usize; m &= m - 1; let mut q = m;
            while q != 0 { let z = q.trailing_zeros() as usize; q &= q - 1;
                let mut row: Row = [0; 4]; let mut flip = |i: usize| row[i >> 6] ^= 1 << (i & 63);
                flip(name[y][z] as usize); flip(name[z][y] as usize); flip(name[x][y] as usize); flip(name[x][z] as usize);
                // name[x][y] stands for b(x,y) when x < y. For x > y, b(x,y) is that unknown plus 1.
                if (x > y) == (x > z) { flip(RIGHT); }
                loop {
                    let k = if row[0] != 0 { row[0].trailing_zeros() } else if row[1] != 0 { 64 + row[1].trailing_zeros() }
                        else if row[2] != 0 { 128 + row[2].trailing_zeros() } else if row[3] != 0 { 192 + row[3].trailing_zeros() } else { break } as usize;
                    if k == RIGHT { return false; }
                    if used[k >> 6] >> (k & 63) & 1 == 0 { used[k >> 6] |= 1 << (k & 63); at[k] = row; break; }
                    for i in k >> 6..4 { row[i] ^= at[k][i]; }
                }
            } } }
    true
}
