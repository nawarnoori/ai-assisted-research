// Used for: Proposition prop:values, rank 7, program A with Naji's equations.
// Build and run: cargo build --release --offline.
//! The test "is this graph a circle graph", by exhaustive search for a chord diagram.
//! Copied from kappa-second; only the memory handling was changed.
/// Room for 48 chords. At rank 8 each class has at most 21 vertices, and one more cut may be tried: 43 chords.
pub const MAXW: usize = 96;
#[derive(Clone, Copy)]
pub struct Word { pub len: usize, pub w: [u8; MAXW], pub set: u64 }
impl Word { pub fn empty() -> Word { Word { len: 0, w: [0; MAXW], set: 0 } } }

/// Calls `go` with every word obtained by inserting chord v so that it crosses exactly the chords in t.
#[inline]
pub fn insertions(w: &Word, v: usize, t: u64, go: &mut dyn FnMut(&Word) -> bool) -> bool {
    let l = w.len; let mut p = [0u64; MAXW + 1];
    for i in 0..l { p[i + 1] = p[i] ^ (1u64 << w.w[i]); }
    // Gap l is the same gap as gap 0 on the circle, so it is left out unless the word is empty.
    let top = if l == 0 { 1 } else { l };
    for i in 0..top { let want = p[i] ^ t; for j in i..top { if p[j] == want {
        let mut z = Word { len: l + 2, w: [0; MAXW], set: w.set | 1 << v };
        z.w[..i].copy_from_slice(&w.w[..i]); z.w[i] = v as u8;
        z.w[i + 1..j + 1].copy_from_slice(&w.w[i..j]); z.w[j + 1] = v as u8;
        z.w[j + 2..l + 2].copy_from_slice(&w.w[j..l]);
        if go(&z) { return true; }
    }}}
    false
}

/// Exhaustive search for a chord diagram of the connected graph on the vertex set comp.
pub fn diagram(adj: &[u64], comp: u64) -> Option<Word> {
    let mut order = [0usize; 64]; let mut count = 0; let mut placed = 0u64;
    let mut rest = comp;
    while rest != 0 {
        let (mut best, mut key) = (0usize, (0u32, 0u32)); let mut first = true; let mut m = rest;
        while m != 0 { let v = m.trailing_zeros() as usize; m &= m - 1;
            let k = ((adj[v] & placed).count_ones(), adj[v].count_ones());
            if first || k > key { best = v; key = k; first = false; } }
        order[count] = best; count += 1; placed |= 1 << best; rest &= !(1 << best);
    }
    fn rec(adj: &[u64], order: &[usize], k: usize, w: &Word, out: &mut Word) -> bool {
        if k == order.len() { *out = *w; return true; }
        let v = order[k];
        insertions(w, v, adj[v] & w.set, &mut |z| rec(adj, order, k + 1, z, out))
    }
    let mut out = Word::empty();
    if rec(adj, &order[..count], 0, &Word::empty(), &mut out) { Some(out) } else { None }
}

/// Finds a chord diagram of any graph with n vertices, or proves that there is none.
/// First it removes, one at a time, every vertex that cannot decide the answer: a vertex without neighbours,
/// a vertex with a single neighbour, and a vertex with the same neighbours as another one. The exhaustive
/// search runs on what is left, and the removed vertices are put back into the diagram in reverse order:
/// a chord with a single neighbour u goes tightly around one end of u, and a copy of u goes next to u at both ends.
pub fn word_of(adj: &[u64], n: usize) -> Option<Word> {
    let mut a = [0u64; 64]; a[..n].copy_from_slice(&adj[..n]);
    let mut left = if n == 64 { !0 } else { (1u64 << n) - 1 };
    let mut removed = [(0usize, 0u8, 0usize); 64]; let mut count = 0;
    loop {
        let before = count; let mut m = left;
        while m != 0 { let v = m.trailing_zeros() as usize; m &= m - 1;
            let step = match a[v].count_ones() {
                0 => Some((v, 0u8, 0usize)),
                1 => Some((v, 1, a[v].trailing_zeros() as usize)),
                _ => { let mut q = left & !(1 << v); let mut hit = None;
                    while q != 0 { let u = q.trailing_zeros() as usize; q &= q - 1; if a[u] == a[v] { hit = Some((v, 2, u)); break; } } hit } };
            if let Some(x) = step { removed[count] = x; count += 1; left &= !(1 << v);
                let mut q = a[v]; while q != 0 { a[q.trailing_zeros() as usize] &= !(1 << v); q &= q - 1; } a[v] = 0; }
        }
        if count == before { break; }
    }
    let mut w = Word::empty(); let mut rest = left;
    while rest != 0 {
        let mut comp = 1u64 << rest.trailing_zeros(); loop { let mut c = comp; let mut m = comp; while m != 0 { c |= a[m.trailing_zeros() as usize]; m &= m - 1; } if c == comp { break; } comp = c; }
        let z = diagram(&a, comp)?; w.w[w.len..w.len + z.len].copy_from_slice(&z.w[..z.len]); w.len += z.len; rest &= !comp;
    }
    for &(v, kind, u) in removed[..count].iter().rev() {
        let mut z = Word::empty(); let mut seen = 0;
        for &c in &w.w[..w.len] {
            let mut put = |x: usize| { z.w[z.len] = x as u8; z.len += 1; };
            if c as usize == u && kind == 1 && seen == 0 { put(v); put(u); put(v); seen = 1; }
            else if c as usize == u && kind == 2 { if seen == 0 { put(v); put(u); } else { put(u); put(v); } seen += 1; }
            else { put(c as usize); }
        }
        if kind == 0 { z.w[z.len] = v as u8; z.w[z.len + 1] = v as u8; z.len += 2; }
        w = z;
    }
    w.set = if n == 64 { !0 } else { (1u64 << n) - 1 };
    Some(w)
}

/// Checks a chord word: chords u and v must alternate exactly when u and v are adjacent.
pub fn word_is_right(w: &Word, adj: &[u64], n: usize) -> bool {
    if w.len != 2 * n { return false; }
    let mut got = [0u64; 64]; let mut open = [usize::MAX; 64]; let mut p = [0u64; MAXW + 1];
    for i in 0..w.len { p[i + 1] = p[i] ^ (1u64 << w.w[i]); let v = w.w[i] as usize;
        if open[v] == usize::MAX { open[v] = i; } else { got[v] = (p[i + 1] ^ p[open[v]]) & !(1 << v); } }
    (0..n).all(|v| got[v] == adj[v])
}

/// For every k <= 4: may k cuts occur together? After equal vertices are removed, the graph on the cuts and the
/// edges depends only on which patterns "in cut 1, not in cut 2, ..." are taken by some edge. Bit p-1 of the
/// index says that pattern p occurs. The table holds the answer for each of the 2^15 sets of patterns of four cuts.
pub fn table_of_four() -> Vec<bool> {
    (0u32..1 << 15).map(|s| {
        let mut a = [0u64; 64]; let mut n = 4;
        for p in 1..16u64 { if s >> (p - 1) & 1 == 1 { a[n] = p; for i in 0..4 { if p >> i & 1 == 1 { a[i] |= 1 << n; } } n += 1; } }
        match word_of(&a, n) { None => false, Some(w) => { assert!(word_is_right(&w, &a, n)); true } }
    }).collect()
}
