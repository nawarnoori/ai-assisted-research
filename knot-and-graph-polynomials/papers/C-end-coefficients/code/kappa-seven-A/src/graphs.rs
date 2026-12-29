// Used for: Proposition prop:values, rank 7, program A.
// Build and run: cargo build --release --offline; ./target/release/kappa7 7 0 end 1 OUT.
//! The connected simple graphs H on r+1 points, up to isomorphism, and the symmetries of one such graph.
//! The enumeration is copied from kappa-second (function `graphs`), so the
//! graphs come in the same order and with the same labels as there.
use std::collections::HashSet;

pub struct Pairs { pub n: usize, pub id: Vec<Vec<usize>>, pub pairs: Vec<(usize, usize)> }
impl Pairs {
    pub fn new(n: usize) -> Pairs {
        let mut id = vec![vec![0usize; n]; n]; let mut pairs = vec![];
        for a in 0..n { for b in a + 1..n { id[a][b] = pairs.len(); id[b][a] = pairs.len(); pairs.push((a, b)); } }
        Pairs { n, id, pairs }
    }
    /// The edge mask of the graph g after the points are renamed by p.
    pub fn map(&self, g: u32, p: &[usize]) -> u32 {
        let mut h = 0u32; let mut m = g;
        while m != 0 { let i = m.trailing_zeros() as usize; m &= m - 1; let (a, b) = self.pairs[i]; h |= 1 << self.id[p[a]][p[b]]; }
        h
    }
}

pub fn all_perms(n: usize) -> Vec<Vec<usize>> {
    let mut out = vec![]; let mut a: Vec<usize> = (0..n).collect();
    fn go(a: &mut Vec<usize>, i: usize, out: &mut Vec<Vec<usize>>) { if i == a.len() { out.push(a.clone()); return; }
        for j in i..a.len() { a.swap(i, j); go(a, i + 1, out); a.swap(i, j); } }
    go(&mut a, 0, &mut out); out
}

/// All connected graphs on n points with at most 3n-6 edges, one edge mask for each isomorphism class.
pub fn connected_graphs(n: usize) -> Vec<u32> {
    let ps = Pairs::new(n); let perms = all_perms(n);
    let deg = |g: u32| { let mut d = vec![0usize; n]; for (i, &(a, b)) in ps.pairs.iter().enumerate() { if g >> i & 1 == 1 { d[a] += 1; d[b] += 1; } } d };
    let canon = |g: u32| -> u32 { let d = deg(g); let mut best = u32::MAX;
        'p: for p in &perms { let mut q = [0usize; 10]; for a in 0..n { q[p[a]] = d[a]; }
            for i in 1..n { if q[i - 1] < q[i] { continue 'p; } }
            best = best.min(ps.map(g, p)); } best };
    let maxe = if n >= 3 { 3 * n - 6 } else { 1 };
    let mut trees: HashSet<u32> = HashSet::new(); trees.insert(1 << ps.id[0][1]);
    for t in 2..n { let mut nx = HashSet::new(); for &g in &trees { for a in 0..t { nx.insert(g | 1 << ps.id[a][t]); } } trees = nx; }
    let mut level: HashSet<u32> = trees.into_iter().map(canon).collect();
    let mut all: Vec<u32> = vec![];
    for _e in n - 1..=maxe { let mut v: Vec<u32> = level.iter().copied().collect(); v.sort(); all.extend(&v);
        let mut nx = HashSet::new(); let mut raw = HashSet::new();
        for g in v { for i in 0..ps.pairs.len() { if g >> i & 1 == 0 && raw.insert(g | 1 << i) { nx.insert(canon(g | 1 << i)); } } } level = nx; }
    all
}

/// Decides planarity by Wagner's theorem: a graph is planar unless repeated contraction of edges leads to a
/// graph that contains all edges of K5 or of K3,3. The graph is given by neighbour masks.
pub fn planar(adj: &[u8], seen: &mut HashSet<Vec<u8>>) -> bool {
    let n = adj.len();
    if n < 5 || !seen.insert(adj.to_vec()) { return true; }
    for s in 0u32..1 << n {
        if s.count_ones() == 5 && (0..n).all(|a| s >> a & 1 == 0 || (s as u8 & !(1 << a)) & !adj[a] == 0) { return false; }
        if s.count_ones() == 3 { let common = (0..n).filter(|a| s >> a & 1 == 1).fold(255u8, |c, a| c & adj[a]) & !(s as u8);
            if common.count_ones() >= 3 { return false; } }
    }
    for a in 0..n { for b in a + 1..n { if adj[a] >> b & 1 == 1 {
        // Contract the edge ab: point b is merged into a and the later points move down by one.
        let mut m = adj.to_vec(); m[a] = (m[a] | m[b]) & !(1 << a | 1 << b);
        for c in 0..n { if c != a && c != b && m[c] >> b & 1 == 1 { m[c] |= 1 << a; } }
        m.remove(b);
        for x in m.iter_mut() { let low = *x & ((1u16 << b) - 1) as u8; let high = ((*x as u16) >> (b + 1) << b) as u8; *x = low | high; }
        if !planar(&m, seen) { return false; }
    }}}
    true
}
pub fn is_planar(g: u32, ps: &Pairs) -> bool {
    let mut adj = vec![0u8; ps.n];
    for (i, &(a, b)) in ps.pairs.iter().enumerate() { if g >> i & 1 == 1 { adj[a] |= 1 << b; adj[b] |= 1 << a; } }
    planar(&adj, &mut HashSet::new())
}

/// A closure that brings an edge mask to a standard form, the same for isomorphic graphs.
/// It is the smallest mask over all renamings that sort the points by degree.
fn standard_form<'a>(ps: &'a Pairs, perms: &'a [Vec<usize>]) -> impl Fn(u32) -> u32 + 'a {
    move |g| {
        let n = ps.n; let mut d = [0usize; 10]; for (i, &(a, b)) in ps.pairs.iter().enumerate() { if g >> i & 1 == 1 { d[a] += 1; d[b] += 1; } }
        let mut best = u32::MAX;
        'p: for p in perms { let mut q = [0usize; 10]; for a in 0..n { q[p[a]] = d[a]; }
            for i in 1..n { if q[i - 1] < q[i] { continue 'p; } }
            best = best.min(ps.map(g, p)); }
        best
    }
}

/// Two graphs H whose cuts are the same sets of edges, after the edges are renamed, lead to the same graphs
/// Gamma, so one of them is enough. Whitney's theorem says that such graphs are linked by two moves: glue two
/// halves that share one point together at other points, or turn over a half that shares two points with the rest.
/// This function joins graphs that are linked by such moves and keeps, from each class, a graph with the most
/// symmetries. If it missed a link, the only harm would be repeated work.
pub fn one_per_cut_space(list: &[u32], ps: &Pairs) -> Vec<u32> {
    use std::collections::HashMap;
    let n = ps.n; let perms = all_perms(n); let canon = standard_form(ps, &perms);
    let place: HashMap<u32, usize> = list.iter().enumerate().map(|(i, &g)| (g, i)).collect();
    let mut class: Vec<usize> = (0..list.len()).collect();
    fn root(c: &mut [usize], mut a: usize) -> usize { while c[a] != a { c[a] = c[c[a]]; a = c[a]; } a }
    let mut seen: HashMap<u32, usize> = HashMap::new();
    for (gi, &g) in list.iter().enumerate() {
        let es: Vec<(usize, usize)> = (0..ps.pairs.len()).filter(|i| g >> i & 1 == 1).map(|i| ps.pairs[i]).collect();
        let mut link = |f: &dyn Fn(usize, bool) -> usize, s: usize| {
            // Edges with an end in s belong to the moved half; f gives the new name of an end.
            let mut h = 0u32; for &(a, b) in &es { let moved = s >> a & 1 == 1 || s >> b & 1 == 1; let (x, y) = (f(a, moved), f(b, moved)); h |= 1 << ps.id[x][y]; }
            let to = *seen.entry(h).or_insert_with(|| place[&canon(h)]);
            let (x, y) = (root(&mut class, gi), root(&mut class, to)); class[x.max(y)] = x.min(y);
        };
        for u in 0..n { for v in u..n {
            // s is a set of points, without u and v, that no edge joins to the points outside s, u and v.
            for s in 1usize..1 << n { if s >> u & 1 == 1 || s >> v & 1 == 1 { continue; }
                let inside = s | 1 << u | 1 << v;
                if es.iter().any(|&(a, b)| (s >> a & 1 == 1 && inside >> b & 1 == 0) || (s >> b & 1 == 1 && inside >> a & 1 == 0)) { continue; }
                if u != v { link(&|a, m| if m && a == u { v } else if m && a == v { u } else { a }, s); }
                else { for b in 0..n { if s >> b & 1 == 0 && b != u { continue; } for a0 in 0..n { if s >> a0 & 1 == 1 { continue; }
                    link(&|a, m| if m && a == b { a0 } else if m && a == u { b } else { a }, s); } } }
            }
        }}
    }
    let mut best: HashMap<usize, (usize, usize)> = HashMap::new();
    for i in 0..list.len() { let c = root(&mut class, i); let auts = perms.iter().filter(|p| ps.map(list[i], p) == list[i]).count();
        let e = best.entry(c).or_insert((auts, i)); if auts > e.0 { *e = (auts, i); } }
    let mut keep: Vec<usize> = best.values().map(|x| x.1).collect(); keep.sort();
    keep.into_iter().map(|i| list[i]).collect()
}
