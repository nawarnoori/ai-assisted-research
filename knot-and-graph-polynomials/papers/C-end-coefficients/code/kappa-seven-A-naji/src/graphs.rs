// Used for: Proposition prop:values, rank 7, program A with Naji's equations.
// Build and run: cargo build --release --offline.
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
    pub fn map(&self, g: u64, p: &[usize]) -> u64 {
        let mut h = 0u64; let mut m = g;
        while m != 0 { let i = m.trailing_zeros() as usize; m &= m - 1; let (a, b) = self.pairs[i]; h |= 1 << self.id[p[a]][p[b]]; }
        h
    }
}

/// Calls `go` with every renaming p of the points (p[a] is the new name of a) that sorts the points by falling degree.
fn degree_perms(ps: &Pairs, g: u64, go: &mut dyn FnMut(&[usize])) {
    let n = ps.n; let mut d = vec![0usize; n];
    for (i, &(a, b)) in ps.pairs.iter().enumerate() { if g >> i & 1 == 1 { d[a] += 1; d[b] += 1; } }
    let mut sorted = d.clone(); sorted.sort_by(|a, b| b.cmp(a));
    fn rec(k: usize, d: &[usize], sorted: &[usize], used: usize, p: &mut Vec<usize>, go: &mut dyn FnMut(&[usize])) {
        if k == sorted.len() { go(p); return; }
        for a in 0..d.len() { if used >> a & 1 == 0 && d[a] == sorted[k] { p[a] = k; rec(k + 1, d, sorted, used | 1 << a, p, go); } }
    }
    rec(0, &d, &sorted, 0, &mut vec![0; n], go);
}

/// The standard form of a graph, the same for isomorphic graphs: the smallest edge mask over the renamings above.
pub fn standard_form(ps: &Pairs, g: u64) -> u64 {
    let mut best = u64::MAX; degree_perms(ps, g, &mut |p| best = best.min(ps.map(g, p))); best
}

/// All symmetries of g. Two renamings that give the same graph differ by a symmetry, so it is enough to compare
/// every renaming that sorts the points by degree with the first one.
pub fn symmetries(ps: &Pairs, g: u64) -> Vec<Vec<usize>> {
    let mut back: Vec<usize> = vec![]; let mut image = 0u64; let mut out = vec![];
    degree_perms(ps, g, &mut |p| {
        if back.is_empty() { back = vec![0; p.len()]; for (a, &x) in p.iter().enumerate() { back[x] = a; } image = ps.map(g, p); }
        if ps.map(g, p) == image { out.push(p.iter().map(|&x| back[x]).collect()); }
    });
    out
}

/// All connected graphs on n points with at most 3n-6 edges, one edge mask for each isomorphism class.
/// With `only_planar` the graphs that are not planar are left out at every step. No planar graph is lost by this,
/// because a connected planar graph with a cycle stays connected and planar when an edge of the cycle is removed.
pub fn connected_graphs(n: usize, only_planar: bool) -> Vec<u64> {
    let ps = Pairs::new(n); let canon = |g: u64| standard_form(&ps, g);
    let maxe = if n >= 3 { 3 * n - 6 } else { 1 };
    let mut trees: HashSet<u64> = HashSet::new(); trees.insert(1 << ps.id[0][1]);
    for t in 2..n { let mut nx = HashSet::new(); for &g in &trees { for a in 0..t { nx.insert(g | 1 << ps.id[a][t]); } } trees = nx; }
    let mut level: HashSet<u64> = trees.into_iter().map(canon).collect();
    let mut all: Vec<u64> = vec![];
    for _e in n - 1..=maxe { let mut v: Vec<u64> = level.iter().copied().filter(|&g| !only_planar || is_planar(g, &ps)).collect(); v.sort(); all.extend(&v);
        let mut nx = HashSet::new(); let mut raw = HashSet::new();
        for g in v { for i in 0..ps.pairs.len() { if g >> i & 1 == 0 && raw.insert(g | 1 << i) { nx.insert(canon(g | 1 << i)); } } } level = nx; }
    all
}

/// Decides planarity by Wagner's theorem: a graph is planar unless repeated contraction of edges leads to a
/// graph that contains all edges of K5 or of K3,3. The graph is given by neighbour masks.
pub fn planar(adj: &[u16], seen: &mut HashSet<Vec<u16>>) -> bool {
    let n = adj.len();
    if n < 5 || !seen.insert(adj.to_vec()) { return true; }
    for s in 0u32..1 << n {
        if s.count_ones() == 5 && (0..n).all(|a| s >> a & 1 == 0 || (s as u16 & !(1 << a)) & !adj[a] == 0) { return false; }
        if s.count_ones() == 3 { let common = (0..n).filter(|a| s >> a & 1 == 1).fold(u16::MAX, |c, a| c & adj[a]) & !(s as u16);
            if common.count_ones() >= 3 { return false; } }
    }
    for a in 0..n { for b in a + 1..n { if adj[a] >> b & 1 == 1 {
        // Contract the edge ab: point b is merged into a and the later points move down by one.
        let mut m = adj.to_vec(); m[a] = (m[a] | m[b]) & !(1 << a | 1 << b);
        for c in 0..n { if c != a && c != b && m[c] >> b & 1 == 1 { m[c] |= 1 << a; } }
        m.remove(b);
        for x in m.iter_mut() { let low = *x & ((1u16 << b) - 1); let high = (*x as u32 >> (b + 1) << b) as u16; *x = low | high; }
        if !planar(&m, seen) { return false; }
    }}}
    true
}
pub fn is_planar(g: u64, ps: &Pairs) -> bool {
    let mut adj = vec![0u16; ps.n];
    for (i, &(a, b)) in ps.pairs.iter().enumerate() { if g >> i & 1 == 1 { adj[a] |= 1 << b; adj[b] |= 1 << a; } }
    planar(&adj, &mut HashSet::new())
}

/// Two graphs H whose cuts are the same sets of edges, after the edges are renamed, lead to the same graphs
/// Gamma, so one of them is enough. Whitney's theorem says that such graphs are linked by two moves: glue two
/// halves that share one point together at other points, or turn over a half that shares two points with the rest.
/// This function joins graphs that are linked by such moves and keeps, from each class, a graph with the most
/// symmetries. If it missed a link, the only harm would be repeated work.
pub fn one_per_cut_space(list: &[u64], ps: &Pairs) -> Vec<u64> {
    use std::collections::HashMap;
    let n = ps.n; let canon = |g: u64| standard_form(ps, g);
    let place: HashMap<u64, usize> = list.iter().enumerate().map(|(i, &g)| (g, i)).collect();
    let mut class: Vec<usize> = (0..list.len()).collect();
    fn root(c: &mut [usize], mut a: usize) -> usize { while c[a] != a { c[a] = c[c[a]]; a = c[a]; } a }
    let mut seen: HashMap<u64, usize> = HashMap::new();
    for (gi, &g) in list.iter().enumerate() {
        let es: Vec<(usize, usize)> = (0..ps.pairs.len()).filter(|i| g >> i & 1 == 1).map(|i| ps.pairs[i]).collect();
        let mut link = |f: &dyn Fn(usize, bool) -> usize, s: usize| {
            // Edges with an end in s belong to the moved half; f gives the new name of an end.
            let mut h = 0u64; for &(a, b) in &es { let moved = s >> a & 1 == 1 || s >> b & 1 == 1; let (x, y) = (f(a, moved), f(b, moved)); h |= 1 << ps.id[x][y]; }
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
    for i in 0..list.len() { let c = root(&mut class, i); let auts = symmetries(ps, list[i]).len();
        let e = best.entry(c).or_insert((auts, i)); if auts > e.0 { *e = (auts, i); } }
    let mut keep: Vec<usize> = best.values().map(|x| x.1).collect(); keep.sort();
    keep.into_iter().map(|i| list[i]).collect()
}
