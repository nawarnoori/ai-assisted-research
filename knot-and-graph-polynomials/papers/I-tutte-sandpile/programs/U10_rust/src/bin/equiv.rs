//! usage: equiv <graph6 file> | equiv walk <steps> <chains> <max edges> <seed>
//! For arbitrary graphs: does the LV property already force Theorem B's conditions, graph by graph?
use u10::*; use std::sync::{Arc, Mutex, atomic::*}; use std::collections::{HashSet, HashMap, hash_map::DefaultHasher}; use std::hash::{Hash, Hasher};
fn parse(s: &str) -> Graph { let b = s.as_bytes(); let n = (b[0] - 63) as usize; let mut e = vec![]; let mut k = 0; for j in 1..n { for i in 0..j { if (b[1 + k / 6] - 63) >> (5 - k % 6) & 1 == 1 { e.push((i, j)) } k += 1 } } Graph { n, e } }
#[derive(Default)] struct St { seen: HashSet<u64>, tab: HashMap<(usize, bool, bool, bool), u64>, ex: Vec<(usize, String)>, order: u64 }
fn test(g: &Graph, st: &Mutex<St>) { let v = vals(g, 2); let b = v.iter().filter(|x| **x > 0).count(); if b < 3 { return }
    let t = ntable(g, b); let mut h = DefaultHasher::new(); (&t, g.n, g.e.len()).hash(&mut h); let h = h.finish(); if !st.lock().unwrap().seen.insert(h) { return }
    // the order of R_G in the filtration, on its own, on the diagonal, and on the curve xy=1
    let mut ob = 99i64; let mut ol = 99i64; let mut oc = 99i64;
    for k in 0..=b { for i in 0..=k { let x = vp(ski(&t, k, i), 2) as i64 + (k + i) as i64; ob = ob.min(x); if i == 0 { ol = ol.min(x) } } oc = oc.min(vp(cj(&t, k), 2) as i64 + k as i64) }
    let (ob, ol, oc) = (ob.min(b as i64), ol.min(b as i64), oc.min(b as i64));
    let mut s = st.lock().unwrap(); *s.tab.entry((b, ob < b as i64, ol < b as i64, oc < b as i64)).or_insert(0) += 1; if ob != ol { s.order += 1 }
    if ob < b as i64 && ol == b as i64 { s.ex.push((g.e.len(), format!("b={b} order {ob}, diagonal {ol}, curve {oc}: first failure {:?} {:?}", thm_b(&t, b), g))) } }
fn main() { let a: Vec<String> = std::env::args().collect(); let st = Arc::new(Mutex::new(St::default())); let nx = Arc::new(AtomicUsize::new(0)); let mut hs = vec![];
    let walk = a[1] == "walk"; let ls: Arc<Vec<String>> = Arc::new(if walk { vec![] } else { std::fs::read_to_string(&a[1]).unwrap().lines().map(|x| x.to_string()).collect() });
    let p: Vec<usize> = if walk { a[2..].iter().map(|x| x.parse().unwrap()).collect() } else { vec![] };
    for _ in 0..14 { let (st, nx, ls, p) = (st.clone(), nx.clone(), ls.clone(), p.clone()); hs.push(std::thread::spawn(move || loop { let c = nx.fetch_add(1, Ordering::Relaxed);
        if !walk { if c >= ls.len() { return } test(&parse(&ls[c]), &st); continue }
        if c >= p[1] { return } let mut r = Rng(p[3] as u64 * 7919 + 13 * c as u64 + 5); for _ in 0..20 { r.next(); } let n = 6 + r.below(7); let multi = c % 2 == 1;
        let mut g = Graph { n, e: (1..n).map(|i| (r.below(i), i)).collect() }; let mut sc = 0.0; let lim = (n + 5 + r.below(p[2] - n - 5 + 1)).min(if multi { 99 } else { n * (n - 1) / 2 });
        for _ in 0..p[0] { let mut q = g.clone(); for _ in 0..1 + r.below(3) { let (x, y) = (r.below(n), r.below(n)); if x == y { continue } let f = q.e.iter().position(|&z| z == (x, y) || z == (y, x)); match f { Some(i) if !multi || r.below(2) == 0 => { q.e.swap_remove(i); } _ => q.e.push((x, y)) } }
            if q.e.len() > lim || components(&q) != 1 { continue } let s2 = vals(&q, 2).iter().filter(|x| **x > 0).count() as f64 * 2.0 + 0.15 * q.e.len() as f64;
            if s2 >= sc || r.unit() < ((s2 - sc) / 0.8).exp() { g = q; sc = s2; test(&g, &st) } } })) } for h in hs { h.join().unwrap() }
    let mut s = st.lock().unwrap(); println!("distinct cases with b>=3: {}; orders of R_G and of its diagonal differ (both cut at b): {}", s.seen.len(), s.order); let mut t: Vec<_> = s.tab.iter().collect(); t.sort(); for (k, v) in t { println!("b={} TheoremB-fails={} LV-fails={} curve-fails={}: {}", k.0, k.1, k.2, k.3, v) }
    println!("LV holds, Theorem B fails: {}", s.ex.len()); s.ex.sort(); for x in s.ex.iter().take(4) { println!("  {} edges: {}", x.0, x.1) } }
