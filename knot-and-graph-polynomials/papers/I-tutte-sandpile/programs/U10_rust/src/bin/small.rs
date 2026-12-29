//! usage: small <graph6 file> <orbit cap>. Decides reducibility, tests Theorem B on every graph.
use u10::*; use std::sync::{Arc, Mutex, atomic::*};
fn parse(s: &str) -> Graph { let b = s.as_bytes(); let n = (b[0] - 63) as usize; let mut e = vec![]; let mut k = 0; for j in 1..n { for i in 0..j { if (b[1 + k / 6] - 63) >> (5 - k % 6) & 1 == 1 { e.push((i, j)) } k += 1 } } Graph { n, e } }
#[derive(Default)] struct St { cnt: [[u64; 12]; 3], failb: [[u64; 12]; 3], faillv: [[u64; 12]; 3], failc: [[u64; 12]; 3], lvok_bfail: Vec<String>, first: Vec<String>, unknown: Vec<String>, minfail: Vec<(usize, String, bool)> }
fn main() {
    let a: Vec<String> = std::env::args().collect(); let cap: usize = a[2].parse().unwrap();
    // self checks: known graphs and brute force
    let kn = |n: usize| { let mut e = vec![]; for i in 0..n { for j in i + 1..n { e.push((i, j)) } } Graph { n, e } };
    let pet = Graph { n: 10, e: (0..5).flat_map(|i| [(i, (i + 1) % 5), (i, i + 5), (i + 5, (i + 2) % 5 + 5)]).collect() };
    let k33 = Graph { n: 6, e: (0..9).map(|i| (i / 3, 3 + i % 3)).collect() };
    println!("reducible: K4 {:?} K5 {:?} K33 {:?} K6 {:?} Petersen {:?} K7 {:?}", reducible(&kn(4), cap), reducible(&kn(5), cap), reducible(&k33, cap), reducible(&kn(6), cap), reducible(&pet, cap), reducible(&kn(7), cap));
    let mut r = Rng(12345); for t in 0..400 { let n = 2 + r.below(6); let m = r.below(12); let g = Graph { n, e: (0..m).map(|_| (r.below(n), r.below(n))).collect() }; let d = t % 9; assert_eq!(ntable(&g, d), nbrute(&g, d), "{:?}", g) }
    println!("N table agrees with brute force on 400 random multigraphs");
    let txt = std::fs::read_to_string(&a[1]).unwrap(); let ls: Arc<Vec<String>> = Arc::new(txt.lines().map(|x| x.to_string()).collect());
    let nx = Arc::new(AtomicUsize::new(0)); let st = Arc::new(Mutex::new(St::default())); let mut hs = vec![];
    for _ in 0..14 { let (ls, nx, st) = (ls.clone(), nx.clone(), st.clone()); hs.push(std::thread::spawn(move || loop {
        let i = nx.fetch_add(1, Ordering::Relaxed); if i >= ls.len() { return }
        let g = parse(&ls[i]); let v = vals(&g, 2); let b = v.iter().filter(|x| **x > 0).count(); let red = reducible(&g, cap);
        let t = ntable(&g, b); assert_eq!(vp(t[0][0], 2), v.iter().sum::<u32>());
        let fb = thm_b(&t, b); let lv = (0..=b).any(|k| vp(ski(&t, k, 0), 2) < (b - k) as u32); let fc = (0..=b).any(|j| vp(cj(&t, j), 2) < (b - j) as u32);
        let mut s = st.lock().unwrap(); let q = match red { Red::Yes => 0, Red::No => 1, Red::Unknown => 2 };
        s.cnt[q][b] += 1; if fb.is_some() { s.failb[q][b] += 1; s.minfail.push((g.e.len(), ls[i].clone(), red == Red::No)); if q == 0 { s.first.push(format!("REDUCIBLE FAILURE {} b={} {:?}", ls[i], b, fb)) } }
        if lv { s.faillv[q][b] += 1 } if fc { s.failc[q][b] += 1 }
        if fb.is_some() && !lv { s.lvok_bfail.push(format!("{} b={} at {:?} edges {} c_j ok: {}", ls[i], b, fb.unwrap(), g.e.len(), !fc)) }
        if q == 2 { s.unknown.push(ls[i].clone()) }
    })) } for h in hs { h.join().unwrap() }
    let mut s = st.lock().unwrap();
    for (q, nm) in ["reducible", "not reducible", "undecided"].iter().enumerate() { println!("{nm}: by b {:?}\n   Theorem B fails {:?}\n   LV property fails {:?}\n   2^(b-j)|c_j fails {:?}", &s.cnt[q][..9], &s.failb[q][..9], &s.faillv[q][..9], &s.failc[q][..9]) }
    println!("{:?}", s.first); println!("LV property holds but Theorem B fails: {} graphs", s.lvok_bfail.len()); s.lvok_bfail.sort(); for x in s.lvok_bfail.iter().take(12) { println!("   {x}") }
    s.minfail.sort(); println!("failures with fewest edges: {:?}", &s.minfail[..s.minfail.len().min(6)]);
}
