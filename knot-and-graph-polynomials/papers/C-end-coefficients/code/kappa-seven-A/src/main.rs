// Used for: Proposition prop:values, rank 7, program A.
// Build and run: cargo build --release --offline; ./target/release/kappa7 7 0 end 1 OUT.
//! Exhaustive computation of kappa(r): the largest |f| over bipartite circle graphs whose adjacency matrix has
//! rank at most 2r over the field with two elements. The search is cut into numbered parts, so that many
//! single-threaded processes on several computers can share it. README.md explains the use, and REPORT.md
//! explains why each short cut is correct.
//!
//! kappa7 RANK FIRST LAST STEP OUTFILE     search the parts FIRST, FIRST+STEP, ... up to LAST
//!                                         (LAST may be the word "end", the last part there is)
//! kappa7 count RANK                       print the number of parts
//! kappa7 list RANK [all]                  recompute the list of graphs H (data/graphs_RANK.txt)
//! kappa7 plain RANK SMALLEST_F            the search of T3d-second-program without the short cuts, as a check
mod circle; mod graphs; mod search;
use std::io::{Read, Seek, SeekFrom, Write};

/// kappa(0) to kappa(6), known from two independent programs.
const KNOWN: [i64; 7] = [1, 1, 2, 3, 5, 8, 13];
/// The graphs H for each rank from 3 to 7, as printed by `kappa7 list RANK`.
const LISTS: [&str; 5] = [include_str!("../data/graphs_3.txt"), include_str!("../data/graphs_4.txt"), include_str!("../data/graphs_5.txt"),
    include_str!("../data/graphs_6.txt"), include_str!("../data/graphs_7.txt")];

/// A part is one graph H (orbit None), or one graph H with the choice of the first cut (orbit Some).
/// Graphs with few edges take the longest, so only those are divided further.
fn parts(r: usize) -> Vec<(u32, Option<usize>)> {
    let ps = graphs::Pairs::new(r + 1); let perms = graphs::all_perms(r + 1); let mut out = vec![];
    for g in LISTS[r - 3].lines().map(|l| l.parse::<u32>().unwrap()) {
        if g.count_ones() as usize <= r + 3 { for k in 0..search::first_cuts(g, &ps, &perms).len() { out.push((g, Some(k))); } } else { out.push((g, None)); }
    }
    out
}

/// Reads the numbers of the parts that OUTFILE already holds. A line counts only if it ends with the word "end".
/// A last line that was cut off when the process was killed is removed from the file.
fn finished(path: &str, r: usize) -> (std::fs::File, std::collections::HashSet<usize>) {
    let mut file = std::fs::OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path).expect("cannot open the output file");
    let mut text = String::new(); file.read_to_string(&mut text).expect("cannot read the output file");
    let whole = text.rfind('\n').map_or(0, |i| i + 1);
    file.set_len(whole as u64).unwrap(); file.seek(SeekFrom::Start(whole as u64)).unwrap();
    let mut done = std::collections::HashSet::new();
    for l in text[..whole].lines() {
        let w: Vec<&str> = l.split(' ').collect();
        assert!(w[0] == format!("rank{r}") && w[w.len() - 1] == "end", "the output file holds a line that is not from this search: {l}");
        done.insert(w[1].parse().unwrap());
    }
    (file, done)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let usage = "usage: kappa7 RANK FIRST LAST STEP OUTFILE | kappa7 count RANK | kappa7 list RANK [all] | kappa7 plain RANK SMALLEST_F";
    if a.len() < 3 { eprintln!("{usage}"); std::process::exit(2); }
    let command = a[1].as_str(); let word = matches!(command, "count" | "list" | "plain");
    if !word && a.len() != 6 { eprintln!("{usage}"); std::process::exit(2); }
    let r: usize = if word { &a[2] } else { &a[1] }.parse().expect("RANK must be a number");
    assert!((3..=7).contains(&r), "RANK must be from 3 to 7");
    let ps = graphs::Pairs::new(r + 1);
    if command == "count" { println!("{}", parts(r).len()); return; }
    if command == "list" {
        let mut l: Vec<u32> = graphs::connected_graphs(r + 1).into_iter().filter(|&g| graphs::is_planar(g, &ps)).collect();
        eprintln!("{} connected planar graphs", l.len());
        if a.get(3).is_none() { l = graphs::one_per_cut_space(&l, &ps); eprintln!("{} different cut spaces", l.len()); }
        for g in l { println!("{g}"); }
        return;
    }
    let perms = graphs::all_perms(r + 1); let table = circle::table_of_four();
    if command == "plain" {
        let thr: i64 = a[3].parse().unwrap(); let mut nodes = 0; let mut hist = vec![0u64; 64];
        for g in graphs::connected_graphs(r + 1) {
            let mut s = search::Search::new(g, &ps, &perms, thr, false, &table);
            for k in 0..s.first.len() { s.run_first(k); }
            for l in &s.out { println!("{l}"); }
            nodes += s.st.nodes; for (h, v) in hist.iter_mut().zip(&s.hist) { *h += v; }
        }
        println!("# rank {r}: nodes {nodes}");
        println!("# distribution of |f| over sets with at least |H| cuts: {:?}", hist.iter().enumerate().filter(|p| *p.1 > 0).collect::<Vec<_>>());
        return;
    }
    let number = |i: usize| a[i].parse::<usize>().expect("FIRST, LAST and STEP must be numbers");
    let (first, last, step) = (number(2), if a[3] == "end" { usize::MAX } else { number(3) }, number(4)); assert!(step > 0);
    let (mut file, done) = finished(&a[5], r);
    let parts = parts(r); let mut current: Option<(u32, search::Search)> = None;
    let mine: Vec<usize> = (first..parts.len()).step_by(step).filter(|&p| p <= last).collect();
    let todo: Vec<usize> = mine.iter().copied().filter(|p| !done.contains(p)).collect();
    eprintln!("rank {r}: {} parts in this process, {} already finished", mine.len(), mine.len() - todo.len());
    let t0 = search::cpu_seconds();
    for p in todo {
        let (g, orbit) = parts[p];
        // The tables of one graph H are kept while the parts belong to the same H.
        if current.as_ref().map_or(true, |c| c.0 != g) { current = Some((g, search::Search::new(g, &ps, &perms, KNOWN[r - 1] + 1, true, &table))); }
        let s = &mut current.as_mut().unwrap().1; s.reset(); let t = search::cpu_seconds();
        match orbit { Some(k) => s.run_first(k), None => for k in 0..s.first.len() { s.run_first(k); } }
        let mut line = format!("rank{r} {p} cases {} largest {} seconds {:.3} graphs {}", s.st.nodes, s.largest(), search::cpu_seconds() - t, s.out.len());
        for l in &s.out { line += " | "; line += l; }
        line += " end\n";
        // One write for the whole line, straight to the file, so a killed process loses only the part in progress.
        file.write_all(line.as_bytes()).expect("cannot write to the output file");
    }
    eprintln!("rank {r}: all parts of this process are finished, {:.1} s of processor time", search::cpu_seconds() - t0);
}
