// Referee's exhaustive search for reduced bipartite circle graphs of rank r (written from scratch).
// Usage: r15_enum r nmin nmax mode mindeg threads
// Y = n disjoint chords inside a circle (one system per rotation/reflection class).
// X = a set of disjoint chords outside, each given by the two gaps between ends of Y in which it ends.
// mode 0: NO pruning except hereditary conditions (disjoint, no nested neighbourhoods inside X, rank<=r).
// mode 1: also gives up when a condition (min degree of y, y not dominated by y') cannot be met any more.
// Only |X|>=n is recorded; no upper limit on |X| is assumed.
use std::collections::{HashMap,HashSet};
use std::sync::{Mutex,atomic::{AtomicUsize,Ordering}};
type B=[u64;10];
fn matchings(n:usize)->Vec<Vec<usize>>{ // all noncrossing matchings of 2n points, one per dihedral class
  fn rec(lo:usize,hi:usize,m:&mut Vec<usize>,todo:&mut Vec<(usize,usize)>,out:&mut dyn FnMut(&Vec<usize>)){
    if lo>=hi { if let Some((a,b))=todo.pop(){ rec(a,b,m,todo,out); todo.push((a,b)); } else {out(m);} return; }
    let mut j=lo+1; while j<hi { m[lo]=j;m[j]=lo; todo.push((j+1,hi)); rec(lo+1,j,m,todo,out); todo.pop(); j+=2; }
  }
  let mut res=vec![]; let l=2*n; let mut m=vec![0;l];
  rec(0,l,&mut m,&mut vec![],&mut |m|{
    // offsets word; minimal under rotations and reflections
    let w:Vec<usize>=(0..l).map(|i|(m[i]+l-i)%l).collect();
    let refl:Vec<usize>=(0..l).map(|i|{let k=l-1-i;(k+l-m[k])%l}).collect();
    for s in 0..l { for v in [&w,&refl]{ let mut c=std::cmp::Ordering::Equal;
      for i in 0..l { c=v[(i+s)%l].cmp(&w[i]); if c!=std::cmp::Ordering::Equal{break;} }
      if c==std::cmp::Ordering::Less {return;} } }
    res.push(m.clone()); });
  res }
fn rank(rows:&[u32])->usize{ let mut b:Vec<u32>=vec![]; for &r in rows{let mut v=r; for &x in &b{ if v^x<v {v^=x;} } if v!=0{b.push(v);} } b.len() }
fn f(rows:&[u32],all:u32)->i64{ // f = sum over sets F of Y meeting every row of (-1)^|F|, by branching on Y
  if rows.is_empty(){ return if all==0 {1} else {0}; }
  let mut best=rows[0]; for &r in rows{ if r.count_ones()<best.count_ones(){best=r;} }
  if best==0 {return 0;}
  let y=best&best.wrapping_neg();
  // y not chosen: remove column; y chosen: remove rows containing y, factor -1
  let a:Vec<u32>=rows.iter().map(|r|r&!y).collect(); let c:Vec<u32>=rows.iter().cloned().filter(|r|r&y==0).collect();
  f(&a,all&!y)-f(&c,all&!y) }
fn mix(mut x:u64)->u64{x^=x>>33;x=x.wrapping_mul(0xff51afd7ed558ccd);x^=x>>33;x=x.wrapping_mul(0xc4ceb9fe1a85ec53);x^(x>>33)}
fn hash(rows:&[u32],n:usize)->u64{ let m=rows.len(); let t=m+n; let mut adj=vec![vec![];t];
  for i in 0..m{for j in 0..n{ if rows[i]>>j&1==1{adj[i].push(m+j);adj[m+j].push(i);} }}
  let refine=|c0:Vec<u64>|->Vec<u64>{let mut c=c0; for _ in 0..8{ c=(0..t).map(|v|{let s=adj[v].iter().fold(0u64,|a,&u|a.wrapping_add(mix(c[u].wrapping_mul(3).wrapping_add(1))));mix(c[v].wrapping_mul(5).wrapping_add(mix(s)))}).collect();} c};
  let base=refine(vec![7;t]); let mut tot=0u64;
  for v in 0..t{ let mut c=base.clone(); c[v]^=0x9e3779b97f4a7c15; let c=refine(c); let s=c.iter().fold(0u64,|a,&x|a.wrapping_add(mix(x^0xabcdef))); tot=tot.wrapping_add(mix(s^base[v])); }
  tot }
struct Ctx{r:usize,n:usize,mode:u8,mindeg:u32,cand:Vec<u32>,conf:Vec<B>,all:u32,inc:Vec<B>, wit:Vec<Vec<B>>}
#[derive(Default)]struct Out{nodes:u64,sets:u64,maxf:i64,maxx:usize,byx:HashMap<usize,(u64,i64)>,iso:HashSet<(u64,i64)>,top:HashSet<u64>}
fn pc(b:&B)->u32{b.iter().map(|x|x.count_ones()).sum()}
fn and(a:&B,b:&B)->B{let mut c=*a;for i in 0..10{c[i]&=b[i];}c}
fn first(b:&B)->Option<usize>{for i in 0..10{if b[i]!=0{return Some(i*64+b[i].trailing_zeros() as usize);}}None}
fn record(c:&Ctx,s:&Vec<u32>,o:&mut Out){
  if s.len()<c.n||rank(s)!=c.r{return;}
  for a in 0..c.n{ let mut k=c.all; let mut d=0; for &x in s{ if x>>a&1==1{k&=x;d+=1;} } if d<c.mindeg||k!=1<<a{return;} }
  if s.iter().any(|x|x.count_ones()<c.mindeg){return;}
  let v=f(s,c.all).abs(); o.sets+=1; o.maxx=o.maxx.max(s.len()); let e=o.byx.entry(s.len()).or_insert((0,0)); e.0+=1; e.1=e.1.max(v);
  let h=hash(s,c.n); if c.r<=7 {o.iso.insert((h,v));} if v>o.maxf{o.maxf=v;o.top.clear();} if v==o.maxf{o.top.insert(h);} }
fn go0(c:&Ctx,s:&mut Vec<u32>,mut r:B,o:&mut Out){ o.nodes+=1; record(c,s,o);
  while let Some(i)=first(&r){ r[i/64]&=!(1<<(i%64)); s.push(c.cand[i]); if rank(s)<=c.r { let mut q=r; for k in 0..10{q[k]&=!c.conf[i][k];} go0(c,s,q,o);} s.pop(); } }
fn go1(c:&Ctx,s:&mut Vec<u32>,mut r:B,o:&mut Out){
  loop{ o.nodes+=1;
    // rank filter
    let mut b:Vec<u32>=vec![]; for &x in s.iter(){let mut v=x;for &y in &b{if v^y<v{v^=y;}} if v!=0{b.push(v);}}
    if b.len()>=c.r { for i in 0..c.cand.len(){ if r[i/64]>>(i%64)&1==1 {let mut v=c.cand[i];for &y in &b{if v^y<v{v^=y;}} if v!=0{r[i/64]&=!(1<<(i%64));}}}}
    if s.len()+(pc(&r) as usize)<c.n{return;}
    let mut best=u32::MAX; let mut fam=[0u64;10];
    for a in 0..c.n{ let mut k=c.all; let mut d=0; for &x in s.iter(){ if x>>a&1==1{k&=x;d+=1;} }
      if d<c.mindeg{let q=and(&r,&c.inc[a]);let m=pc(&q); if m+d<c.mindeg{return;} if m<best{best=m;fam=q;}}
      let mut z=k&!(1<<a); while z!=0{let e=z.trailing_zeros() as usize; z&=z-1; let q=and(&r,&c.wit[a][e]); let m=pc(&q); if m==0{return;} if m<best{best=m;fam=q;}} }
    if best==u32::MAX { record(c,s,o); fam=r; }
    let i=match first(&fam){Some(i)=>i,None=>return};
    r[i/64]&=!(1<<(i%64)); let mut q=r; for k in 0..10{q[k]&=!c.conf[i][k];}
    s.push(c.cand[i]); go1b(c,s,q,o); s.pop();
    // continue with i excluded; avoid recording s twice
    if best==u32::MAX { // remaining sets contain at least one further element
      while let Some(i)=first(&r){ r[i/64]&=!(1<<(i%64)); let mut q=r; for k in 0..10{q[k]&=!c.conf[i][k];} s.push(c.cand[i]); go1b(c,s,q,o); s.pop(); } return; }
  } }
fn go1b(c:&Ctx,s:&mut Vec<u32>,r:B,o:&mut Out){ if rank(s)<=c.r{go1(c,s,r,o);} }
fn main(){ let a:Vec<usize>=std::env::args().skip(1).map(|x|x.parse().unwrap()).collect(); let (r,n0,n1,mode,md,th)=(a[0],a[1],a[2],a[3],a[4],a[5]);
  let mut alliso=HashSet::new(); let mut best=0;
  for n in n0..=n1{ let t0=std::time::Instant::now(); let ys=matchings(n); let next=AtomicUsize::new(0); let tot=Mutex::new(Out::default());
    std::thread::scope(|sc|{for _ in 0..th{sc.spawn(||{ let mut o=Out::default(); loop{ let k=next.fetch_add(1,Ordering::Relaxed); if k>=ys.len(){break;}
      let m=&ys[k]; let l=2*n; let mut id=vec![0;l]; let mut q=0; for i in 0..l{if m[i]>i{id[i]=q;id[m[i]]=q;q+=1;}}
      // gap g lies between point g-1 and point g ; chord from gap g to gap h>g separates points g..h-1
      let mut cand=vec![];let mut gp=vec![]; for g in 0..l{let mut w=0u32; for h in g+1..l{ w^=1<<id[h-1]; if w.count_ones()>=md as u32{cand.push(w);gp.push((g,h));} }}
      assert!(cand.len()<=640); let z=cand.len(); let mut conf=vec![[0u64;10];z];
      for i in 0..z{for j in 0..z{ let (p,q)=gp[i];let (u,v)=gp[j]; let cross=(p<u&&u<q&&q<v)||(u<p&&p<v&&v<q); let nest=cand[i]&cand[j]==cand[i]||cand[i]&cand[j]==cand[j]; if cross||nest{conf[i][j/64]|=1<<(j%64);} }}
      let mut inc=vec![[0u64;10];n]; let mut wit=vec![vec![[0u64;10];n];n]; for i in 0..z{for y in 0..n{ if cand[i]>>y&1==1{ inc[y][i/64]|=1<<(i%64); for e in 0..n{ if cand[i]>>e&1==0{wit[y][e][i/64]|=1<<(i%64);} } }}}
      let c=Ctx{r,n,mode:mode as u8,mindeg:md as u32,cand,conf,all:((1u64<<n)-1) as u32,inc,wit}; let mut full=[0u64;10]; for i in 0..z{full[i/64]|=1<<(i%64);}
      if c.mode==0{go0(&c,&mut vec![],full,&mut o);}else{go1(&c,&mut vec![],full,&mut o);} }
      let mut t=tot.lock().unwrap(); t.nodes+=o.nodes;t.sets+=o.sets;t.maxx=t.maxx.max(o.maxx); for (k,v) in o.byx{let e=t.byx.entry(k).or_insert((0,0));e.0+=v.0;e.1=e.1.max(v.1);} t.iso.extend(o.iso);
      if o.maxf>t.maxf{t.maxf=o.maxf;t.top=o.top;}else if o.maxf==t.maxf{t.top.extend(o.top);} });}});
    let t=tot.into_inner().unwrap(); let mut b:Vec<_>=t.byx.iter().collect(); b.sort();
    println!("r={} n={} mode={} mindeg={} Ysystems={} nodes={} sets={} iso={} max|f|={} graphs_at_max={} max|X|={} by|X|(sets,max)={:?} t={:.1}s",r,n,mode,md,ys.len(),t.nodes,t.sets,t.iso.len(),t.maxf,t.top.len(),t.maxx,b,t0.elapsed().as_secs_f32());
    alliso.extend(t.iso); best=best.max(t.maxf); }
  let mut hh=std::collections::BTreeMap::new(); for (_,v) in &alliso{*hh.entry(*v).or_insert(0)+=1;} println!("TOTAL r={} different graphs={} max={} by value {:?}",r,alliso.len(),best,hh); }
