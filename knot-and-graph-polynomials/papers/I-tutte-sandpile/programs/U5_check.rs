// U5: checks of U4-tutte-revised.md. Helper functions copied from the referee's own U2_check.rs.
// U2 hostile referee: independent tests of U1-tutte.md. Own code, exact i128 arithmetic with
// overflow checks. N[c][m] comes from a pass over the edges that keeps the partition of the
// vertices which still have edges to come; Smith forms by integer elimination.
use std::collections::{HashMap,HashSet};
use std::env;
type E=(usize,usize,i64);
const MX:usize=40;
struct Rng(u64);
impl Rng{ fn n(&mut self)->u64{ self.0^=self.0<<13; self.0^=self.0>>7; self.0^=self.0<<17; self.0.wrapping_mul(0x2545F4914F6CDD1D)>>11 }
 fn b(&mut self,k:usize)->usize{ (self.n()%(k as u64)) as usize } }
fn comps(n:usize,e:&[E])->Vec<usize>{ let mut l:Vec<usize>=(0..n).collect(); for &(a,b,_) in e{ let(x,y)=(l[a],l[b]); if x!=y{ let(m,k)=(x.min(y),x.max(y)); for z in l.iter_mut(){ if *z==k{*z=m} } } } l }
fn ncomp(n:usize,e:&[E])->usize{ let l=comps(n,e); (0..n).filter(|&i|l[i]==i).count() }
// N[c][m] for c<=cj, m<=mj (exact values; bigger ones dropped)
fn tutte(n:usize,e0:&[E],cj:usize,mj:usize)->Vec<Vec<i128>>{
 assert!(n<=MX); let k0=ncomp(n,e0);
 let mut e=e0.to_vec(); e.sort_by_key(|&(a,b,_)|(a.max(b),a.min(b)));
 let mut last=vec![usize::MAX;n]; for (i,&(a,b,_)) in e.iter().enumerate(){ last[a]=i; last[b]=i; }
 let w=mj+1; let cl=cj+k0+1;
 let mut key=[255u8;MX]; let mut iso=0; for v in 0..n{ if last[v]==usize::MAX{iso+=1}else{key[v]=v as u8} }
 let mut p=vec![0i128;cl*w]; p[iso*w]=1;
 let mut st:HashMap<[u8;MX],Vec<i128>>=HashMap::new(); st.insert(key,p);
 for (i,&(a,b,wt)) in e.iter().enumerate(){
  let mut nx:HashMap<[u8;MX],Vec<i128>>=HashMap::with_capacity(st.len()*2);
  for (k,p) in st{ for take in 0..2{
   let mut kk=k; let mut q=p.clone();
   if take==1{ for z in q.iter_mut(){*z=z.checked_mul(wt as i128).unwrap()}
    if k[a]==k[b]{ for r in 0..cl{ for m in (0..w).rev(){ q[r*w+m]=if m>0{q[r*w+m-1]}else{0} } } }
    else{ let(x,y)=(k[a].min(k[b]),k[a].max(k[b])); for z in kk[..n].iter_mut(){ if *z==y{*z=x} } } }
   let vs=if a==b{vec![a]}else{vec![a,b]};
   for v in vs{ if last[v]==i{ let l=kk[v]; kk[v]=255;
     let mut f=None; for z in 0..n{ if kk[z]==l{f=Some(z);break} }
     match f{ None=>{ for r in (0..cl).rev(){ for m in 0..w{ q[r*w+m]=if r>0{q[(r-1)*w+m]}else{0} } } }
      Some(g)=>{ for z in 0..n{ if kk[z]==l{kk[z]=g as u8} } } } } }
   if q.iter().all(|&z|z==0){continue}
   let t=nx.entry(kk).or_insert_with(||vec![0;cl*w]); for z in 0..cl*w{ t[z]=t[z].checked_add(q[z]).unwrap() }
  } } st=nx; }
 let mut r=vec![vec![0i128;w];cj+1]; for (_,p) in st{ for c in 0..=cj{ for m in 0..w{ r[c][m]+=p[(c+k0)*w+m] } } } r }
// slow control: all subsets
fn brute(n:usize,e:&[E],cj:usize,mj:usize)->Vec<Vec<i128>>{ let k0=ncomp(n,e); let mut r=vec![vec![0i128;mj+1];cj+1];
 for s in 0u32..1<<e.len(){ let sub:Vec<E>=(0..e.len()).filter(|i|s>>i&1==1).map(|i|e[i]).collect(); let k=ncomp(n,&sub); let c=k-k0; let m=sub.len()+k-n; if c<=cj&&m<=mj{ r[c][m]+=sub.iter().map(|x|x.2 as i128).product::<i128>() } } r }
fn smith(mut a:Vec<Vec<i128>>)->Vec<i128>{ let r=a.len(); let mut d=vec![];
 for s in 0..r{ loop{ let mut best=(0,s,s); for i in s..r{ for j in s..r{ let v=a[i][j].abs(); if v!=0&&(best.0==0||v<best.0){best=(v,i,j)} } }
   if best.0==0{ while d.len()<r{d.push(0)} return d }
   a.swap(s,best.1); for row in a.iter_mut(){row.swap(s,best.2)}
   let pv=a[s][s]; let mut clean=true;
   for i in s+1..r{ let q=a[i][s]/pv; if q!=0{ for j in s..r{ let t=q.checked_mul(a[s][j]).unwrap(); a[i][j]=a[i][j].checked_sub(t).unwrap() } } if a[i][s]!=0{clean=false} }
   for j in s+1..r{ let q=a[s][j]/pv; if q!=0{ for i in s..r{ let t=q.checked_mul(a[i][s]).unwrap(); a[i][j]=a[i][j].checked_sub(t).unwrap() } } if a[s][j]!=0{clean=false} }
   if !clean{continue}
   let mut bad=None; 'o: for i in s+1..r{ for j in s+1..r{ if a[i][j]%pv!=0{bad=Some(i);break 'o} } }
   if let Some(i)=bad{ for j in s..r{ let t=a[i][j]; a[s][j]+=t } continue }
   d.push(pv.abs()); break } } d }
fn group(n:usize,e:&[E])->Vec<i128>{ let l=comps(n,e); let ix:Vec<usize>=(0..n).filter(|&i|l[i]!=i).collect(); let mut pos=vec![usize::MAX;n]; for(i,&v)in ix.iter().enumerate(){pos[v]=i}
 let r=ix.len(); let mut m=vec![vec![0i128;r];r]; for &(a,b,w) in e{ if a==b{continue} let w=w as i128; let(x,y)=(pos[a],pos[b]); if x<r{m[x][x]+=w} if y<r{m[y][y]+=w} if x<r&&y<r{m[x][y]-=w;m[y][x]-=w} } smith(m) }
fn fitt(h:&[i128],k:usize)->i128{ if k>=h.len(){1}else{ h[..h.len()-k].iter().fold(1i128,|a,&b|a.checked_mul(b).unwrap()) } }
fn inside(v:i128,f:i128)->bool{ if f==0{v==0}else{v%f==0} }
fn level(h:&[i128])->usize{ let mut j=0; while fitt(h,2*j)!=1{j+=1} j } // least j with Fitt_2j = Z
fn fails(nn:&[Vec<i128>],h:&[i128])->Vec<(usize,usize)>{ let mut v=vec![]; for c in 0..nn.len(){ for m in 0..nn[c].len(){ if !inside(nn[c][m],fitt(h,2*(c+m))){v.push((c,m))} } } v }
// simple graphs as adjacency masks
type A=Vec<u16>;
fn edges(a:&A)->Vec<(usize,usize)>{ let mut v=vec![]; for i in 0..a.len(){ for j in i+1..a.len(){ if a[i]>>j&1==1{v.push((i,j))} } } v }
fn canon(a:&A)->A{ let n=a.len(); let mut inv:Vec<u64>=a.iter().map(|x|x.count_ones() as u64).collect();
 for _ in 0..3{ inv=(0..n).map(|i|{ let mut s:Vec<u64>=(0..n).filter(|&j|a[i]>>j&1==1).map(|j|inv[j]).collect(); s.sort(); let mut h=inv[i].wrapping_mul(1000003)+7; for x in s{h=(h^x).wrapping_mul(0x100000001b3).rotate_left(9)} h }).collect(); }
 let mut so=inv.clone(); so.sort();
 fn go(a:&A,inv:&[u64],so:&[u64],p:&mut Vec<usize>,cur:&mut Vec<u16>,best:&mut Option<Vec<u16>>){ let n=a.len(); let k=p.len();
  if k==n{ if best.is_none()||*cur<*best.as_ref().unwrap(){*best=Some(cur.clone())} return }
  for v in 0..n{ if p.contains(&v)||inv[v]!=so[k]{continue} let mut row=0u16; for i in 0..k{ if a[v]>>p[i]&1==1{row|=1<<i} }
   if let Some(b)=best{ if cur[..]==b[..k]&&row>b[k]{continue} if cur[..]>b[..k]{return} }
   p.push(v);cur.push(row); go(a,inv,so,p,cur,best); p.pop();cur.pop(); } }
 let mut b=None; go(a,&inv,&so,&mut vec![],&mut vec![],&mut b); let b=b.unwrap(); let mut r=vec![0u16;n]; for i in 0..n{ for j in 0..i{ if b[i]>>j&1==1{r[i]|=1<<j;r[j]|=1<<i} } } r }
fn conn(a:&A)->bool{ let mut s=1u16; loop{ let mut t=s; for i in 0..a.len(){ if s>>i&1==1{t|=a[i]} } if t==s{break} s=t } s.count_ones() as usize==a.len() }
fn contract(a:&A,u:usize,v:usize)->A{ // u<v, merge v into u
 let n=a.len(); let mut b=a.clone(); b[u]|=b[v]; for i in 0..n{ if b[v]>>i&1==1{b[i]|=1<<u} } b[u]&=!(1<<u);
 b.remove(v); let lo=(1u16<<v)-1; for x in b.iter_mut(){ *x=(*x&lo)|((*x>>(v+1))<<v) } b }
// Non-planarity of a connected graph: some sequence of contractions reaches K_5 or a graph on 6 vertices containing K_{3,3}.
fn nonplanar(a:&A,memo:&mut HashMap<A,bool>)->bool{ let n=a.len(); let e=edges(a); if n<5||e.len()<9{return false} if e.len()>3*n-6{return true}
 if let Some(&r)=memo.get(a){return r}
 let mut r=n==6&&k33(a).is_some(); if !r{ for &(u,v) in &e{ if nonplanar(&contract(a,u,v),memo){r=true;break} } } memo.insert(a.clone(),r); r }
fn k33(a:&A)->Option<u16>{ for s in 0u16..64{ if s.count_ones()==3&&s&1==1{ if (0..6).all(|i|{let o=if s>>i&1==1{63&!s}else{s}; a[i]&o==o}){return Some(s)} } } None }
fn reps(nmax:usize)->Vec<Vec<A>>{ let mut v:Vec<Vec<A>>=vec![vec![],vec![vec![0]]]; for n in 2..=nmax{ let mut s=HashSet::new(); for a in &v[n-1]{ for m in 0u16..1<<(n-1){ let mut b=a.clone(); b.push(m); for i in 0..n-1{ if m>>i&1==1{b[i]|=1<<(n-1)} } s.insert(canon(&b)); } } let mut t:Vec<A>=s.into_iter().collect(); t.sort(); v.push(t); } v }
// k>0: k parallel copies; k<0: path with -k edges
fn modify(n:usize,e:&[(usize,usize)],k:&[i64])->(usize,Vec<E>){ let mut n=n; let mut r=vec![]; for(i,&(a,b))in e.iter().enumerate(){ if k[i]>0{ for _ in 0..k[i]{r.push((a,b,1))} }else{ let mut c=a; for _ in 1..-k[i]{ r.push((c,n,1)); c=n; n+=1 } r.push((c,b,1)) } } (n,r) }
fn v3(mut x:i128)->usize{ if x==0{return 999} let mut k=0; while x%3==0{x/=3;k+=1} k }
fn randplane(r:&mut Rng,n:usize)->Vec<(usize,usize)>{ let p:Vec<(i64,i64)>=(0..n).map(|_|(r.b(100000)as i64,r.b(100000)as i64)).collect(); let o=|a:usize,b:usize,c:usize|((p[b].0-p[a].0)*(p[c].1-p[a].1)-(p[b].1-p[a].1)*(p[c].0-p[a].0)).signum();
 let mut c=vec![]; for i in 0..n{for j in i+1..n{c.push((i,j))}} for i in (1..c.len()).rev(){let j=r.b(i+1);c.swap(i,j)} let keep=40+r.b(61); let mut e:Vec<(usize,usize)>=vec![];
 for (a,b) in c{ if e.iter().all(|&(x,y)|{ if x==a||x==b||y==a||y==b{ return true } !(o(a,b,x)*o(a,b,y)<=0&&o(x,y,a)*o(x,y,b)<=0) }) { e.push((a,b)) } } e.retain(|_|r.b(100)<keep); e }

// Faces of a plane straight-line graph: returns the dual (faces, edges in the same order).
// rot[v] lists the half-edges at v in cyclic order; half-edge 2i runs from e[i].0, 2i+1 from e[i].1.
fn dual(e:&[E],rot:&[Vec<usize>])->(usize,Vec<E>){ let m=e.len(); let mut face=vec![usize::MAX;2*m]; let mut f=0;
 let mut nxt=vec![0;2*m]; for r in rot{ for i in 0..r.len(){ nxt[r[i]]=r[(i+1)%r.len()] } }
 for h in 0..2*m{ if face[h]!=usize::MAX{continue} let mut x=h; while face[x]==usize::MAX{ face[x]=f; x=nxt[x^1] } f+=1 }
 (f,(0..m).map(|i|(face[2*i],face[2*i+1],e[i].2)).collect()) }
// random connected plane multigraph with rotation system, grown by moves that keep the Euler characteristic
fn grow(r:&mut Rng,steps:usize)->(Vec<E>,Vec<Vec<usize>>){ let mut e:Vec<E>=vec![]; let mut rot:Vec<Vec<usize>>=vec![vec![]];
 for _ in 0..steps{ let i=e.len(); if r.b(100)<45||i==0{ let v=r.b(rot.len()); let p=r.b(rot[v].len()+1); let n=rot.len(); e.push((v,n,1)); rot[v].insert(p,2*i); rot.push(vec![2*i+1]); }
  else{ // chord inside the face that contains half-edge h (corner before h), ending at another corner of it
   let mut own=vec![0;2*i]; for (v,q) in rot.iter().enumerate(){ for &h in q{own[h]=v} }
   let mut nxt=vec![0;2*i]; for q in &rot{ for k in 0..q.len(){ nxt[q[k]]=q[(k+1)%q.len()] } }
   let h=r.b(2*i); let mut orb=vec![h]; let mut x=nxt[h^1]; while x!=h{orb.push(x); x=nxt[x^1]}
   let g=orb[r.b(orb.len())]; let(a,b)=(own[h],own[g]); e.push((a,b,1));
   let pa=rot[a].iter().position(|&z|z==h).unwrap(); rot[a].insert(pa,2*i); let pb=rot[b].iter().position(|&z|z==g).unwrap(); rot[b].insert(pb,2*i+1); } } (e,rot) }
fn nont(h:&[i128])->Vec<i128>{ h.iter().cloned().filter(|&x|x!=1).collect() }
fn main(){ let a:Vec<String>=env::args().collect(); match a[1].as_str(){
 "dual"=>{ let mut r=Rng(21); for signed in [false,true]{ let(mut t,mut nt,mut sing)=(0,0,0); while t<20000||nt<2000{ let st=6+r.b(9); let(mut e,rot)=grow(&mut r,st); if signed{for x in e.iter_mut(){if r.b(2)==0{x.2=-1}}} let n=rot.len(); let(f,d)=dual(&e,&rot); assert_eq!(n+f,e.len()+2); t+=1;
    let(h,k)=(group(n,&e),group(f,&d)); assert_eq!(nont(&h),nont(&k)); if h.contains(&0){sing+=1} if fitt(&h,2)!=1{nt+=1}
    let j=3; let(p,q)=(tutte(n,&e,j,j),tutte(f,&d,j,j)); let s:i128=e.iter().map(|x|x.2 as i128).product(); for c in 0..=j{for m in 0..=j{ assert_eq!(p[c][m],s*q[m][c]); }}
    for m in 0..=j{ assert!(inside(p[0][m],fitt(&h,2*m))&&inside(p[m][0],fitt(&h,2*m))) } }
   println!("Proposition 6, signed {}: {} plane multigraphs with explicit duals, K(G)=K(G*), N[c,m](G)=prod(w) N[m,c](G*) for c,m<=3, pure cases hold; Fitt_2!=Z in {}, singular in {}",signed,t,nt,sing) }
   // the hypothesis +-1 is needed for this route: with weight 2 the two groups differ
   let e=vec![(0,1,2),(1,2,1),(0,2,1)]; let d=vec![(0,1,2),(0,1,1),(0,1,1)]; println!("triangle with weights 2,1,1: K {:?}; dual with the same weights: {:?}",nont(&group(3,&e)),nont(&group(2,&d))) }
 "zero"=>{ let mut r=Rng(31); let(mut t,mut nt,mut f4,mut z,mut bad)=(0,0,0,0,0); while nt<3000{ t+=1; let st=6+r.b(9); let(mut e,rot)=grow(&mut r,st); let n=rot.len(); for x in e.iter_mut(){ x.2=r.b(13)as i64-6 }
    // the graph is connected with its zero-weight edges; group() uses comps(), which counts them as edges
    let h=group(n,&e); if fitt(&h,2)==1{continue} nt+=1; if fitt(&h,4)!=1{f4+=1} if e.iter().any(|x|x.2==0){z+=1} let j=level(&h).min(5); if !fails(&tutte(n,&e,j,j),&h).is_empty(){bad+=1} } println!("Theorem 1, weights -6..6 with 0: tried {}, Fitt_2!=Z {}, Fitt_4!=Z {}, with a zero weight {}, failures {}",t,nt,f4,z,bad) }
 "recipe"=>{  // Theorem 5: build G' of the proof for every connected non-planar simple graph
   let nm=7; let g=reps(nm); let mut me=HashMap::new(); for n in 5..=nm{ let(mut t,mut ok,mut k5)=(0,0,0); for a in &g[n]{ if !conn(a)||!nonplanar(a,&mut me){continue} t+=1; let e=edges(a);
      // branch sets: label every vertex by contracting edges until K_5 or K_{3,3} is a spanning subgraph
      fn find(a:&A,lab:Vec<usize>,c:Vec<(usize,usize)>,e0:&[(usize,usize)],seen:&mut HashSet<Vec<usize>>)->Option<(Vec<usize>,Vec<(usize,usize)>,A)>{ let n=a.len(); if n<5||!seen.insert(lab.clone()){return None} if n==5&&edges(a).len()==10||n==6&&k33(a).is_some(){return Some((lab,c,a.clone()))} for (u,v) in edges(a){ let &(x,y)=e0.iter().find(|&&(x,y)|(lab[x]==u&&lab[y]==v)||(lab[x]==v&&lab[y]==u)).unwrap(); let l2:Vec<usize>=lab.iter().map(|&z|if z==v{u}else if z>v{z-1}else{z}).collect(); let mut c2=c.clone(); c2.push((x,y)); if let Some(r)=find(&contract(a,u,v),l2,c2,e0,seen){return Some(r)} } None }
      let(lab,c,m)=find(a,(0..n).collect(),vec![],&e,&mut HashSet::new()).unwrap(); let five=m.len()==5; if five{k5+=1}
      let mult=[1,1,-2,2,2,1,2,2,1]; let mut used=HashSet::new(); let s=if five{0}else{k33(&m).unwrap()}; let row:Vec<usize>=(0..6).filter(|&i|s>>i&1==1).collect(); let col:Vec<usize>=(0..6).filter(|&i|s>>i&1==0).collect();
      let ks:Vec<i64>=e.iter().map(|&(x,y)|{ if c.contains(&(x,y)){return -5} let(p,q)=(lab[x].min(lab[y]),lab[x].max(lab[y])); if p==q{return 5} if five{ return if used.insert((p,q)){1}else{5} } let f=|u,v|row.iter().position(|&i|i==u).and_then(|i|col.iter().position(|&j|j==v).map(|j|(i,j))); match f(p,q).or(f(q,p)){ Some((i,j))=>if used.insert((i,j)){mult[3*i+j]}else{5}, None=>5 } }).collect();
      let(nn,ee)=modify(n,&e,&ks); let h=group(nn,&ee); let d=h.iter().filter(|x|*x%5==0).count(); let v=tutte(nn,&ee,0,1)[0][1]; if d==3&&v%5==(if five{2}else{1})&&!inside(v,fitt(&h,2)){ok+=1}else{println!("RECIPE PROBLEM {:?} {:?} {:?} {}",e,ks,h,v)} }
      println!("Theorem 5 recipe, n={}: {} connected non-planar graphs, violation as predicted for {} (via K_5 {}, via K_3,3 {})",n,t,ok,k5,t-k5) }  }
 "five"=>{ let mut r=Rng(41); let mut t=0; let mut d2=0; loop{ t+=1; let st=8+r.b(5); let(e,rot)=grow(&mut r,st); let n=rot.len(); let h=group(n,&e); if h.iter().filter(|x|*x%5==0).count()!=2{continue} d2+=1; let q=tutte(n,&e,1,1); let f=q[1][0]+q[0][1]; if f%5!=0{ println!("planar graph with d=2 at p=5 and f_1 not divisible by 5, after {} graphs ({} with d=2): {:?} K {:?} N10 {} N01 {} f_1 {}",t,d2,e.iter().map(|x|(x.0,x.1)).collect::<Vec<_>>(),nont(&h),q[1][0],q[0][1],f); break } if t>50000000{println!("none in {} graphs, {} with d=2",t,d2);break} } }
 _=>{} } }
