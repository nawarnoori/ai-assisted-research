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
fn main(){ let a:Vec<String>=env::args().collect(); let arg=|i:usize,d:usize|a.get(i).and_then(|x|x.parse().ok()).unwrap_or(d);
 match a[1].as_str(){
 "self"=>{ let mut r=Rng(99); let mut k=0; for _ in 0..400{ let n=2+r.b(6); let m=1+r.b(11); let e:Vec<E>=(0..m).map(|_|(r.b(n),r.b(n),r.b(7)as i64-3)).collect(); assert_eq!(tutte(n,&e,3,4),brute(n,&e,3,4)); 
    // Kirchhoff: N[0][0] = |K| up to sign
    let h=group(n,&e); assert_eq!(tutte(n,&e,0,0)[0][0].abs(),fitt(&h,0)); k+=1 } println!("self test: {} graphs, edge pass = subset enumeration, and |N[0][0]| = product of invariant factors",k);
   let g=reps(7); let mut me=HashMap::new(); for n in 1..=7{ println!("n={} graphs {} connected {} connected planar {}",n,g[n].len(),g[n].iter().filter(|a|conn(a)).count(),g[n].iter().filter(|a|conn(a)&&!nonplanar(a,&mut me)).count()) } }
 "exh"=>{ let nm=arg(2,8); let g=reps(nm); let mut me=HashMap::new(); for n in 1..=nm{ let(mut t,mut f2,mut f4,mut bad)=(0,0,0,0); for a in &g[n]{ if !conn(a)||nonplanar(a,&mut me){continue} t+=1; let e:Vec<E>=edges(a).iter().map(|x|(x.0,x.1,1)).collect(); let h=group(n,&e); if fitt(&h,2)!=1{f2+=1} if fitt(&h,4)!=1{f4+=1} let j=level(&h); let nn=tutte(n,&e,j,j); let f=fails(&nn,&h); if !f.is_empty(){bad+=1; println!("FAIL {:?} {:?} {:?}",e,h,f)} } println!("simple connected planar n={}: {} graphs, Fitt_2!=Z {}, Fitt_4!=Z {}, failures {}",n,t,f2,f4,bad) } }
 "exhmod"=>{ // every sign pattern (n<=6) and every choice of 1,2,3 parallel edges or a 2-path (n<=5)
   let g=reps(6); let mut me=HashMap::new(); for signed in [true,false]{ for n in 3..=(if signed{6}else{5}){ let(mut t,mut f2,mut f4,mut bad)=(0u64,0u64,0u64,0u64); for a in &g[n]{ if !conn(a)||nonplanar(a,&mut me){continue} let e=edges(a); let q:usize=if signed{2}else{4}; let tot=q.pow(e.len() as u32); for z in 0..tot{ let mut y=z; let mut ks=vec![]; for _ in 0..e.len(){ ks.push(if signed{[1,-1][y%q]}else{[1,2,3,-2][y%q]}); y/=q }
      let(nn,ee)=if signed{(n,e.iter().zip(&ks).map(|(x,&s)|(x.0,x.1,s)).collect())}else{modify(n,&e,&ks)}; t+=1; let h=group(nn,&ee); if fitt(&h,2)==1{continue} f2+=1; if fitt(&h,4)!=1{f4+=1} let j=level(&h).min(6); let f=fails(&tutte(nn,&ee,j,j),&h); if !f.is_empty(){bad+=1; if bad<5{println!("FAIL {:?} {:?} {:?}",ee,h,f)}} } } println!("{} n={}: {} graphs, Fitt_2!=Z {}, Fitt_4!=Z {}, failures {}",if signed{"all signs"}else{"all multiplicities 1,2,3 or 2-path"},n,t,f2,f4,bad) } } }
 "rand"=>{ let want=arg(2,3000); let mut r=Rng(arg(3,7) as u64); for mode in 0..4{ let nm=["unsigned","signed","weights prime to 5, 5-local","any weights -6..6 except 0"][mode]; let(mut tried,mut f2,mut f4,mut bad,mut disc,mut lp,mut br,mut b16,mut b17,mut t3)=(0u64,0,0,0,0,0,0,0,0,0); while f2<want{ tried+=1; let n=4+r.b(6); let s=randplane(&mut r,n); let ks:Vec<i64>=s.iter().map(|_|[1,1,1,2,3,-2,-3,2][r.b(8)]).collect(); let(mut nn,mut e)=modify(n,&s,&ks); if nn>16{continue}
      if r.b(3)==0{ let v=r.b(nn); e.push((v,v,1)); } if r.b(3)==0{ let v=r.b(nn); e.push((v,nn,1)); nn+=1; }
      if mode==1{ for x in e.iter_mut(){ if r.b(2)==0{x.2=-1} } } if mode==2{ for x in e.iter_mut(){ x.2=[1,2,3,4,6,7,8,9,-1,-2][r.b(10)] } }
      if mode==3{ for x in e.iter_mut(){ x.2=[-6,-5,-4,-3,-2,-1,1,2,3,4,5,6][r.b(12)] } }
      let h=group(nn,&e); let loc=|f:i128|{ if mode!=2{f}else if f==0{0}else{let mut y=1;let mut g=f;while g%5==0{g/=5;y*=5}y} }; if loc(fitt(&h,2))==1{continue} f2+=1; if loc(fitt(&h,4))!=1{f4+=1}
      let k0=ncomp(nn,&e); if k0>1{disc+=1} if e.iter().any(|x|x.0==x.1){lp+=1} if (0..e.len()).any(|i|{let mut q=e.clone();q.remove(i);ncomp(nn,&q)>k0}){br+=1}
      let j=level(&h).min(5); let t=tutte(nn,&e,j,j); let mut ok=true; for c in 0..=j{for m in 0..=j{ if !inside(t[c][m],loc(fitt(&h,2*(c+m)))){ok=false} }} if !ok{bad+=1; if bad<4{println!("FAIL {} {:?} {:?}",nm,e,h)}}
      if mode==0{ let d=h.iter().filter(|x|*x%3==0).count(); if d>=2{ t3+=1; let jj=d.min(5); let t=tutte(nn,&e,jj,jj); let fd=d.min((d+1)/2+2);
        for j in 0..=jj{ let mut cj=0i128; for c in 0..=j{ for m in 0..=j-c{ // (-X)^c X^m (1-X)^-m, coefficient of X^j
            let k=j-c-m; let co:i128=if m==0{ if k==0{1}else{0} }else{ let mut b=1i128; for i in 0..k{ b=b*(m+i) as i128/(i+1) as i128 } b }; cj+=if c%2==0{1}else{-1}*co*t[c][m] } }
          if 2*v3(cj)+j<fd{b16+=1} if j==0&&v3(cj)<d||j>=1&&2*j<=d&&v3(cj)<d-2*j+1{b17+=1} } } } }
     println!("random planar {}: tried {}, with Fitt_2!=Z {}, Fitt_4!=Z {}, disconnected {}, with loops {}, with bridges {}, failures {}",nm,tried,f2,f4,disc,lp,br,bad); if mode==0{println!("  prime 3 bounds: {} graphs with d>=2, failures of 1.6 form {}, of 1.7 form {}",t3,b16,b17)} } }
 "thm3"=>{ let want=arg(2,3000); let mut r=Rng(5); let mut me=HashMap::new(); let(mut tr,mut f2,mut f4,mut bad,mut cy)=(0u64,0,0,0,0); while f2<want{ tr+=1; let n=5+r.b(4); let mut ad=vec![0u16;n]; for i in 0..n{for j in 0..i{ if r.b(100)<65{ad[i]|=1<<j;ad[j]|=1<<i} }} if !conn(&ad)||!nonplanar(&ad,&mut me){continue} let e:Vec<E>=edges(&ad).iter().map(|x|(x.0,x.1,r.b(13)as i64-6)).collect(); if ncomp(n,&e)>1{continue} let h=group(n,&e); if fitt(&h,2)==1{continue} f2+=1; if fitt(&h,4)!=1{f4+=1} let t=tutte(n,&e,n-1,1); if (0..n).any(|c|!inside(t[c][0],fitt(&h,2*c))){bad+=1} if !inside(t[0][1],fitt(&h,2)){cy+=1} } println!("Theorem 3, non-planar, weights -6..6: tried {}, Fitt_2!=Z {}, Fitt_4!=Z {}, failures {}; the same graphs violating N[0,1] in Fitt_2: {}",tr,f2,f4,bad,cy) }
 "thm4"=>{ for p in [5usize,7,11]{ let mut e=vec![]; for i in 0..p{for j in 0..i{e.push((i,j,1))}} let h=group(p,&e); let t=tutte(p,&e,1,1); println!("K_{}: K {:?} N[0,1]={} mod p {} (claimed {}), c_1 mod p {}",p,h,t[0][1],t[0][1]%p as i128,(p-1)/2,(t[0][1]-t[1][0]).rem_euclid(p as i128)) } }
 "x"=>{ let e:Vec<(usize,usize)>=(0..3).flat_map(|i|(3..6).map(move|j|(i,j))).collect(); let(n,g)=modify(6,&e,&[1,-2,1,2,1,2,2,1,-3]); println!("X: n {} edges {} K {:?} N {:?}",n,g.len(),group(n,&g),tutte(n,&g,1,1)) }
 "recipe"=>{ // Theorem 5: build G' of the proof for every connected non-planar simple graph
   let nm=arg(2,7); let g=reps(nm); let mut me=HashMap::new(); for n in 5..=nm{ let(mut t,mut ok,mut k5)=(0,0,0); for a in &g[n]{ if !conn(a)||!nonplanar(a,&mut me){continue} t+=1; let e=edges(a);
      // branch sets: label every vertex by contracting edges until K_5 or K_{3,3} is a spanning subgraph
      fn find(a:&A,lab:Vec<usize>,c:Vec<(usize,usize)>,e0:&[(usize,usize)],seen:&mut HashSet<Vec<usize>>)->Option<(Vec<usize>,Vec<(usize,usize)>,A)>{ let n=a.len(); if n<5||!seen.insert(lab.clone()){return None} if n==5&&edges(a).len()==10||n==6&&k33(a).is_some(){return Some((lab,c,a.clone()))} for (u,v) in edges(a){ let &(x,y)=e0.iter().find(|&&(x,y)|(lab[x]==u&&lab[y]==v)||(lab[x]==v&&lab[y]==u)).unwrap(); let l2:Vec<usize>=lab.iter().map(|&z|if z==v{u}else if z>v{z-1}else{z}).collect(); let mut c2=c.clone(); c2.push((x,y)); if let Some(r)=find(&contract(a,u,v),l2,c2,e0,seen){return Some(r)} } None }
      let(lab,c,m)=find(a,(0..n).collect(),vec![],&e,&mut HashSet::new()).unwrap(); let five=m.len()==5; if five{k5+=1}
      let mult=[1,-2,1,2,1,2,2,1,-3]; let mut used=HashSet::new(); let s=if five{0}else{k33(&m).unwrap()}; let row:Vec<usize>=(0..6).filter(|&i|s>>i&1==1).collect(); let col:Vec<usize>=(0..6).filter(|&i|s>>i&1==0).collect();
      let ks:Vec<i64>=e.iter().map(|&(x,y)|{ if c.contains(&(x,y)){return -5} let(p,q)=(lab[x].min(lab[y]),lab[x].max(lab[y])); if p==q{return 5} if five{ return if used.insert((p,q)){1}else{5} } let f=|u,v|row.iter().position(|&i|i==u).and_then(|i|col.iter().position(|&j|j==v).map(|j|(i,j))); match f(p,q).or(f(q,p)){ Some((i,j))=>if used.insert((i,j)){mult[3*i+j]}else{5}, None=>5 } }).collect();
      let(nn,ee)=modify(n,&e,&ks); let h=group(nn,&ee); let d=h.iter().filter(|x|*x%5==0).count(); let v=tutte(nn,&ee,0,1)[0][1]; if d==3&&v%5==(if five{2}else{3})&&!inside(v,fitt(&h,2)){ok+=1}else{println!("RECIPE PROBLEM {:?} {:?} {:?} {}",e,ks,h,v)} }
      println!("Theorem 5 recipe, n={}: {} connected non-planar graphs, violation as predicted for {} (via K_5 {}, via K_3,3 {})",n,t,ok,k5,t-k5) } }
 "search"=>{ // smallest violating modification; extra = total number of added edges
   let nm=arg(2,6); let mx=arg(3,4); let mxk=arg(4,7); let g=reps(nm); let mut me=HashMap::new(); for n in 5..=nm{ let mut hist:HashMap<i64,usize>=HashMap::new(); let mut t=0; for a in &g[n]{ if !conn(a)||!nonplanar(a,&mut me){continue} t+=1; let e=edges(a); let lim=if e.len()==9&&n==6||n==5{mxk}else{mx}; let mut found=-1i64;
      fn go(i:usize,left:usize,ks:&mut Vec<i64>,n:usize,e:&[(usize,usize)],cnt:&mut u64)->bool{ if i==e.len(){ if left>0{return false} *cnt+=1; let(nn,ee)=modify(n,e,ks); let h=group(nn,&ee); let f=fitt(&h,2); return f!=1&&!inside(tutte(nn,&ee,0,1)[0][1],f) } for x in 0..=left as i64{ for s in [1,-1]{ if x==0&&s<0{continue} ks.push(if s>0{x+1}else{-(x+1)}); if go(i+1,left-x as usize,ks,n,e,cnt){return true} ks.pop(); } } false }
      let mut cnt=0; for x in 0..=lim{ let mut ks=vec![]; if go(0,x,&mut ks,n,&e,&mut cnt){ found=x as i64; if e.len()<=10{println!("  graph {:?}: smallest violation adds {} edges, {:?}",e,x,ks)} break } } if found<0&&n<=6{println!("  graph {:?}: none with up to {} added edges ({} tried)",e,lim,cnt)} *hist.entry(found).or_default()+=1 } let mut hh:Vec<_>=hist.into_iter().collect(); hh.sort(); println!("n={}: {} connected non-planar graphs; (added edges in smallest violation, number of graphs), -1 = none found: {:?}",n,t,hh) } }
 "rand4"=>{ // planar graphs with Fitt_4 != Z only; mostly Fitt_4 at 2, 3 or 5
   let want=arg(2,1000); let mut r=Rng(arg(3,11) as u64); let onlyodd=arg(4,0)==1; for signed in [false,true]{ let(mut tr,mut f4,mut f6,mut bad,mut two,mut odd)=(0u64,0,0,0,0,0); while f4<want{ tr+=1; let n=6+r.b(5); let s=randplane(&mut r,n); let ks:Vec<i64>=s.iter().map(|_|[1,1,1,2,2,3,-2,4][r.b(8)]).collect(); let(nn,mut e)=modify(n,&s,&ks); if nn>13{continue} if signed{for x in e.iter_mut(){if r.b(2)==0{x.2=-1}}} let h=group(nn,&e); let f=fitt(&h,4); if f==1||onlyodd&&f!=0&&f&(f-1)==0{continue} f4+=1; if f==0||f%3==0||f%5==0||f%7==0{odd+=1} if fitt(&h,6)!=1{f6+=1}
      let k0=ncomp(nn,&e); let cut=(0..nn).any(|v|{let q:Vec<E>=e.iter().filter(|x|x.0!=v&&x.1!=v).cloned().collect(); ncomp(nn,&q)>k0+1}); if !cut{two+=1}
      let j=level(&h).min(5); let b=fails(&tutte(nn,&e,j,j),&h); if !b.is_empty(){bad+=1; if bad<4{println!("FAIL {:?} {:?} {:?}",e,h,b)}} } println!("random planar with Fitt_4!=Z, signed {}: tried {}, found {}, Fitt_4 not a power of 2 in {}, Fitt_6!=Z {}, without cut vertex {}, failures {}",signed,tr,f4,odd,f6,two,bad) } }
 "weights"=>{ // which primes let weighted non-planar graphs break N[0,1] in Fitt_2? K_5 and K_{3,3} with random weights
   let mut r=Rng(3); let k5=(5,(0..5).flat_map(|i|(0..i).map(move|j|(i,j))).collect::<Vec<_>>()); let k3=(6,(0..3).flat_map(|i|(3..6).map(move|j|(i,j))).collect::<Vec<_>>());
   for (n,s) in [k5,k3]{ for p in [2i128,3,5,7,11]{ let(mut d3,mut bad,mut tr)=(0,0,0u64); while tr<300000{ tr+=1; let e:Vec<E>=s.iter().map(|&(a,b)|{ let mut w=0; while w%p as i64==0{w=r.b(25)as i64-12} (a,b,w)}).collect(); let h=group(n,&e); if h.iter().filter(|x|*x%p==0).count()<3{continue} d3+=1; let t=tutte(n,&e,1,1); if t[0][1]%p!=0{bad+=1} assert_eq!(t[1][0]%p,0); } println!("n={} p={}: {} random weights prime to p, p-rank>=3 in {}, p does not divide N[0,1] in {}",n,p,tr,d3,bad) } } }
 _=>{} } }
