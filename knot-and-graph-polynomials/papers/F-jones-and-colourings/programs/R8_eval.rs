// R8_eval: Jones series of closed braids by planar Temperley-Lieb diagrams, written from scratch for this check.
// Input lines:  <label> <n> i:m i:m ...   (sigma_i^m, i from 1; leftmost syllable is the leftmost factor)
// Output lines: <label> | c_0 .. c_{T-1} modulo M | exponents of H at 3,5,7,11 (capped)
// M = 3^19 * 5^6 * 7^5 * 11. The series is tr = sum over diagrams, up to a unit of Z[t,1/t].
use std::collections::HashMap;
use std::io::{self,BufRead,Write};
const M:u64=1162261467u64*15625*16807*11;
const T:usize=10;
type S=[u64;T];
fn mm(a:u64,b:u64)->u64{((a as u128*b as u128)%M as u128) as u64}
fn md(a:i128)->u64{a.rem_euclid(M as i128) as u64}
fn mul(a:&S,b:&S)->S{let mut r=[0u64;T];for k in 0..T{let mut s:u128=0;for i in 0..=k{ if a[i]!=0&&b[k-i]!=0{s+=(a[i] as u128*b[k-i] as u128)%M as u128;}}r[k]=(s%M as u128) as u64;}r}
// planar matchings of 2n points: 0..n-1 top, n..2n-1 bottom
struct TL{n:usize,cl:Vec<usize>,par:Vec<u8>,next:Vec<Vec<(u32,bool)>>}
fn build(n:usize)->TL{
  let mut id:Vec<u8>=(0..2*n).map(|k|((k+n)%(2*n)) as u8).collect();
  let mut map:HashMap<Vec<u8>,u32>=HashMap::new();let mut list=vec![id.clone()];let mut par=vec![0u8];
  map.insert(std::mem::take(&mut id),0);
  let mut next:Vec<Vec<(u32,bool)>>=vec![vec![];n-1];let mut h=0;
  while h<list.len(){
    for i in 0..n-1{ let d=list[h].clone();
      if d[i] as usize==i+1 {next[i].push((h as u32,true));continue;}
      let (a,b)=(d[i] as usize,d[i+1] as usize);let mut e=d.clone();
      e[a]=b as u8;e[b]=a as u8;e[i]=(i+1) as u8;e[i+1]=i as u8;
      let l=list.len() as u32;
      let k=*map.entry(e.clone()).or_insert(l);
      if k==l{list.push(e);par.push(1-par[h]);} else {assert!(par[k as usize]==1-par[h]);}
      next[i].push((k,false));
    } h+=1;}
  let cl=list.iter().map(|d|{let mut seen=vec![false;2*n];let mut c=0;for s in 0..2*n{if seen[s]{continue;}c+=1;let mut q=s;loop{seen[q]=true;let r=d[q] as usize;seen[r]=true;q=(r+n)%(2*n);if q==s{break;}}}c}).collect();
  TL{n,cl,par,next}}
fn phi(m:i64)->S{let mut r=[0u64;T];let mut c:i128=m as i128;for a in 0..T{let v=if a%2==0{c}else{-c};r[a]=md(v);c=c*(m as i128-a as i128-1)/(a as i128+2);}r}
fn eval(tl:&TL,w:&[(usize,i64)])->S{
  let mut t=[0u64;T];t[0]=M-1;t[1]=1;
  let mut v=vec![[0u64;T];tl.cl.len()];v[0][0]=1;
  // the element of TL_n is built from the right end of the word by left multiplication
  for &(i,m) in w.iter().rev(){
    let p=phi(m);let mut pt=mul(&p,&t);for a in 0..T{pt[a]=(M-pt[a])%M;}let mut pn=p;for a in 0..T{pn[a]=(M-pn[a])%M;}
    let mut px=[0u64;T];for a in 1..T{px[a]=pn[a-1];}
    let mut u=v.clone();
    for d in 0..v.len(){ if v[d].iter().all(|&z|z==0){continue;}
      let (k,lp)=tl.next[i-1][d];
      let f=if lp{&px}else if tl.par[d]==0{&pn}else{&pt};
      let q=mul(&v[d],f);let z=&mut u[k as usize];for a in 0..T{z[a]=(z[a]+q[a])%M;}
    } v=u;}
  let mut tp=vec![[0u64;T]];tp[0][0]=1;for k in 0..tl.n+1{let q=mul(&tp[k],&t);tp.push(q);}
  let mut r=[0u64;T];
  for d in 0..v.len(){let l=tl.cl[d];let e=(tl.n+tl.par[d] as usize-l)/2;assert!((tl.n+tl.par[d] as usize-l)%2==0);
    let q=mul(&v[d],&tp[e]);for a in 0..T{if a+l-1<T{r[a+l-1]=(r[a+l-1]+q[a])%M;}}}
  r}
fn hexp(n:usize,w:&[(usize,i64)],p:u64,cap:u32)->Vec<u32>{
  let q=p.pow(cap) as i128;
  // colours: sigma^m sends (a,b) to (a+m(a-b), b+m(a-b)) ; matrix 1-B without first row and column
  let mut b=vec![vec![0i128;n];n];for i in 0..n{b[i][i]=1;}
  for &(i,m) in w.iter().rev(){for c in 0..n{let d=(m as i128%q)*(b[i-1][c]-b[i][c])%q;b[i-1][c]=(b[i-1][c]+d).rem_euclid(q);b[i][c]=(b[i][c]+d).rem_euclid(q);}}
  let r=n-1;let mut a=vec![vec![0i128;r];r];for i in 0..r{for j in 0..r{a[i][j]=((if i==j{1}else{0})-b[i+1][j+1]).rem_euclid(q);}}
  let val=|x:i128|->u32{if x==0{return cap;}let mut x=x;let mut k=0;while x%(p as i128)==0{x/=p as i128;k+=1;}k};
  let inv=|x:i128|->i128{let (mut a0,mut b0,mut u,mut v)=(x.rem_euclid(q),q,1i128,0i128);while b0!=0{let t=a0/b0;a0-=t*b0;std::mem::swap(&mut a0,&mut b0);u-=t*v;std::mem::swap(&mut u,&mut v);}u.rem_euclid(q)};
  let mut out=vec![];
  for k in 0..r{let mut best=(cap+1,k,k);for i in k..r{for j in k..r{let v=val(a[i][j]);if v<best.0{best=(v,i,j);}}}
    let (v,i0,j0)=best;out.push(v);if v==cap{for _ in k+1..r{out.push(cap);}break;}
    a.swap(k,i0);for row in a.iter_mut(){row.swap(k,j0);}
    let pv=(p as i128).pow(v);let iu=inv(a[k][k]/pv);
    for i in k+1..r{let f=(a[i][k]/pv)*iu%q;for j in k..r{a[i][j]=(a[i][j]-f*a[k][j]%q).rem_euclid(q);}}}
  out}
fn main(){let so=io::stdout();let mut o=io::BufWriter::new(so.lock());let mut tls:HashMap<usize,TL>=HashMap::new();
  for l in io::stdin().lock().lines(){let l=l.unwrap();let mut it=l.split_whitespace();let lab=match it.next(){Some(x)=>x.to_string(),None=>continue};
    let n:usize=it.next().unwrap().parse().unwrap();
    let w:Vec<(usize,i64)>=it.map(|x|{let (a,b)=x.split_once(':').unwrap();(a.parse().unwrap(),b.parse().unwrap())}).collect();
    let tl=tls.entry(n).or_insert_with(||build(n));let c=eval(tl,&w);
    write!(o,"{} |",lab).unwrap();for x in c{write!(o," {}",x).unwrap();}write!(o," |").unwrap();
    for (p,cap) in [(3u64,19u32),(5,13),(7,11),(11,9)]{let h=hexp(n,&w,p,cap);let s:Vec<String>=h.iter().map(|x|if *x>=cap{"inf".to_string()}else{x.to_string()}).collect();write!(o," {}",if s.is_empty(){"-".into()}else{s.join(",")}).unwrap();}
    writeln!(o).unwrap();}}
