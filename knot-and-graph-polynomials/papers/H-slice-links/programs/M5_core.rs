// M5: everything written from scratch for the second reading.
// A diagram is a list of slices (cup, cap, crossing) read from bottom to top.
use std::collections::{HashMap,HashSet,BTreeMap};
use std::io::Write;
#[derive(Clone,Copy,Debug,PartialEq)]
pub enum Op{Cup(usize),Cap(usize),X(usize,bool)} // X(i,true): the strand from bottom left to top right is over
use Op::*;
pub struct Rng(u64);
impl Rng{fn n(&mut self)->u64{self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;self.0>>11}
 fn r(&mut self,k:usize)->usize{(self.n()%(k as u64)) as usize} fn b(&mut self)->bool{self.n()&1==1}}
// ---------- Laurent polynomials in A
#[derive(Clone,Debug,PartialEq)]
pub struct P{lo:i32,c:Vec<i128>}
impl P{fn mono(e:i32,v:i128)->P{P{lo:e,c:vec![v]}}
 fn add(&mut self,o:&P,sh:i32,k:i128){let lo=o.lo+sh;let hi=lo+o.c.len() as i32;
  if self.c.is_empty(){self.lo=lo;}
  if lo<self.lo{let d=(self.lo-lo) as usize;let mut v=vec![0;d];v.extend_from_slice(&self.c);self.c=v;self.lo=lo;}
  let need=(hi-self.lo) as usize;if self.c.len()<need{self.c.resize(need,0);}
  for(i,x)in o.c.iter().enumerate(){let j=(lo-self.lo) as usize+i;self.c[j]=self.c[j].checked_add(x*k).unwrap();}}
 fn muld(&self)->P{let mut r=P{lo:0,c:vec![]};r.add(self,2,-1);r.add(self,-2,-1);r}
 fn trim(mut self)->P{while let Some(0)=self.c.last(){self.c.pop();}let k=self.c.iter().take_while(|x|**x==0).count();self.c.drain(..k);self.lo+=k as i32;self}
 // exact division by -(A^2+A^-2)
 fn divd(&self)->Option<P>{let s=self.clone().trim();if s.c.is_empty(){return Some(s)}let mut r=s.c.clone();let n=r.len();if n<5{return None}
  let mut q=vec![0i128;n-4];for i in 0..n-4{q[i]=-r[i];r[i]=0;r[i+4]+=q[i];}
  if r.iter().any(|x|*x!=0){return None}Some(P{lo:s.lo+2,c:q})}
 fn at_minus1(&self)->i128{let mut s=0;for(i,x)in self.c.iter().enumerate(){let e=self.lo+i as i32;if *x!=0{assert!(e.rem_euclid(4)==0);if e.rem_euclid(8)==0{s+=x}else{s-=x}}}s}
 fn z8(&self)->(f64,f64){let mut v=[0i128;4];for(i,x)in self.c.iter().enumerate(){let e=(self.lo+i as i32).rem_euclid(8) as usize;if e<4{v[e]+=x}else{v[e-4]-=x}}
  let h=std::f64::consts::FRAC_1_SQRT_2;let f=|k:usize|v[k] as f64;(f(0)+h*(f(1)-f(3)),f(2)+h*(f(1)+f(3)))}
}
type St=HashMap<Vec<u8>,P>;
fn cupm(m:&[u8],i:usize)->Vec<u8>{let mut r:Vec<u8>=Vec::with_capacity(m.len()+2);
 let f=|x:u8|if (x as usize)>=i{x+2}else{x};for k in 0..i{r.push(f(m[k]));}r.push(i as u8+1);r.push(i as u8);for k in i..m.len(){r.push(f(m[k]));}r}
fn capm(m:&[u8],i:usize)->(Vec<u8>,bool){let mut v=m.to_vec();let lp=v[i] as usize==i+1;
 if !lp{let(a,b)=(v[i],v[i+1]);v[a as usize]=b;v[b as usize]=a;}v.drain(i..i+2);for x in v.iter_mut(){if *x as usize>i{*x-=2}}(v,lp)}
fn put(s:&mut St,k:Vec<u8>,p:&P,sh:i32,c:i128){s.entry(k).or_insert(P{lo:0,c:vec![]}).add(p,sh,c)}
pub fn bracket(w:&[Op])->St{let mut s:St=HashMap::new();s.insert(vec![],P::mono(0,1));
 for o in w{let mut n:St=HashMap::new();for(m,p)in &s{match *o{
  Cup(i)=>put(&mut n,cupm(m,i),p,0,1),
  Cap(i)=>{let(k,l)=capm(m,i);if l{put(&mut n,k,&p.muld(),0,1)}else{put(&mut n,k,p,0,1)}}
  X(i,t)=>{let e=if t{1}else{-1};put(&mut n,m.clone(),p,e,1);let(k,l)=capm(m,i);let k=cupm(&k,i);if l{put(&mut n,k,&p.muld(),-e,1)}else{put(&mut n,k,p,-e,1)}}}}
  s=n;}s}
// ---------- tracing
pub struct Tr{pub nc:usize,pub writhe:i32,pub lk2:i32,pub comp:Vec<usize>,pub base:Vec<usize>,
 pub under:Vec<Vec<(usize,usize,i32)>>, // for every component: under-passes (component of the over strand, its arc, sign)
 pub narc:Vec<usize>}
// ports: 4 per slice; X: 0=BL 1=BR 2=TL 3=TR ; cup: 2,3 ; cap: 0,1
pub fn trace(w:&[Op],starts:&[usize])->Tr{let n=w.len();let mut adj=vec![usize::MAX;4*n];let mut cur:Vec<usize>=vec![];
 for(k,o)in w.iter().enumerate(){let b=4*k;match *o{
  Cup(i)=>{cur.splice(i..i,[b+2,b+3]);}
  Cap(i)=>{for j in 0..2{adj[b+j]=cur[i+j];adj[cur[i+j]]=b+j;}cur.drain(i..i+2);}
  X(i,_)=>{for j in 0..2{adj[b+j]=cur[i+j];adj[cur[i+j]]=b+j;cur[i+j]=b+2+j;}}}}
 assert!(cur.is_empty());
 let thr=|p:usize|{let b=p&!3;b+match w[p/4]{Cup(_)=>5-(p&3),Cap(_)=>1-(p&3),X(..)=>3-(p&3)}};
 let mut comp=vec![usize::MAX;4*n];let mut base=vec![];let mut nc=0;
 let valid=|p:usize|match w[p/4]{Cup(_)=>p&3>=2,Cap(_)=>p&3<2,_=>true};
 let mut enter=vec![false;4*n];let mut arc=vec![0usize;4*n];let mut narc=vec![];let mut seq:Vec<Vec<usize>>=vec![];
 for &s in starts.iter().chain((0..4*n).collect::<Vec<_>>().iter()){if !valid(s)||comp[s]!=usize::MAX{continue}
  let mut p=s;let mut a=0;let mut q=vec![];
  loop{comp[p]=nc;enter[p]=true;arc[p]=a;let e=thr(p);comp[e]=nc;
   if let X(_,t)=w[p/4]{let over=((p&3)==0||(p&3)==3)==t;q.push(p);if !over{a+=1;}}
   arc[e]=a;p=adj[e];if p==s{break}}
  base.push(s);narc.push(a+1);seq.push(q);nc+=1;}
 let mut writhe=0;let mut lk2=0;let mut sg=vec![0;n];let mut ov=vec![(0,0);n];
 for k in 0..n{if let X(_,t)=w[k]{let b=4*k;let up1=enter[b];let up2=enter[b+1];let mut s=if up1==up2{1}else{-1};if !t{s=-s;}
   sg[k]=s;writhe+=s;if comp[b]!=comp[b+1]{lk2+=s}let o=if t{b}else{b+1};ov[k]=(comp[o],arc[o]);}}
 let mut under=vec![];for q in &seq{let mut u=vec![];for &p in q{if let X(_,t)=w[p/4]{let over=((p&3)==0||(p&3)==3)==t;if !over{let k=p/4;u.push((ov[k].0,ov[k].1,sg[k]));}}}under.push(u);}
 Tr{nc,writhe,lk2,comp,base,under,narc}}
pub fn keep(w:&[Op],t:&Tr,c:usize)->Vec<Op>{let mut cur:Vec<bool>=vec![];let mut r=vec![];
 for(k,o)in w.iter().enumerate(){let cc=|p:usize|t.comp[4*k+p]==c;let pos=|cur:&Vec<bool>,i:usize|cur[..i].iter().filter(|x|**x).count();
  match *o{Cup(i)=>{let y=cc(2);if y{r.push(Cup(pos(&cur,i)))}cur.splice(i..i,[y,y]);}
   Cap(i)=>{if cc(0){r.push(Cap(pos(&cur,i)))}cur.drain(i..i+2);}
   X(i,s)=>{if cc(0)&&cc(1){r.push(X(pos(&cur,i),s))}cur.swap(i,i+1);}}}r}
// Jones polynomial in A (t=A^-4), trivial knot = 1
pub fn jones(w:&[Op])->P{let t=trace(w,&[]);let s=bracket(w);assert!(s.len()==1);let p=s.values().next().unwrap();let q=p.divd().unwrap();
 let mut r=P{lo:0,c:vec![]};r.add(&q,-3*t.writhe,if t.writhe%2==0{1}else{-1});r.trim()}
// ---------- truncated Magnus expansion, degree <= 5: word of length n with bits b (0 for X1) at index 2^n+b
pub const DG:usize=5;pub const NM:usize=1<<(DG+1);
pub type M=[i128;NM];
pub fn one()->M{let mut m=[0;NM];m[1]=1;m}
pub fn mul(a:&M,b:&M)->M{let mut r=[0;NM];for i in 0..=DG{for x in 0..1<<i{let u=a[(1<<i)+x];if u!=0{for j in 0..=DG-i{for y in 0..1<<j{let v=b[(1<<j)+y];if v!=0{r[(1<<(i+j))+(x<<j)+y]+=u*v;}}}}}}r}
pub fn inv(a:&M)->M{let mut n=[0;NM];for i in 2..NM{n[i]=-a[i];}let mut r=one();for _ in 0..DG{r=mul(&r,&n);r[1]+=1;}r}
pub fn gen(i:usize)->M{let mut m=one();m[2+i]=1;m}
pub fn longs(t:&Tr)->[M;2]{assert!(t.nc==2);let mut ar:Vec<Vec<(M,M)>>=(0..2).map(|i|{let g=gen(i);vec![(g,inv(&g));t.narc[i]]}).collect();
 let mut l=[one(),one()];
 for _ in 0..=DG{let mut na=ar.clone();for i in 0..2{let mut lam=one();let mut li=one();let g=gen(i);let gi=inv(&g);
   for(r,&(c,a,s))in t.under[i].iter().enumerate(){let(o,oi)=&ar[c][a];if s>0{lam=mul(&lam,o);li=mul(oi,&li);}else{lam=mul(&lam,oi);li=mul(o,&li);}
    na[i][r+1]=(mul(&mul(&li,&g),&lam),mul(&mul(&li,&gi),&lam));}
   l[i]=lam;}ar=na;}
 for i in 0..2{let f=l[i][2+i];let g=if f>0{inv(&gen(i))}else{gen(i)};for _ in 0..f.abs(){l[i]=mul(&g,&l[i]);}}
 l}
pub fn ix(s:&str)->usize{let mut r=1;for c in s.chars(){r=2*r+if c=='2'{1}else{0}}r}
// ---------- third Conway coefficient from the Alexander matrix, modulo a prime
const Q:u128=(1<<61)-1;
fn pw(mut a:u128,mut e:u128)->u128{let mut r=1;while e>0{if e&1==1{r=r*a%Q}a=a*a%Q;e>>=1}r}
fn det(mut m:Vec<Vec<u128>>)->u128{let n=m.len();let mut d=1;for i in 0..n{let Some(p)=(i..n).find(|&r|m[r][i]!=0)else{return 0};if p!=i{m.swap(p,i);d=(Q-d)%Q}
  d=d*m[i][i]%Q;let iv=pw(m[i][i],Q-2);for r in i+1..n{if m[r][i]!=0{let f=m[r][i]*iv%Q;for c in i..n{let x=f*m[i][c]%Q;m[r][c]=(m[r][c]+Q-x)%Q}}}}d}
pub fn alex(t:&Tr)->Option<(i128,bool)>{ // (+-a_3, Delta(-1)=0)
 // closed components: the last arc is the first one
 let mut off=vec![0];for i in 0..t.nc{if t.under[i].is_empty(){return None}off.push(off[i]+t.under[i].len());}let n=off[t.nc];
 let id=|c:usize,a:usize|off[c]+a%t.under[c].len();
 let dt=|tv:u128|{let mut m=vec![vec![0u128;n];n];let mut row=0;for i in 0..t.nc{for(r,&(c,a,s))in t.under[i].iter().enumerate(){
   // new = o^-s old o^s ; abelianised Fox row, multiplied by t when s=+1
   let(o,x,y)=(id(c,a),id(i,r),id(i,r+1));let(x,y)=if s>0{(x,y)}else{(y,x)};
   // o*y = x*o : (1-t) o + t y - x
   m[row][o]=(m[row][o]+1+Q-tv)%Q;m[row][y]=(m[row][y]+tv)%Q;m[row][x]=(m[row][x]+Q-1)%Q;row+=1;}}
  m.pop();for r in m.iter_mut(){r.pop();}det(m)};
 // values at u=1..n, then the Taylor coefficients in u=t-1 by Newton interpolation (degree <= n-1)
 let mut v:Vec<u128>=(1..=n as u128).map(|u|dt(1+u)).collect();
 for k in 1..n{let iv=pw(k as u128,Q-2);for i in (k..n).rev(){v[i]=(v[i]+Q-v[i-1])%Q*iv%Q;}}
 let mut c=vec![0u128;n];for i in (0..n).rev(){let x=(i+1) as u128;for j in (1..n).rev(){c[j]=(c[j-1]+Q-c[j]*x%Q)%Q;}c[0]=(Q-c[0]*x%Q)%Q;c[0]=(c[0]+v[i])%Q;}
 // Delta = det/(t-1)?  a minor of the Wirtinger matrix is Delta itself up to a unit
 let g=|i:usize|if i<n{c[i]}else{0};assert!(g(0)==0&&g(1)==0&&g(2)==0);let a=g(3);let a=if a>Q/2{a as i128-Q as i128}else{a as i128};
 Some((a,dt(Q-1)==0))}
// ---------- families
pub fn x4(o:usize,w:&mut Vec<Op>,rng:&mut Rng,terms:usize,mx:usize){ // rational tangle on 4 new strands at offset o
 w.push(Cup(o));w.push(Cup(o+2));for j in 0..terms{let k=1+rng.r(mx);let s=rng.b();for _ in 0..k{w.push(X(o+if j%2==0{1}else{0},s));}}}
pub fn tangle(o:usize,w:&mut Vec<Op>,rng:&mut Rng,depth:usize,sz:usize){
 if depth==0||rng.r(4)==0{let t=1+rng.r(3);x4(o,w,rng,t,sz);}
 else{tangle(o,w,rng,depth-1,sz);tangle(o+4,w,rng,depth-1,sz);w.push(Cap(o+3));w.push(Cap(o+2));
  if rng.r(3)==0{w.push(X(o+1,rng.b()));} if rng.r(4)==0{let s=rng.b();let k=1+rng.r(3);for _ in 0..k{w.push(X(o+1,s));}}}}
pub fn finish(w:&mut Vec<Op>,lim:usize)->bool{ // add twists until the determinant is 0, then close
 let s=bracket(w);let e=P{lo:0,c:vec![]};let a=s.get(&vec![1u8,0,3,2]).unwrap_or(&e).z8();let b=s.get(&vec![3u8,2,1,0]).unwrap_or(&e).z8();
 // b/(i a) = Im(b conj a)/|a|^2 in sign
 let xf=(a.0*a.0+a.1*a.1).sqrt();let yf=(b.0*b.0+b.1*b.1).sqrt();if xf>1e6||yf>1e6{return false}
 let mut x=xf.round() as i64;let mut y=yf.round() as i64;if b.1*a.0-b.0*a.1<0.0{y=-y}
 let mut n=w.iter().filter(|o|matches!(o,X(..))).count();
 while x!=0&&y!=0{if n>lim{return false}n+=1;
  if y.abs()>=x.abs(){if (y>0)==(x>0){w.push(X(1,true));y-=x}else{w.push(X(1,false));y+=x}}
  else{if (y>0)==(x>0){w.push(X(0,false));x-=y}else{w.push(X(0,true));x+=y}}}
 if y==0{w.push(Cap(0));w.push(Cap(0));}else{w.push(Cap(1));w.push(Cap(0));}true}
pub fn braid(n:usize,b:&[i32])->Vec<Op>{let mut w:Vec<Op>=(0..n).map(|i|Cup(i)).collect();for &g in b{w.push(X(g.unsigned_abs() as usize-1,g>0));}for i in (0..n).rev(){w.push(Cap(i));}w}
// replace component c by its double; clasps: at the first cup of c, list of signs; tw half twists in pairs
pub fn double(w:&[Op],t:&Tr,c:usize,clasps:&[bool],tw:i32)->Vec<Op>{let mut cur:Vec<usize>=vec![];let mut r=vec![];let mut done=false;
 for(k,o)in w.iter().enumerate(){let m=|p:usize|if t.comp[4*k+p]==c{2}else{1};let pos=|cur:&Vec<usize>,i:usize|cur[..i].iter().sum::<usize>();
  match *o{Cup(i)=>{let y=m(2);let p=pos(&cur,i);r.push(Cup(p));if y==2{r.push(Cup(p+1));
     if !done{done=true;for _ in 0..2*tw.abs(){r.push(X(p,tw>0));}
      for &s in clasps{r.push(Cup(p+1));r.push(X(p,s));r.push(X(p+2,s));r.push(Cap(p+1));}}}
     cur.splice(i..i,[y,y]);}
   Cap(i)=>{let p=pos(&cur,i);if m(0)==2{r.push(Cap(p+1));}r.push(Cap(p));cur.drain(i..i+2);}
   X(i,s)=>{let p=pos(&cur,i);let(a,b)=(m(0),m(1));for x in (0..a).rev(){for y in 0..b{r.push(X(p+x+y,s));}}cur.swap(i,i+1);}}}r}
pub fn show(w:&[Op])->String{w.iter().map(|o|match *o{Cup(i)=>format!("u{}",i),Cap(i)=>format!("n{}",i),X(i,s)=>format!("{}{}",if s{'+'}else{'-'},i)}).collect::<Vec<_>>().join(" ")}
pub fn sm(l:&M,s:&str)->i128{l[ix(s)]}
pub struct Res{pub m:i128,pub e1:i128,pub e2:i128,pub w:i128,pub v1:i128,pub v2:i128,pub poly:P}
pub fn lk0(w:&[Op])->Option<Tr>{let t=trace(w,&[]);if t.nc!=2||t.lk2!=0{None}else{Some(t)}}
pub fn wpoly(w:&[Op])->Option<P>{let j=jones(w);j.divd()}
pub fn analyse(w:&[Op],t:&Tr,p:P)->Res{let l=longs(t);let vk=|c|jones(&keep(w,t,c)).at_minus1();
 // mu(1122): coefficient of X1X1X2 in the longitude of component 2
 let m=sm(&l[1],"112");assert!(m==sm(&l[0],"122")&&sm(&l[1],"121")==-2*m&&sm(&l[1],"211")==m);
 for i in 0..2{for k in 2..8{assert!(l[i][k]==0)}}
 Res{m,e1:sm(&l[1],"21111"),e2:sm(&l[0],"12222"),w:p.at_minus1(),v1:vk(0),v2:vk(1),poly:p}}
