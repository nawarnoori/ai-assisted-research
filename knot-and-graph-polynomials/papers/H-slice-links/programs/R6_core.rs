// Own core written from scratch for the check of claims A1-A4.
// A diagram is a list of events read from bottom to top: cup, cap, crossing.
// X(i,1): the strand from bottom left to top right is over.
use std::collections::HashMap;
#[derive(Clone,Copy,Debug,PartialEq)]
pub enum Ev{Cup(usize),Cap(usize),X(usize,i32)}
use Ev::*;
pub struct Rng(pub u64);
impl Rng{
 pub fn next(&mut self)->u64{ self.0=self.0.wrapping_add(0x9E3779B97F4A7C15);let mut z=self.0;
  z=(z^(z>>30)).wrapping_mul(0xBF58476D1CE4E5B9);z=(z^(z>>27)).wrapping_mul(0x94D049BB133111EB);z^(z>>31)}
 pub fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize}
 pub fn range(&mut self,a:i32,b:i32)->i32{a+self.below((b-a+1) as usize) as i32}
 pub fn p(&mut self,x:f64)->bool{(self.next()>>11) as f64/((1u64<<53) as f64)<x}
}
// ---------- Laurent polynomials with integer coefficients
#[derive(Clone,Debug,PartialEq,Eq,Hash)]
pub struct Poly{pub lo:i32,pub c:Vec<i64>}
impl Poly{
 pub fn zero()->Poly{Poly{lo:0,c:vec![]}}
 pub fn mono(k:i64,e:i32)->Poly{Poly{lo:e,c:vec![k]}}
 pub fn is_zero(&self)->bool{self.c.iter().all(|x|*x==0)}
 pub fn trim(mut self)->Poly{while self.c.last()==Some(&0){self.c.pop();}
  let k=self.c.iter().take_while(|x|**x==0).count();if k>0{self.c.drain(0..k);self.lo+=k as i32;}
  if self.c.is_empty(){self.lo=0;} self}
 // self += k * A^e * o
 pub fn addm(&mut self,o:&Poly,k:i64,e:i32){ if o.c.is_empty(){return;}
  let l=o.lo+e; let h=l+o.c.len() as i32;
  if self.c.is_empty(){self.lo=l;self.c=o.c.iter().map(|x|x*k).collect();return;}
  if l<self.lo{let d=(self.lo-l) as usize;let mut v=vec![0i64;d];v.extend_from_slice(&self.c);self.c=v;self.lo=l;}
  if h>self.lo+self.c.len() as i32{self.c.resize((h-self.lo) as usize,0);}
  let off=(l-self.lo) as usize; for (j,x) in o.c.iter().enumerate(){self.c[off+j]+=x*k;}}
 pub fn add(&self,o:&Poly,k:i64)->Poly{let mut r=self.clone();r.addm(o,k,0);r.trim()}
 pub fn mul(&self,o:&Poly)->Poly{let mut r=Poly::zero();for (j,x) in self.c.iter().enumerate(){if *x!=0{r.addm(o,*x,self.lo+j as i32);}}r.trim()}
 // exact division by a polynomial whose leading coefficient is 1 or -1; None if there is a remainder
 pub fn div(&self,d:&Poly)->Option<Poly>{ let mut a=self.clone().trim(); let d=d.clone().trim(); if a.c.is_empty(){return Some(a);}
  let n=d.c.len(); let lead=d.c[n-1]; assert!(lead.abs()==1);
  if a.c.len()<n{return None;}
  let mut q=vec![0i64;a.c.len()-n+1];
  for j in (0..q.len()).rev(){let k=a.c[j+n-1]*lead;q[j]=k;if k!=0{for i in 0..n{a.c[j+i]-=k*d.c[i];}}}
  if a.c.iter().any(|x|*x!=0){None}else{Some(Poly{lo:a.lo-d.lo,c:q}.trim())}}
 pub fn at_pm1(&self,t:i64)->i64{let mut s=0;for (j,x) in self.c.iter().enumerate(){let e=self.lo+j as i32;s+=if t==-1&&e.rem_euclid(2)==1{-x}else{*x};}s}
 pub fn at_i(&self)->(i64,i64){let mut r=[0i64;4];for (j,x) in self.c.iter().enumerate(){r[(self.lo+j as i32).rem_euclid(4) as usize]+=x;}(r[0]-r[2],r[1]-r[3])}
 pub fn at_w(&self)->(i64,i64){let mut r=[0i64;3];for (j,x) in self.c.iter().enumerate(){r[(self.lo+j as i32).rem_euclid(3) as usize]+=x;}(r[0]-r[2],r[1]-r[2])} // a+b*omega
 // coefficient of (t-1)^k
 pub fn u(&self,k:i32)->i128{let mut s=0i128;for (j,x) in self.c.iter().enumerate(){let e=(self.lo+j as i32) as i128;let mut b=1i128;for r in 0..k as i128{b=b*(e-r)/(r+1);}s+=b*(*x as i128);}s}
 pub fn pow(&self,n:usize)->Poly{let mut r=Poly::mono(1,0);for _ in 0..n{r=r.mul(self);}r}
}
pub fn p(c:&[i64])->Poly{Poly{lo:0,c:c.to_vec()}}
// ---------- bracket
type M=Vec<u8>;
fn cupm(m:&M,i:usize)->M{let mut r:M=Vec::with_capacity(m.len()+2);
 let f=|x:u8|if (x as usize)>=i{x+2}else{x};
 for j in 0..i{r.push(f(m[j]));} r.push(i as u8+1);r.push(i as u8);for j in i..m.len(){r.push(f(m[j]));} r}
fn capm(m:&M,i:usize)->(M,bool){let mut m=m.clone();let a=m[i] as usize;let lp=a==i+1;
 if !lp{let b=m[i+1] as usize;m[a]=b as u8;m[b]=a as u8;}
 let mut r:M=Vec::with_capacity(m.len()-2);
 for j in 0..m.len(){if j!=i&&j!=i+1{let x=m[j];r.push(if (x as usize)>i{x-2}else{x});}} (r,lp)}
pub fn bracket(d:&[Ev])->Poly{ // every closed loop counts delta
 let mut st:HashMap<M,Poly>=HashMap::new();st.insert(vec![],Poly::mono(1,0));
 for e in d{ let mut n:HashMap<M,Poly>=HashMap::with_capacity(st.len()*2);
  match *e{
   Cup(i)=>for (m,q) in st{n.insert(cupm(&m,i),q);},
   Cap(i)=>for (m,q) in st{let (r,lp)=capm(&m,i);let en=n.entry(r).or_insert(Poly::zero());if lp{en.addm(&q,-1,2);en.addm(&q,-1,-2);}else{en.addm(&q,1,0);}},
   X(i,s)=>for (m,q) in st{let (r,lp)=capm(&m,i);let r=cupm(&r,i);
     {let en=n.entry(r).or_insert(Poly::zero());if lp{en.addm(&q,-1,2-s);en.addm(&q,-1,-2-s);}else{en.addm(&q,1,-s);}}
     n.entry(m).or_insert(Poly::zero()).addm(&q,1,s);}}
  st=n;}
 st.remove(&vec![]).unwrap_or(Poly::zero()).trim()}
// fast test for V(-1)=0: A = primitive 8th root of unity mod a prime, delta=0, last loop counted 1
pub const PR:u64=2305843009213693921; // prime 2^61-31, congruent 1 mod 8 is checked at start
pub fn mm(a:u64,b:u64)->u64{((a as u128*b as u128)%(PR as u128)) as u64}
pub fn pw(mut a:u64,mut e:u64)->u64{let mut r=1;while e>0{if e&1==1{r=mm(r,a);}a=mm(a,a);e>>=1;}r}
pub fn root8()->(u64,u64){assert!(PR%8==1);let mut g=2;loop{let a=pw(g,(PR-1)/8);if pw(a,4)==PR-1{return (a,pw(a,7));}g+=1;}}
pub fn mstate(d:&[Ev],start:HashMap<M,u64>,r8:(u64,u64),last:bool)->HashMap<M,u64>{
 let mut st=start; let l=d.len();
 for (k,e) in d.iter().enumerate(){let mut n:HashMap<M,u64>=HashMap::with_capacity(st.len()*2);
  let mut ad=|m:M,x:u64|{let en=n.entry(m).or_insert(0);*en=(*en+x)%PR;};
  match *e{Cup(i)=>for (m,q) in st{ad(cupm(&m,i),q);},
   Cap(i)=>for (m,q) in st{let (r,lp)=capm(&m,i);if !lp||(last&&k==l-1){ad(r,q);}},
   X(i,s)=>for (m,q) in st{let (a,b)=if s==1{r8}else{(r8.1,r8.0)};let (r,lp)=capm(&m,i);if !lp{ad(cupm(&r,i),mm(q,b));}ad(m,mm(q,a));}}
  st=n;} st}
pub fn det_zero(d:&[Ev],r8:(u64,u64))->bool{let mut s=HashMap::new();s.insert(vec![],1);mstate(d,s,r8,true).get(&vec![]).copied().unwrap_or(0)==0}
// ---------- components, Gauss codes
pub struct Info{pub nc:usize,pub comp:Vec<[usize;2]>,pub code:Vec<Vec<(usize,bool)>>,pub sign:Vec<i32>,pub evcomp:Vec<[usize;2]>}
// flips: bit c set = reverse component c
pub fn info(d:&[Ev],flips:u32)->Info{
 // node = event; ports: crossing 0=BL,1=BR,2=TL,3=TR ; cup 2,3 ; cap 0,1
 let mut link:HashMap<(usize,usize),(usize,usize)>=HashMap::new();let mut cur:Vec<(usize,usize)>=vec![];
 for (k,e) in d.iter().enumerate(){match *e{
  Cup(i)=>{cur.insert(i,(k,3));cur.insert(i,(k,2));}
  Cap(i)=>{for q in 0..2{let a=cur.remove(i);link.insert(a,(k,q));link.insert((k,q),a);}}
  X(i,_)=>{for q in 0..2{let a=cur[i+q];link.insert(a,(k,q));link.insert((k,q),a);cur[i+q]=(k,2+q);}}}}
 assert!(cur.is_empty());
 let mut seen:HashMap<(usize,usize),usize>=HashMap::new();let mut code=vec![];let mut dir=vec![[0i32;2];d.len()];let mut comp=vec![[9usize;2];d.len()];
 for k in 0..d.len(){ if let X(..)=d[k]{continue;} for q0 in 0..1{ let st=match d[k]{Cup(_)=>(k,2),_=>(k,0)}; let _=q0; if seen.contains_key(&st){continue;}
   let c=code.len();let mut w=vec![];let mut pt=st; // leave event k through port pt
   loop{ seen.insert(pt,c); let r=link[&pt]; seen.insert(r,c); let (n,q)=r;
     let out=match d[n]{Cup(_)=>{comp[n]=[c,c];5-q},Cap(_)=>{comp[n]=[c,c];1-q},X(_,s)=>{ // strand 0: BL-TR, strand 1: BR-TL
        let st1=if q==0||q==3{0}else{1}; comp[n][st1]=c; dir[n][st1]=if q<2{1}else{-1}; w.push((n,(st1==0)==(s==1))); 3-q}};
     pt=(n,out); if pt==st{break;} }
   code.push(w);}}
 let nc=code.len(); let mut sign=vec![0;d.len()];
 for k in 0..d.len(){if let X(_,s)=d[k]{let mut z=s*dir[k][0]*dir[k][1];if comp[k][0]!=comp[k][1]{for h in 0..2{if flips>>comp[k][h]&1==1{z=-z;}}}sign[k]=z;}}
 for c in 0..nc{if flips>>c&1==1{code[c].reverse();}}
 Info{nc,comp:comp.clone(),code,sign,evcomp:comp}}
pub fn lk(f:&Info,a:usize,b:usize)->i32{let mut s=0;for k in 0..f.sign.len(){if f.sign[k]!=0&&((f.comp[k][0]==a&&f.comp[k][1]==b)||(f.comp[k][0]==b&&f.comp[k][1]==a)){s+=f.sign[k];}}s/2}
pub fn writhe(f:&Info)->i32{f.sign.iter().sum()}
// W = V_L / V_trivial as Laurent polynomial in t = A^-4, or None
pub fn w_poly(d:&[Ev],f:&Info)->Option<Poly>{let mut b=bracket(d);let dl=Poly{lo:-2,c:vec![1,0,0,0,1]};
 for _ in 0..f.nc{b=b.div(&dl)?;} Some(to_t(&b,if f.nc%2==0{1}else{-1},-3*writhe(f),writhe(f)))}
fn to_t(b:&Poly,sg:i64,sh:i32,w:i32)->Poly{let sg=if w.rem_euclid(2)==1{-sg}else{sg};let mut r=Poly::zero();
 for (j,x) in b.c.iter().enumerate(){if *x!=0{let e=b.lo+j as i32+sh;assert!(e%4==0,"exponent");r.addm(&Poly::mono(sg*x,-e/4),1,0);}}r.trim()}
// N = (-1)^(c-1) s^(c-1) V, a Laurent polynomial in t for every link
pub fn n_poly(d:&[Ev],f:&Info)->Poly{let dl=Poly{lo:-2,c:vec![1,0,0,0,1]};let b=bracket(d).div(&dl).unwrap();
 // V=(-A^3)^(-w) * <D>/delta, delta=-dl ; s=A^-2
 let sg=if f.nc%2==0{1}else{-1}; to_t(&b,sg,-3*writhe(f)-2*(f.nc as i32-1),writhe(f))}
pub fn sub(d:&[Ev],f:&Info,keep:u32)->Vec<Ev>{let mut lab:Vec<usize>=vec![];let mut r=vec![];
 let k1=|c:usize|keep>>c&1==1;
 for (k,e) in d.iter().enumerate(){match *e{
  Cup(i)=>{let c=f.comp[k][0];let q=lab[..i].iter().filter(|x|k1(**x)).count();if k1(c){r.push(Cup(q));}lab.insert(i,c);lab.insert(i,c);}
  Cap(i)=>{let c=f.comp[k][0];let q=lab[..i].iter().filter(|x|k1(**x)).count();if k1(c){r.push(Cap(q));}lab.remove(i);lab.remove(i);}
  X(i,s)=>{let q=lab[..i].iter().filter(|x|k1(**x)).count();if k1(lab[i])&&k1(lab[i+1]){r.push(X(q,s));}lab.swap(i,i+1);}}}r}
// a_2 of a knot from its Gauss code (Polyak-Viro): pairs met in the order  i under, j over, i over, j under
pub fn a2(code:&[(usize,bool)],sign:&[i32])->i64{let n=code.len();let mut pos:HashMap<usize,(usize,usize)>=HashMap::new(); // (over position, under position)
 for (j,(c,o)) in code.iter().enumerate(){let e=pos.entry(*c).or_insert((n,n));if *o{e.0=j}else{e.1=j}}
 let v:Vec<(usize,(usize,usize))>=pos.into_iter().filter(|x|x.1.0<n&&x.1.1<n).collect(); // only crossings of the knot with itself
 let mut s=0i64;
 for (c,(o,u)) in &v{for (e,(o2,u2)) in &v{if u<o2&&o2<o&&o<u2{s+=(sign[*c]*sign[*e]) as i64;}}}s}
// a_3 of a 2-component link: make component 0 pass over component 1 everywhere, one crossing after the other
pub fn a3(f:&Info)->i64{let mut code=f.code.clone();let mut sg=f.sign.clone();let mut r=0i64;
 let mixed:Vec<usize>=code[0].iter().filter(|x|!x.1&&code[1].iter().any(|y|y.0==x.0)).map(|x|x.0).collect();
 for c in mixed{let i=code[0].iter().position(|x|x.0==c).unwrap();let j=code[1].iter().position(|x|x.0==c).unwrap();
  let mut k:Vec<(usize,bool)>=vec![];k.extend(&code[0][i+1..]);k.extend(&code[0][..i]);k.extend(&code[1][j+1..]);k.extend(&code[1][..j]);
  r+=sg[c] as i64*a2(&k,&sg); code[0][i].1=true;code[1][j].1=false;sg[c]=-sg[c];}r}
// ---------- constructions
pub fn closure(n:usize,w:&[Ev])->Vec<Ev>{let mut r:Vec<Ev>=(0..n).map(|i|Cup(i)).collect();r.extend_from_slice(w);r.extend((0..n).rev().map(|i|Cap(i)));r}
pub fn br(w:&[i32])->Vec<Ev>{w.iter().map(|x|X(x.unsigned_abs() as usize-1,x.signum())).collect()}
pub fn shift(w:&[Ev],q:usize)->Vec<Ev>{w.iter().map(|e|match *e{Cup(i)=>Cup(i+q),Cap(i)=>Cap(i+q),X(i,s)=>X(i+q,s)}).collect()}
pub fn cable(w:&[Ev],m:usize)->Vec<Ev>{let mut r=vec![];for e in w{match *e{Cup(i)=>for a in 0..m{r.push(Cup(m*i+a));},Cap(i)=>for a in (0..m).rev(){r.push(Cap(m*i+a));},
  X(i,s)=>for a in (0..m).rev(){for b in 0..m{r.push(X(m*i+a+b,s));}}}}r}
pub fn vflip(w:&[Ev])->Vec<Ev>{w.iter().rev().map(|e|match *e{Cup(i)=>Cap(i),Cap(i)=>Cup(i),X(i,s)=>X(i,-s)}).collect()}
// m parallel strands with framing 0 along a long knot (one strand in, one strand out)
pub fn par0(k:&[Ev],m:usize)->Vec<Ev>{let mut c=vec![Cup(0)];c.extend_from_slice(k);c.push(Cap(0));let mut full=vec![Cup(0)];full.extend(shift(k,0));full.push(Cap(0));
 let f=info(&full,0);assert!(f.nc==1);let w=writhe(&f);let mut r=cable(k,m);for _ in 0..w.unsigned_abs(){for _ in 0..m{for a in 0..m-1{r.push(X(a,-w.signum()));}}}r}
// random long 2-bridge knot; None if there is a closed component
pub fn long2b(g:&mut Rng,mx:i32)->Option<Vec<Ev>>{let mut r=vec![Cup(1)];let n=1+g.below(4);for j in 0..n{let a=g.range(-mx,mx);for _ in 0..a.abs(){r.push(X(j%2,a.signum()));}}r.push(Cap(g.below(2)));
 let mut c=vec![Cup(0)];c.extend_from_slice(&r);c.push(Cap(0));if info(&c,0).nc==1{Some(r)}else{None}}
pub fn width_ok(d:&[Ev])->bool{let mut w=0i32;for e in d{match *e{Cup(i)=>{if i as i32>w{return false;}w+=2},Cap(i)=>{if i as i32+2>w{return false;}w-=2},X(i,_)=>if i as i32+2>w{return false;}}}w==0}
